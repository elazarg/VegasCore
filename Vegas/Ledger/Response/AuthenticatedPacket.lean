module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Execution.AcceptedPacket
public import Interaction.Recall.ObservedInvariant

@[expose] public section

/-! # Timely packets authenticated by a certificate or the owner's private catalogue -/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}

local notation "app" => reactiveApplication deadlines leaks

/-- The handler reads the packet and credential. An opening's authenticity can be
witnessed by private knowledge even when the packet contains no certificate. -/
structure TimelyPacket (owner : Player) (event : graph.EventId) (bound : graph.EventId → Nat)
    (entry : (app).PlayerEntry) (message : Message Player (app).Payload) : Prop where
  emitted : entry.emitted = some message
  authored : message.sender = owner
  addressed : message.payload.packet.event? graph = some event
  ready : entry.beforeView.application.publicView.EventReady event
  fits : entry.beforeView.application.publicView.InclusionFitsDeadline deadlines bound event
  authentic : ∃ evidence : Option (OpeningCertificate graph),
    freshPacketAcceptable deadlines entry.beforeView.application.publicView
      ⟨message.id, { message.payload with certificate := evidence }⟩ ∧
    (evidence = message.payload.certificate ∨ ∀ fact ∈ evidence.toList,
      fact.handle.1 = owner ∧ entry.beforeView.application.candidates fact.handle.2 =
        .openable fact.raw)

/-- The owner's catalogue authenticates a typed opening independently of the
certificate actually transmitted. -/
theorem TimelyPacket.of_opening {owner : Player} {event : graph.EventId} {bound : graph.EventId →
    Nat} {entry : (app).PlayerEntry} {message : Message Player (app).Payload}
    (emitted : entry.emitted = some message) (authored : message.sender = owner)
    (ready : entry.beforeView.application.publicView.EventReady event)
    (fits : entry.beforeView.application.publicView.InclusionFitsDeadline deadlines bound event)
    (candidate : Handle graph) (payload : L.Ty) (value : L.Val payload)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout event = .publication payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .resolve owner payload binding checks)
    (packet : message.payload.packet = .opening event candidate ⟨payload, value⟩)
    (credential : message.payload.credential = some ⟨event⟩) (owned : candidate.1 = owner)
    (associated : entry.beforeView.application.publicView.accepted binding.field = some candidate)
    (known : entry.beforeView.application.candidates candidate.2 = .openable ⟨payload, value⟩) :
    TimelyPacket owner event bound entry message := by
  let fact : OpeningCertificate graph := ⟨candidate, ⟨payload, value⟩⟩
  refine ⟨emitted, authored, packet ▸ rfl, ready, fits, some fact, ?_, Or.inr ?_⟩
  · rcases message with ⟨id, ⟨call, evidence, tag⟩⟩
    change call = _ at packet
    subst call
    apply (freshPacketAcceptable_opening_iff deadlines _ _ _ _ _ _ _ _ _
      (nodeView_eq_resolve layout code) ..).mpr
    exact ⟨ready, fits.withinDeadline, by simp [fact, certifiedOpening], authored, owned,
      associated, rfl, credential⟩
  · intro f member
    have eq : f = fact := List.mem_singleton.mp member
    exact eq ▸ And.intro owned known

/-- An owner remembers the immutable contents of an already openable slot. -/
theorem recalled_opening_fact (initial : PMF (app).State) (horizon : Nat)
    (builder : (app).Builder) (c : (app).Control)
    (trace : ((app).protocol initial horizon builder).Trace (some c)) (owner : Player)
    (entry : (app).PlayerEntry) (recorded : entry ∈ c.execution.logs owner)
    (fact : OpeningCertificate graph) (authored : fact.handle.1 = owner)
    (known : entry.beforeView.application.candidates fact.handle.2 = .openable fact.raw) :
    fact.Holds c.execution.application := by
  apply (openingFactInvariant deadlines leaks fact).of_recalled owner
    (fun view => view.application.candidates fact.handle.2 = .openable fact.raw) _
    initial horizon builder c trace entry recorded known
  intro e signal
  change e.application.candidates.lookup (owner, fact.handle.2) = _ at signal
  simpa only [OpeningCertificate.Holds, ← authored, Prod.mk.eta] using signal

/-- A handle seen associated in any remembered public view remains associated. -/
theorem recalled_handle (initial : PMF (app).State) (horizon : Nat)
    (builder : (app).Builder) (c : (app).Control)
    (trace : ((app).protocol initial horizon builder).Trace (some c)) (owner : Player)
    (entry : (app).PlayerEntry) (recorded : entry ∈ c.execution.logs owner)
    (field : graph.Field) (candidate : Handle graph)
    (seen : entry.beforeView.application.publicView.accepted field = some candidate) :
    c.execution.application.accepted field = some candidate := by
  have path := reactiveApplication_completionPath deadlines leaks
  have inv : (app).Invariant (fun s => s.accepted field = some candidate) :=
    ⟨fun s who m => CompletionStep.accepted_of_path (path.submit s who m),
      fun s m n h onLedger => CompletionStep.accepted_of_path (path.handle s m n onLedger) h,
      fun s cmd n h onLedger => CompletionStep.accepted_of_path (path.environment s cmd n onLedger)
        h⟩
  exact inv.of_recalled owner (fun v => v.application.publicView.accepted field = some candidate)
    (fun _ h => h) initial horizon builder c trace entry recorded seen

theorem TimelyPacket.accepted {owner : Player} {event : graph.EventId} {bound : graph.EventId → Nat}
    {entry : (app).PlayerEntry} {message : Message Player (app).Payload}
    (call : TimelyPacket owner event bound entry message)
    (inputs : PMF graph.Inputs) (horizon : Nat) (builder : (app).Builder)
    (c : (app).Control) (trace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
      (some c)) (recorded : entry ∈ c.execution.logs owner)
    (unique : graph.OwnerSolitary event) (pending : message ∈ c.execution.network.pending)
    (unfinished : event ∉ c.execution.application.config.cut.completed)
    (meets : c.execution.application.WithinDeadline deadlines event) :
    message.payload.credentialValid = true ∧
      ∃ onLedger, handle deadlines c.execution.application ⟨message.id, message.payload.packet⟩ =
        some onLedger := by
  obtain ⟨certificate, usable, verified⟩ := call.authentic
  let witness : Message Player (EnvelopeContent graph) :=
    ⟨message.id, { message.payload with certificate := certificate }⟩
  have valid := legalFacts deadlines leaks inputs horizon builder c trace
  have facts : ∀ fact ∈ certificate.toList, fact.Holds c.execution.application := by
    rcases verified with rfl | own
    · exact valid.evidence.pending message pending
    · intro fact member
      obtain ⟨authored, known⟩ := own fact member
      exact recalled_opening_fact _ horizon builder c trace owner entry recorded fact
        authored known
  obtain ⟨_, order, together, _, changed⟩ :=
    valid.eventStable owner entry recorded event call.ready unfinished
  have credential : witness.payload.credentialValid = true :=
    freshPacketAcceptable.credentialValid _ usable
  exact ⟨credential,
    freshPacketAcceptable_accepted_of_extends deadlines _ _ witness usable event unique
      call.addressed order together changed unfinished meets facts valid.quiescent valid.binding⟩

/-- At a ready event the emitted envelope carries the correct credential exactly
when the response sends the named packet. Private registration and attached
evidence do not affect this test. -/
theorem respondEntry_sends_iff (e : (app).Execution) (who : Player) (x : (app).Action)
    (packet : Packet graph) (event : graph.EventId) (addressed : packet.event? graph = some event)
    (ready : e.application.publicView.EventReady event) :
    (∃ msg, (respondEntry deadlines leaks e who x).emitted = some msg ∧
      msg.payload.packet = packet ∧ msg.payload.credential = some ⟨event⟩) ↔
      ∃ material, x.transmission = some material ∧ material.prepared.packet = packet := by
  rcases x with ⟨_ | material⟩
  · simp [respondEntry]
  · have credential := reactiveApplication_packet_credential deadlines leaks e.application who
      (e.network.known who) material
    constructor
    · rintro ⟨msg, emitted, call, _⟩
      cases Option.some.inj emitted
      exact ⟨material, rfl, call⟩
    · rintro ⟨other, same, eq⟩
      cases Option.some.inj same
      exact ⟨_, rfl, eq, credential.trans (eq ▸ e.application.publicView.credentialFor_of_eventReady
        packet event addressed ready)⟩

end Vegas.Ledger
