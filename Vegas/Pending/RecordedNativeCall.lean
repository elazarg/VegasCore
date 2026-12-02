module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ExecutionFacts
public import Vegas.Pending.AcceptedCallReadout
public import Interaction.ReactiveObservedInvariant

@[expose] public section

/-! # Timely calls authenticated by attached evidence or the owner's private catalogue -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- The handler reads the call and token. An opening's authenticity can be
witnessed by private knowledge even when the packet contains no certificate. -/
structure TimelyCall (owner : Player) (event : graph.EventId) (bound : graph.EventId → Nat)
    (entry : (app).PlayerEntry) (message : Message Player (app).Payload) : Prop where
  emitted : entry.emitted = some message
  authored : message.sender = owner
  addressed : message.payload.call.event? graph = some event
  ready : entry.beforeView.application.publicView.EventReady event
  fits : entry.beforeView.application.publicView.InclusionFitsDeadline timeouts bound event
  authentic : ∃ evidence : Option (OpeningFact graph),
    freshServiceAcceptable timeouts entry.beforeView.application.publicView
      ⟨message.id, { message.payload with evidence := evidence }⟩ ∧
    (evidence = message.payload.evidence ∨ ∀ fact ∈ evidence.toList,
      fact.handle.1 = owner ∧ entry.beforeView.application.candidates fact.handle.2 =
        .openable fact.raw)

theorem FreshCall.timelyCall {owner : Player} {event : graph.EventId} {bound : graph.EventId → Nat}
    {entry : (app).PlayerEntry} {message : Message Player (app).Payload}
    (call : FreshCall timeouts leaks owner event bound entry message) :
    TimelyCall owner event bound entry message :=
  ⟨call.emitted, call.authored, call.addressed, call.ready, call.fits,
    _, call.conforming, Or.inl rfl⟩

/-- The owner's catalogue authenticates a typed opening independently of the
evidence actually transmitted on the wire. -/
theorem TimelyCall.of_opening {owner : Player} {event : graph.EventId} {bound : graph.EventId → Nat}
    {entry : (app).PlayerEntry} {message : Message Player (app).Payload}
    (emitted : entry.emitted = some message) (authored : message.sender = owner)
    (ready : entry.beforeView.application.publicView.EventReady event)
    (fits : entry.beforeView.application.publicView.InclusionFitsDeadline timeouts bound event)
    (candidate : Handle graph) (payload : L.Ty) (value : L.Val payload)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout event = .publication payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .resolve owner payload binding checks)
    (packet : message.payload.call = .opening event candidate ⟨payload, value⟩)
    (token : message.payload.token = some ⟨event⟩) (owned : candidate.1 = owner)
    (associated : entry.beforeView.application.publicView.accepted binding.field = some candidate)
    (known : entry.beforeView.application.candidates candidate.2 = .openable ⟨payload, value⟩) :
    TimelyCall owner event bound entry message := by
  let fact : OpeningFact graph := ⟨candidate, ⟨payload, value⟩⟩
  refine ⟨emitted, authored, packet ▸ rfl, ready, fits, some fact, ?_, Or.inr ?_⟩
  · rcases message with ⟨id, ⟨call, evidence, tag⟩⟩
    change call = _ at packet
    subst call
    apply (freshServiceAcceptable_opening_iff timeouts _ _ _ _ _ _ _ _ _
      (nodeView_eq_resolve layout code) ..).mpr
    exact ⟨ready, fits.withinDeadline, by simp [fact, certifiedOpening], authored, owned,
      associated, rfl, token⟩
  · intro f member
    have eq : f = fact := List.mem_singleton.mp member
    exact eq ▸ And.intro owned known

/-- An owner remembers the immutable contents of an already openable slot. -/
theorem recalled_opening_fact (initial : PMF (app).State) (horizon : Nat)
    (scheduler : (app).Scheduler) (c : (app).Control)
    (trace : ((app).protocol initial horizon scheduler).Trace (some c)) (owner : Player)
    (entry : (app).PlayerEntry) (recorded : entry ∈ c.execution.logs owner)
    (fact : OpeningFact graph) (authored : fact.handle.1 = owner)
    (known : entry.beforeView.application.candidates fact.handle.2 = .openable fact.raw) :
    fact.Holds c.execution.application := by
  apply (openingFactInvariant timeouts leaks fact).of_recalled owner
    (fun view => view.application.candidates fact.handle.2 = .openable fact.raw) _
    initial horizon scheduler c trace entry recorded known
  intro e signal
  change e.application.candidates.lookup (owner, fact.handle.2) = _ at signal
  simpa only [OpeningFact.Holds, ← authored, Prod.mk.eta] using signal

/-- A handle seen associated in any remembered public view remains associated. -/
theorem recalled_handle (initial : PMF (app).State) (horizon : Nat)
    (scheduler : (app).Scheduler) (c : (app).Control)
    (trace : ((app).protocol initial horizon scheduler).Trace (some c)) (owner : Player)
    (entry : (app).PlayerEntry) (recorded : entry ∈ c.execution.logs owner)
    (field : graph.Field) (candidate : Handle graph)
    (seen : entry.beforeView.application.publicView.accepted field = some candidate) :
    c.execution.application.accepted field = some candidate := by
  have path := reactiveApplication_completionPath timeouts leaks
  have inv : (app).Invariant (fun s => s.accepted field = some candidate) :=
    ⟨fun s who m => CompletionStep.accepted_of_path (path.submit s who m),
      fun s m n h native => CompletionStep.accepted_of_path (path.handle s m n native) h,
      fun s cmd n h native => CompletionStep.accepted_of_path (path.environment s cmd n native) h⟩
  exact inv.of_recalled owner (fun v => v.application.publicView.accepted field = some candidate)
    (fun _ h => h) initial horizon scheduler c trace entry recorded seen

theorem TimelyCall.accepted {owner : Player} {event : graph.EventId} {bound : graph.EventId → Nat}
    {entry : (app).PlayerEntry} {message : Message Player (app).Payload}
    (call : TimelyCall owner event bound entry message)
    (inputs : PMF graph.Inputs) (horizon : Nat) (scheduler : (app).Scheduler)
    (c : (app).Control) (trace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some c)) (recorded : entry ∈ c.execution.logs owner)
    (unique : graph.OwnerSolitary event) (pending : message ∈ c.execution.network.pending)
    (unfinished : event ∉ c.execution.application.config.cut.completed)
    (timely : c.execution.application.WithinDeadline timeouts event) :
    message.payload.tokenValid = true ∧
      ∃ native, handle timeouts c.execution.application ⟨message.id, message.payload.call⟩ =
        some native := by
  obtain ⟨certificate, usable, verified⟩ := call.authentic
  let witness : Message Player (WitnessedPacket graph) :=
    ⟨message.id, { message.payload with evidence := certificate }⟩
  have valid := legalFacts timeouts leaks inputs horizon scheduler c trace
  have facts : ∀ fact ∈ certificate.toList, fact.Holds c.execution.application := by
    rcases verified with rfl | own
    · exact valid.evidence.pending message pending
    · intro fact member
      obtain ⟨authored, known⟩ := own fact member
      exact recalled_opening_fact _ horizon scheduler c trace owner entry recorded fact
        authored known
  obtain ⟨_, order, together, _, changed⟩ :=
    valid.eventStable owner entry recorded event call.ready unfinished
  have token : witness.payload.tokenValid = true := freshServiceAcceptable.tokenValid _ usable
  exact ⟨token,
    freshServiceAcceptable_accepted_of_extends timeouts _ _ witness usable event unique
      call.addressed order together changed unfinished timely facts valid.quiescent valid.binding⟩

/-- At a ready event the emitted envelope carries the correct token exactly
when the response sends the named packet. Private registration and attached
evidence do not affect this test. -/
theorem respondEntry_sends_iff (e : (app).Execution) (who : Player) (x : (app).Action)
    (packet : Payload graph) (event : graph.EventId) (addressed : packet.event? graph = some event)
    (ready : e.application.publicView.EventReady event) :
    (∃ msg, (respondEntry timeouts leaks e who x).emitted = some msg ∧
      msg.payload.call = packet ∧ msg.payload.token = some ⟨event⟩) ↔
      ∃ material, x.transmission = some material ∧ material.call.packet = packet := by
  rcases x with ⟨_ | material⟩
  · simp [respondEntry]
  · have token := reactiveApplication_packet_token timeouts leaks e.application who
      (e.network.known who) material
    constructor
    · rintro ⟨msg, emitted, call, _⟩
      cases Option.some.inj emitted
      exact ⟨material, rfl, call⟩
    · rintro ⟨other, same, eq⟩
      cases Option.some.inj same
      exact ⟨_, rfl, eq, token.trans (eq ▸ e.application.publicView.tokenFor_of_eventReady
        packet event addressed ready)⟩

end Vegas.EventGraphRuntime
