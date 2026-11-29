module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerSourceSafety
public import Vegas.Pending.ReactivePacketEvidence

@[expose] public section

/-! # Authentic opening evidence on the typed tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player Builder Watcher : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} (timeouts : EventTimeouts graph)

local notation "App" => EventGraphRuntime.State graph
local notation "World" => TickLedger.State Player Builder Watcher (WireBody graph) App
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission graph)
local notation "Packet" => TickLedger.Envelope Player Watcher (WireBody graph)

private def evidenceSound (world : World) : Prop :=
  ∀ entry ∈ world.admissions, ∀ wire,
    entry.envelope.payload.body = some wire →
    ∀ fact, wire.evidence = some fact → fact.Holds world.app

variable (service : Ledger (Builder := Builder) (Watcher := Watcher) graph)

omit [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] in
private theorem evidenceInvariant
    (seedLaw : PMF (EventGraphRuntime.State graph)) (fact : OpeningFact graph) :
    (contract (Watcher := Watcher) seedLaw timeouts).InclusionInvariant fact.Holds := by
  let invariant := openingFactInvariant timeouts (fun _ _ => PMF.pure ∅) fact
  constructor
  · intro state author known input valid
    cases author with
    | inl who => exact invariant.submit state who input valid
    | inr _ => exact valid
  · intro clock state packet next valid accepted
    obtain ⟨message, _, handled⟩ := Option.bind_eq_some_iff.mp accepted
    exact invariant.handle state message next valid handled

omit [DecidableEq Builder] [Fintype Player] [Fintype Watcher] in
private theorem request_evidence (seedLaw : PMF (EventGraphRuntime.State graph))
    (world : World) (author : TickLedger.Author Player Watcher)
    (move : Move) (auth : world.Authenticated) (sound : evidenceSound world) :
    evidenceSound (world.request service.close service.archiveRelease
      (contract (Watcher := Watcher) seedLaw timeouts).encode author move) := by
  let machine := contract (Watcher := Watcher) seedLaw timeouts
  intro entry member wire body fact evidence
  cases move with
  | wait => exact sound entry member wire body fact evidence
  | relay id =>
      by_cases arrives : (world.availableEvidence service.close service.archiveRelease
        author).any (·.id == id) = true
      · simp only [TickLedger.State.request, ite_eq_left arrives] at member ⊢
        exact sound entry member wire body fact evidence
      · simp only [TickLedger.State.request, ite_eq_right arrives] at member ⊢
        exact sound entry member wire body fact evidence
  | send price input =>
      let known := world.availableEvidence service.close service.archiveRelease author
      let staged := (machine.encode world.app author known input).1
      change entry ∈ world.admissions ++ [_] at member
      change fact.Holds staged
      rcases List.mem_append.mp member with previous | admitted
      · exact (evidenceInvariant timeouts seedLaw fact).encode world.app author known input
          (sound entry previous wire body fact evidence)
      · obtain rfl := List.mem_singleton.mp admitted
        change (machine.encode world.app author known input).2 = some wire at body
        cases author with
        | inr watcher => cases body
        | inl who =>
            change some (input.emit staged who (known.filterMap playerMessage)) = some wire at body
            cases Option.some.inj body
            apply input.emit_sound staged who _ _ fact evidence
            intro message received receivedFact verified
            obtain ⟨packet, seen, decoded⟩ := List.mem_filterMap.mp received
            obtain ⟨logged, recorded, same⟩ :=
              auth.availableEvidence service.close service.archiveRelease _ packet seen
            have bodyMatches : packet.payload.body = some message.payload := by
              unfold playerMessage at decoded
              cases owner : packet.sender with
              | inr _ => rw [owner] at decoded; cases decoded
              | inl _ =>
                  rw [owner] at decoded
                  obtain ⟨actual, found, identity⟩ := Option.map_eq_some_iff.mp decoded
                  exact found.trans (congrArg (fun msg : Message Player (WitnessedPacket graph) =>
                    some msg.payload) identity)
            exact (evidenceInvariant timeouts seedLaw receivedFact).encode world.app _ known input
              (sound logged recorded message.payload (same.symm ▸ bodyMatches) receivedFact
                verified)

private theorem tick_evidence (seedLaw : PMF (EventGraphRuntime.State graph))
    (state next : World) (joint : Player → Move)
    (auth : state.Authenticated) (sound : evidenceSound state)
    (reached : next ∈ (TickLedger.tick service
      (contract (Watcher := Watcher) seedLaw timeouts) state joint).support) :
    evidenceSound next := by
  obtain ⟨closed, resolved, advanced⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨app, swept, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp advanced
  intro entry member wire body fact evidence
  apply advance_preserves timeouts fact.Holds
    (fun event before next valid supported =>
      (openingFactInvariant timeouts (fun _ _ => PMF.pure ∅) fact).environment
        before _ next valid supported)
    (fun _ _ valid => valid) _ closed.app app _ swept
  unfold TickLedger.resolveSlot at resolved
  obtain ⟨submitted, sent, routed⟩ := (PMF.mem_support_bind_iff _ _ _).mp resolved
  obtain ⟨batch, _, chose⟩ := (PMF.mem_support_bind_iff _ _ _).mp routed
  have submittedSound : submitted.Authenticated ∧ evidenceSound submitted := by
    apply service.submit_preserves (contract (Watcher := Watcher) seedLaw timeouts) (fun world =>
      world.Authenticated ∧ evidenceSound world) _ state joint ⟨auth, sound⟩ submitted sent
    intro world author move old
    exact ⟨TickLedger.State.Authenticated.request service
      (contract (Watcher := Watcher) seedLaw timeouts) old.1 author move,
      request_evidence timeouts service seedLaw world author move old.1 old.2⟩
  let delivered := batch.foldl TickLedger.State.deliver submitted
  have journal (state : World) (moves : List (TickLedger.Delivery Player Builder Watcher)) :
      (moves.foldl TickLedger.State.deliver state).admissions = state.admissions ∧
        (moves.foldl TickLedger.State.deliver state).app = state.app := by
    induction moves generalizing state with
    | nil => exact ⟨rfl, rfl⟩
    | cons packet rest induction =>
        rw [List.foldl_cons]
        have unchanged : (state.deliver packet).admissions = state.admissions ∧
            (state.deliver packet).app = state.app := by
          unfold TickLedger.State.deliver
          split
          · exact ⟨rfl, rfl⟩
          · split <;> exact ⟨rfl, rfl⟩
        obtain ⟨admissions, application⟩ := induction (state.deliver packet)
        exact ⟨admissions.trans unchanged.1, application.trans unchanged.2⟩
  have frame := journal submitted batch
  obtain ⟨builder, _, nominations⟩ := (PMF.mem_support_bind_iff _ _ _).mp chose
  obtain ⟨ids, _, publication⟩ := (PMF.mem_support_bind_iff _ _ _).mp nominations
  obtain ⟨published, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp publication
  have deliveredEntry : entry ∈ delivered.admissions := by
    cases published <;> exact member
  have original : entry ∈ submitted.admissions := frame.1 ▸ deliveredEntry
  have trueOnDelivery : fact.Holds delivered.app :=
    frame.2.symm ▸ submittedSound.2 entry original wire body fact evidence
  cases published
  · exact trueOnDelivery
  · exact (evidenceInvariant timeouts seedLaw fact).applyBlock _ _ _ trueOnDelivery

/-- Every authenticated packet in a recipient's evidence view carries only
true certificates. Relays and later applications cannot change the binding
meaning behind a certificate. -/
theorem trace_evidence_sound (seedLaw : PMF (EventGraphRuntime.State graph))
    {current : (TickLedger.protocol service (contract (Watcher := Watcher) seedLaw timeouts)).State}
    (trace : (TickLedger.protocol service
      (contract (Watcher := Watcher) seedLaw timeouts)).Trace current) (world : World)
    (reached : current = some world) (reader : TickLedger.Author Player Watcher)
    (packet : Packet) (seen : packet ∈ world.availableEvidence service.close
      service.archiveRelease reader) (wire : WitnessedPacket graph)
    (body : packet.payload.body = some wire) (fact : OpeningFact graph)
    (evidence : wire.evidence = some fact) : fact.Holds world.app := by
  let machine := contract (Watcher := Watcher) seedLaw timeouts
  let protocol := TickLedger.protocol service machine
  have sound : ∀ {state} (trace : protocol.Trace state)
      (target : World), state = some target → evidenceSound target := by
    intro state trace
    induction trace with
    | start => intro _ impossible; cases impossible
    | @extend before after prior joint legal realized induction =>
        intro target current
        subst after
        cases before with
        | none =>
            obtain ⟨app, _, started⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
            cases Option.some.inj started.symm
            intro _ impossible
            cases impossible
        | some before =>
            obtain ⟨next, applied, same⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
            cases Option.some.inj same
            exact tick_evidence timeouts service seedLaw before target
              (fun who => (joint who).getD .wait)
              (TickLedger.authenticated_trace service machine prior before rfl)
              (induction before rfl) applied
  have authenticated := TickLedger.authenticated_trace service machine trace world reached
  obtain ⟨entry, recorded, same⟩ :=
    authenticated.availableEvidence service.close service.archiveRelease reader packet seen
  exact sound trace world reached entry recorded wire (same.symm ▸ body) fact evidence

/-- A certificate for a publicly accepted handle identifies the value
of its successful typed binding. The recipient may have received the
certificate before the opening call was included. -/
theorem observed_certificate_identifies_binding
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service)
    (world : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph)
      (EventGraphRuntime.State setup.informationGraph)) (reached : history.state = some world)
    (reader : TickLedger.Author Player Watcher)
    (packet : TickLedger.Envelope Player Watcher (WireBody setup.informationGraph))
    (seen : packet ∈ world.availableEvidence service.close service.archiveRelease reader)
    (wire : WitnessedPacket setup.informationGraph) (body : packet.payload.body = some wire)
    (fact : OpeningFact setup.informationGraph) (evidence : wire.evidence = some fact)
    {owner : Player} {payload : L.Ty}
    (binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload))
    (value : L.Val payload)
    (associated : world.app.publicView.accepted binding.field = some fact.handle)
    (stored : binding.get? world.app.config.store = some (.success value)) :
    fact.raw = ⟨payload, value⟩ := by
  have authentic := trace_evidence_sound timeouts service
    (compiledContract (Watcher := Watcher) setup timeouts).initial
    history.trace world reached reader packet seen wire body fact evidence
  obtain ⟨handle, accepted, _, typed⟩ :=
    (typed_binding_invariant setup timeouts service history world reached).success_provenance
      binding value stored
  have same : handle = fact.handle := Option.some.inj (accepted.symm.trans associated)
  subst handle
  exact CommitmentCandidate.openable.inj (authentic.symm.trans typed)

/-- When a visible certificate matches a public accepted handle, all
histories at that player's view agree on the successful binding's value. -/
theorem successful_binding_eq_of_certified_view
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (who : Player)
    (left right : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph)
      (EventGraphRuntime.State setup.informationGraph))
    (leftTrace : (TickLedger.protocol service
      (compiledContract (Watcher := Watcher) setup timeouts)).Trace (some left))
    (rightTrace : (TickLedger.protocol service
      (compiledContract (Watcher := Watcher) setup timeouts)).Trace (some right))
    (same : (game setup timeouts service).infoOf who leftTrace =
      (game setup timeouts service).infoOf who rightTrace)
    (packet : TickLedger.Envelope Player Watcher (WireBody setup.informationGraph))
    (seen : packet ∈ left.availableEvidence service.close service.archiveRelease (.inl who))
    (wire : WitnessedPacket setup.informationGraph) (body : packet.payload.body = some wire)
    (fact : OpeningFact setup.informationGraph) (evidence : wire.evidence = some fact)
    {owner : Player} {payload : L.Ty}
    (binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload))
    (associated : left.app.publicView.accepted binding.field = some fact.handle)
    (leftValue rightValue : L.Val payload)
    (leftStored : binding.get? left.app.config.store = some (.success leftValue))
    (rightStored : binding.get? right.app.config.store = some (.success rightValue)) :
    leftValue = rightValue := by
  let deployed := compiledContract (Watcher := Watcher) setup timeouts
  have views := (TickLedger.current_view service deployed State.publicView State.playerView
    who leftTrace).symm.trans ((congrArg Prod.fst same).trans
      (TickLedger.current_view service deployed State.publicView State.playerView who rightTrace))
  obtain publicEq : left.app.publicView = right.app.publicView :=
    congrArg TickLedger.PlayerView.publicState (Option.some.inj views)
  have evidenceEq : left.availableEvidence service.close service.archiveRelease (.inl who) =
      right.availableEvidence service.close service.archiveRelease (.inl who) :=
    congrArg (fun view => view.known ++ (view.archive.getD []).map TickLedger.Admission.envelope)
      (Option.some.inj views)
  have leftRaw := observed_certificate_identifies_binding setup timeouts service
    ⟨some left, leftTrace⟩ left rfl (.inl who) packet seen wire body fact evidence
    binding leftValue associated leftStored
  have rightRaw := observed_certificate_identifies_binding setup timeouts service
    ⟨some right, rightTrace⟩ right rfl (.inl who) packet (evidenceEq ▸ seen) wire body fact
    evidence binding rightValue (publicEq ▸ associated) rightStored
  exact Option.some.inj (by
    simpa only [Raw.as?_mk] using
      congrArg (fun value : Raw L => value.as? payload) (leftRaw.symm.trans rightRaw))

end VegasExperiments.TickLedgerCompiler
