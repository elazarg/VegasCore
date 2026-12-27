module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.AcceptedContinuation
public import Vegas.Ledger.Event.CanonicalAcceptance
public import Vegas.Ledger.Response.CanonicalTransmission
public import Vegas.Ledger.Event.FirstActivation
public import Vegas.Ledger.Client.FixedAction
public import Vegas.Ledger.Event.SilentContinuation
public import Vegas.Ledger.Client.TurnSubmission

@[expose] public section

/-! # The ledger carries a fixed action out

While only one event is ready, the client of its owner carries out a fixed action, against
arbitrary other players: when the event is complete, the ledger has taken the step of the program
for this action. An action that sends nothing takes effect at the deadline.
-/

noncomputable section

namespace Vegas

open EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- The response at the first turn sends one packet, which the ledger will accept if it includes it
while the event is ready. The player has sent nothing else for the event. -/
private theorem firstTurn_acceptance_witness {horizon remaining turns : Nat}
    (builder : (app).Builder) (bound : graph.EventId → Nat) (client : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId) (action : graph.Action event)
    (execution : (app).Execution)
    (trace : ((app).protocol (inputs.map State.initial) horizon builder).Trace
      (some ⟨remaining, some owner, execution⟩))
    (first : turnIndex deadlines leaks owner event (execution.logs owner)
      (execution.observe (app) owner) = some 0)
    (fits : execution.application.publicView.InclusionFitsDeadline deadlines bound event)
    (truthful : OwnSubmissionsAtTurn deadlines leaks execution owner)
    (material : (app).Submission)
    (sends : (canonicalResponse deadlines leaks owner (execution.logs owner)
      (execution.observe (app) owner) event action).transmission = some material)
    (response : (app).Action)
    (selected : response ∈ (turnPolicy deadlines leaks bound turns firstTurnTiming
      (fixAction client event action) owner (execution.logs owner)
      (execution.observe (app) owner)).support) :
    let after := execution.respond (app) owner response
    ∃ output entry message, entry ∈ after.logs owner ∧
      FreshPacket deadlines leaks owner event bound entry message ∧
      (∀ other ∈ after.logs owner, ¬ EmitsOtherFor deadlines leaks other event message.id) ∧
      AcceptanceWitness event message after.application.config action output after.application := by
  classical
  obtain ⟨turn, never⟩ := turnIndex_eq_zero_iff.mp first
  let canonical := canonicalResponse deadlines leaks owner (execution.logs owner)
    (execution.observe (app) owner) event action
  have unsent : eventRecorded deadlines leaks (execution.logs owner) event = false := by
    by_contra recorded
    obtain ⟨entry, remembered, submitted⟩ := (eventRecorded_iff deadlines leaks _ event).mp
      (Bool.eq_true_of_not_eq_false recorded)
    exact never entry remembered (truthful entry remembered event submitted)
  have loud : canonical.transmission ≠ none := by simp [canonical, sends]
  have chosen : response = canonical := by
    rw [turnPolicy_first (execution.application.publicView.ownTurn?_spec owner event turn).2 first]
      at selected
    unfold referenceTurn at selected
    rw [referencePolicy_fixAction client action execution turn] at selected
    change response ∈ (if eventRecorded deadlines leaks (execution.logs owner) event then _ else
      if execution.application.publicView.InclusionFitsDeadline deadlines bound event then
        (PMF.pure canonical).bind _ else _).support at selected
    simpa only [unsent, Bool.false_eq_true, ↓reduceIte, ite_eq_left fits, PMF.pure_bind,
      ite_eq_right loud, PMF.mem_support_pure_iff] using selected
  subst response
  let after := execution.respond (app) owner canonical
  let entry := respondEntry deadlines leaks execution owner canonical
  let message := sentEnvelope deadlines leaks execution owner material
  have recalled : after.logs owner = execution.logs owner ++ [entry] := by
    rw [respond_recall deadlines leaks execution owner owner canonical, ite_eq_left rfl]
    rfl
  have recorded : entry ∈ after.logs owner := by
    rw [recalled]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have call : FreshPacket deadlines leaks owner event bound entry message := by
    dsimp only [entry, message]
    rw [respondEntry_of_transmission execution owner canonical material sends]
    exact canonical_freshPacket trace bound owner event turn fits action material sends
  have signed := signedCommitments_history deadlines leaks (inputs.map State.initial)
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact ⟨_, rfl⟩) horizon builder trace
  have sole : ∀ other ∈ after.logs owner,
      ¬ EmitsOtherFor deadlines leaks other event message.id := by
    intro other remembered emits
    rw [recalled] at remembered
    rcases List.mem_append.mp remembered with old | fresh
    · obtain ⟨packet, emitted, _sender, named, _different⟩ := emits
      obtain ⟨_sender, content, transmitted, packetEq⟩ :=
        signed.emissions owner other old packet emitted
      have submitted : submittedEvent? deadlines leaks other.action = some event := by
        simp only [submittedEvent?, transmitted]
        rw [← packetEq]
        exact named
      exact never other old (truthful other old event submitted)
    · obtain rfl := List.mem_singleton.mp fresh
      obtain ⟨packet, emitted, _sender, _named, different⟩ := emits
      exact different (congrArg Message.id (Option.some.inj (emitted.symm.trans call.emitted)))
  obtain ⟨output, witness⟩ := canonical_response_witness execution owner event turn action material
    sends
  refine ⟨output, entry, message, recorded, call, sole, ?_⟩
  rw [(reactive_respond_application deadlines leaks execution owner canonical).1,
    show (execution.respond (app) owner canonical).application =
      (app).submit execution.application owner material by
        unfold ReactiveApplication.Execution.respond
        rw [sends]]
  exact witness

/-- **The ledger carries a fixed action out.** The continuation is any function of the
configuration that the automatic steps of the ledger do not change. -/
theorem firstTurn_fixedAction_continuation {horizon turns : Nat} (builder : (app).Builder)
    (delay bound : graph.EventId → Nat) (client : graph.BehavioralProfile) {Result : Type*}
    (continuation : graph.Config → PMF Result)
    (drained : ∀ state : State graph, continuation state.drain.config = continuation state.config)
    (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder
      delay bound)
    (meets : MeetsDeadlines deadlines delay bound)
    (owner : Player) (event : graph.EventId) (owned : graph.actor? event = some owner)
    (solitary : graph.Solitary event) (players : Player → (app).Policy)
    (follows : players owner = turnPolicy deadlines leaks bound turns firstTurnTiming client owner)
    (action : graph.Action event) (execution : (app).Execution)
    (ready : execution.application.config.cut.Ready event)
    (supported : execution ∈ ((app).roundsFrom (inputs.map State.initial) builder players
      execution.environmentRecall.length).support)
    (untouched : ∀ who, ∀ entry ∈ execution.logs who,
      ¬ entry.beforeView.application.publicView.EventReady event)
    (bounded : execution.environmentRecall.length ≤ horizon)
    (effective : EffectiveAction execution.application.config event action) :
    ((app).runUntilHorizon builder
        (Function.update players owner (turnPolicy deadlines leaks bound turns firstTurnTiming
          (fixAction client event action) owner))
        (fun final => event ∈ final.application.config.cut.completed) horizon execution).bind
        (fun stopped => continuation stopped.application.config) =
      (execution.application.config.step event ready action).bind continuation := by
  classical
  let fixed := Function.update players owner (turnPolicy deadlines leaks bound turns firstTurnTiming
    (fixAction client event action) owner)
  have truthful : OwnSubmissionsAtTurn deadlines leaks execution owner :=
    SubmitsAtTurn.roundsFrom deadlines leaks (follows ▸ turnPolicy_submitsAtTurn deadlines leaks
      bound turns firstTurnTiming client owner) (inputs.map State.initial)
        execution.environmentRecall.length execution supported
  obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon builder players
    execution.environmentRecall.length bounded execution supported
  by_cases silent : SilentAction event action
  · refine silent_runUntil_bind_continuation deadlines leaks continuation drained builder fixed
      horizon timely.completes event solitary owner owned action silent execution ready
      (reactive_history_quiescent deadlines leaks inputs horizon builder trace) trace
      (untouched_no_pending_of_ownSubmissions deadlines leaks builder players event execution
        supported untouched owner truthful) fun past view serving => ?_
    simp only [fixed, Function.update_self]
    exact turnPolicy_fixAction_silent bound turns client silent serving
  apply first_activation_runUntil deadlines leaks builder fixed delay bound continuation timely
    meets owner event owned solitary action ?_ (horizon - execution.environmentRecall.length)
    execution trace ready truthful (fun entry remembered turn => untouched owner entry remembered
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1)
    (roundsFrom_activationsAnswered _ execution supported) effective
  intro remaining current currentTrace currentReady first fits currentTruthful _ currentEffective
    response selected
  simp only [fixed, Function.update_self] at selected
  have turn := current.application.ownTurn?_of_ready solitary.ownerSolitary currentReady owned
  obtain ⟨material, sends⟩ := canonicalResponse_transmits_of_effective deadlines _
    currentTrace owner event turn action currentEffective silent
  let after := current.respond (app) owner response
  have configEq : after.application.config = current.application.config :=
    (reactive_respond_application deadlines leaks current owner response).1
  obtain ⟨output, entry, message, recorded, call, sole, witness⟩ :=
    firstTurn_acceptance_witness builder bound client owner event action current currentTrace
      first fits currentTruthful material sends response selected
  obtain ⟨afterTrace⟩ := (app).raw_trace_respond (inputs.map State.initial) horizon builder
    remaining current owner response currentTrace
  have accepted := FreshPacket.accepted_continuation deadlines leaks continuation drained builder
    fixed bound timely.inclusion timely.completes event solitary owner owned after afterTrace
    (configEq.symm ▸ currentReady) action output entry message recorded call sole witness (by
      intro past view later chosen again named
      simp only [fixed, Function.update_self] at chosen
      have fresh := (turnPolicy_submission deadlines leaks bound turns firstTurnTiming _ owner past
        view later chosen event named).2
      rw [again] at fresh
      cases fresh)
  have accounted : current.environmentRecall.length + remaining = horizon :=
    (app).raw_trace_horizon (inputs.map State.initial) horizon builder currentTrace
  have countEq : horizon - after.environmentRecall.length = remaining := by
    rw [ReactiveApplication.respond_environmentRecall]
    omega
  change ((app).runUntil builder fixed
    (fun final => event ∈ final.application.config.cut.completed)
    (horizon - after.environmentRecall.length) after).bind _ = _ at accepted
  rw [countEq] at accepted
  simpa only [configEq] using accepted

end Vegas
