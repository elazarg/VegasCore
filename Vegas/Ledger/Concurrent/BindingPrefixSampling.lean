module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.BindingPrefixObservation
public import Vegas.Ledger.Concurrent.BindingRecords
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.Ledger.Client.FirstTurnMixture

@[expose] public section

/-! # Predrawing a later private binding from its source prefix

Earlier fixed records of the same owner determine the callback at a later binding.
Its action can be sampled before the complete stopped native execution, while
all other clients remain active and the stopping predicate stays unchanged.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

theorem turnPolicy_callback_of_binding_paths
    (relaxed : graph.RevealRelaxedOrdered)
    (profile : graph.BehavioralProfile)
    {seed : graph.Inputs}
    (origin ghost : graph.Config) (start : Nat)
    (originReach : origin.Reachable seed) (ordered : origin.cut.IsPrefix start)
    (current : (app).Execution)
    (currentPath : Relation.ReflTransGen Config.Step origin current.application.config)
    (ghostPath : Relation.ReflTransGen Config.Step origin ghost)
    (who : Player) (event : graph.EventId)
    (owned : graph.actor? event = some who)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (currentReady : current.application.config.cut.Ready event)
    (ghostReady : ghost.cut.Ready event) (ghostActive : who ∉ ghost.disqualified)
    (bindings : ∀ prior : graph.EventId,
      start ≤ prior.val → prior.val < event.val →
      ∃ owner payload, graph.outputLayout prior = .binding owner payload)
    (own : ∀ prior : graph.EventId, prior.val < event.val →
      graph.actor? prior = some who →
      completionOf current.application.config prior = completionOf ghost prior)
    {horizon remaining : Nat} {acting : Option Player}
    {scheduler : (app).Scheduler}
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨remaining, acting, current⟩)) :
    referencePolicy timeouts leaks
        (graph.prefixProfile profile) who (current.logs who)
        (current.observe (app) who) =
      (actionDistribution (graph.prefixProfile profile) ghost event).map
        (canonicalServiceDecision timeouts leaks who
          (current.logs who) (current.observe (app) who)
          event) := by
  have currentActive : who ∉ current.application.config.disqualified :=
    current.application.active_of_ready_owned
      (legalFacts timeouts leaks inputs horizon scheduler _ trace).quiescent currentReady owned
  have turn := current.application.ownTurn?_of_ready (relaxed.actorSerial event) currentReady owned
  have law := prefixProfile_actionDistribution_of_binding_paths relaxed profile origin
    current.application.config ghost start originReach ordered currentPath ghostPath who event
    owned notPublication currentReady ghostReady currentActive ghostActive bindings own
  rw [referencePolicy_at_turn
    (graph.prefixProfile profile) who current event turn owned,
    dite_eq_right currentActive]
  rw [actionDistribution_of_actor _ _ owned, dite_eq_right currentActive] at law
  exact congrArg (PMF.map _) law

/-- The action at a later commitment may be drawn at the matching point `ghost` of the program,
before the run starts. -/
theorem turnPolicy_binding_prefix_mixture
    {horizon count remaining turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    (profile : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (players : Player → (app).Policy)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming (graph.prefixProfile profile) owner)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (execution : (app).Execution)
    {seed : graph.Inputs}
    (initialReach : execution.application.config.Reachable seed)
    (start : Nat) (ordered : execution.application.config.cut.IsPrefix start)
    (ghost : graph.Config)
    (ghostPath : Relation.ReflTransGen Config.Step execution.application.config ghost)
    (ghostReady : ghost.cut.Ready event) (ghostActive : owner ∉ ghost.disqualified)
    (bindings : ∀ prior : graph.EventId,
      start ≤ prior.val → prior.val < event.val →
      ∃ actor payload, graph.outputLayout prior = .binding actor payload)
    (frozen : ∀ prior : graph.EventId,
      start ≤ prior.val → prior.val < event.val →
      ∀ actor : graph.actor? prior = some owner,
      ∃ (payload : L.Ty)
        (binding : graph.outputLayout prior = .binding owner payload)
        (result : PublicationResult (L.Val payload)),
        (∀ view active,
          graph.prefixProfile profile owner prior actor view active =
          PMF.pure (cast (congrArg EventField.Action binding.symm) (some result))) ∧
        completionOf ghost prior = some
          (EventGraph.completion graph prior
            (some (cast (congrArg EventField.Action binding.symm) (some result)))
            (cast (congrArg EventField.Value binding.symm) result)))
    (truthful : OwnSubmissionsAtTurn timeouts leaks execution owner)
    (untouched : ∀ prior : graph.EventId,
      start ≤ prior.val → prior.val ≤ event.val →
      graph.actor? prior = some owner → Untouched prior execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨remaining + count, none, execution⟩)) :
    (app).runUntil scheduler players stop count execution =
      (actionDistribution (graph.prefixProfile profile) ghost event).bind fun action =>
        (app).runUntil scheduler
          (Function.update players owner (turnPolicy timeouts leaks bound turns firstTurnTiming
            (fixAction (graph.prefixProfile profile) event action) owner)) stop count
          execution := by
  classical
  let reference := graph.prefixProfile profile
  have startBefore : start ≤ event.val := by
    by_contra earlier
    have completed : event ∈ execution.application.config.cut.completed :=
      (ordered.2 event).mpr (by omega)
    exact ghostReady.1 (Config.Step.path_completed_mono ghostPath completed)
  refine turnPolicy_mixture scheduler bound reference owner event players follows stop _
    (fun current =>
      (∃ used, current ∈ ((app).runRounds scheduler players used execution).support) ∧
        Relation.ReflTransGen Config.Step execution.application.config current.application.config)
    ?_ ?_ execution trace ⟨⟨0, by
      simp only [ReactiveApplication.runRounds, PMF.mem_support_pure_iff]⟩, .refl⟩ ?_
  · intro left current currentTrace valid _ selected middle moved turn
    have sameApplication := activation_application (timeouts := timeouts) leaks current middle owner
        moved
    have middleReady : middle.application.config.cut.Ready event :=
      (middle.application.publicView_eventReady event).mp
        (middle.application.publicView.ownTurn?_spec owner event turn).1
    have currentReady : current.application.config.cut.Ready event := by
      rwa [sameApplication] at middleReady
    have currentActive : owner ∉ current.application.config.disqualified :=
      current.application.active_of_ready_owned
        (legalFacts timeouts leaks inputs horizon scheduler _ currentTrace).quiescent currentReady
          owned
    have middlePath : Relation.ReflTransGen Config.Step execution.application.config
        middle.application.config := by
      rw [sameApplication]
      exact valid.2
    have ownRecords : ∀ prior : graph.EventId, prior.val < event.val →
        graph.actor? prior = some owner →
        completionOf middle.application.config prior = completionOf ghost prior := by
      intro prior earlier actor
      by_cases old : prior.val < start
      · have completed : prior ∈ execution.application.config.cut.completed :=
          (ordered.2 prior).mpr old
        obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
          ((completionOf_isSome_iff execution.application.config prior).mpr completed)
        rw [Config.Step.path_completionOf_of_some middlePath prior record found,
          Config.Step.path_completionOf_of_some ghostPath prior record found]
      · have lower : start ≤ prior.val := Nat.le_of_not_gt old
        obtain ⟨payload, binding, result, fixed, recorded⟩ := frozen prior lower earlier actor
        have priorCompleted : prior ∈ current.application.config.cut.completed :=
          (relaxed.ready_visible_iff current.application.config.cut currentReady owned
            (EventCode.output_visible_of_actor (graph.nodes prior) owner actor)
            (IndependentReveals.not_of_not_publication_right notPublication)
            (IndependentReveals.not_of_not_publication_left notPublication)).mpr earlier
        have pending : prior ∉ execution.application.config.cut.completed := by
          intro completed
          exact old ((ordered.2 prior).mp completed)
        obtain ⟨used, reached⟩ := valid.1
        have records := fixed_reference_binding_record_runRounds scheduler bound turns reference
          owner prior actor payload binding result fixed players follows execution trace truthful
          (untouched prior lower earlier.le actor) pending used current reached priorCompleted
        have actualRecord := (records.resolve_left currentActive).1
        rw [sameApplication]
        exact actualRecord.trans recorded.symm
    obtain ⟨middleTrace⟩ := (app).raw_trace_environment (inputs.map State.initial) horizon
      scheduler left current middle (.activate owner) currentTrace selected moved
    exact turnPolicy_callback_of_binding_paths relaxed profile execution.application.config ghost
      start initialReach ordered middle middlePath ghostPath owner event owned notPublication
      middleReady ghostReady ghostActive bindings ownRecords middleTrace
  · intro left current _ valid _ next reached
    refine ⟨?_, valid.2.trans
      (reactive_round_graph_steps timeouts leaks scheduler players current next reached)⟩
    obtain ⟨used, before⟩ := valid.1
    refine ⟨used + 1, ?_⟩
    rw [(app).runRounds_add scheduler players used 1, PMF.mem_support_bind_iff]
    exact ⟨current, before, by
      simpa only [ReactiveApplication.runRounds, PMF.bind_pure] using reached⟩
  · intro entry member turn
    exact untouched event startBefore le_rfl owned owner entry member
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1

end Vegas
