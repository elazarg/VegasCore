module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Failure.StoredBinding
public import Vegas.Ledger.Outcome.EffectiveOpening
public import Vegas.EventGraph.Prefix.BindingChain
public import Vegas.EventGraph.Prefix.Deviation
public import Vegas.Ledger.Concurrent.BindingPrefixSampling
public import Vegas.EventGraph.Relaxation.Intervals

@[expose] public section

/-! # Drawing the commitments of a run before the run

The commitments that a set of clients will make in a run of commitments can be drawn in the graph
before the ledger runs. The other clients and the stop are arbitrary.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

section

variable {horizon turns start finish : Nat}
  {builder : (reactiveApplication deadlines leaks).Builder} {bound : graph.EventId → Nat}
  (relaxed : graph.RevealRelaxedOrdered) (profile : graph.BehavioralProfile)
  (submits : graph.SubmitsBindings profile) (commits : CommitRun graph start finish)
  (stop : (reactiveApplication deadlines leaks).Execution → Prop) [DecidablePred stop]
  {execution : (reactiveApplication deadlines leaks).Execution}

include relaxed submits commits in
/-- **The commitments of a run can be drawn first.** The `compiled` players play `profile`. Their
commitments from `start` to `finish` may be drawn in the graph before the ledger runs. The other
clients and the stop are arbitrary. -/
theorem ledger_binding_subfamily_mixture (compiled : Player → Prop) [DecidablePred compiled]
    (background : Player → (app).Policy)
    (began : HonestPrefix inputs horizon builder bound compiled start execution)
    (clear : execution.application.config.disqualified = ∅) :
    let prescribed := fun reference actor =>
      if compiled actor then turnPolicy deadlines leaks bound turns firstTurnTiming reference actor
      else background actor
    (app).runUntilHorizon builder (prescribed (graph.prefixProfile profile)) stop horizon
        execution =
      (graph.runPlan (graph.policyPlan (graph.prefixProfile profile) graph.canonicalScheduler)
        (finish - start) execution.application.config).bind fun ghost =>
          (app).runUntilHorizon builder (prescribed (graph.prefixProfile
            (graph.freezeBindingsBefore profile start finish ghost))) stop horizon execution := by
  classical
  intro prescribed
  let reference := graph.prefixProfile profile
  let sourceRun := graph.runPlan (graph.policyPlan reference graph.canonicalScheduler)
  let frozen := fun rank ghost =>
    graph.prefixProfile (graph.freezeBindingsBefore profile start rank ghost)
  let onLedger := fun reference => (app).runUntilHorizon builder (prescribed reference) stop
    horizon execution
  have within : start + (finish - start) = finish := Nat.add_sub_of_le commits.nonempty.le
  have bounded := commits.bounded
  have advance : ∀ rest past (ghost : graph.Config), past + rest ≤ finish - start →
      ghost ∈ (sourceRun past execution.application.config).support →
      onLedger (frozen (start + past) ghost) = (sourceRun rest ghost).bind
        fun final => onLedger (frozen (start + past + rest) final) := by
    intro rest
    induction rest with
    | zero =>
        intro past ghost _ _
        simp only [Nat.add_zero, sourceRun, runPlan, PMF.pure_bind]
    | succ rest ih =>
        intro past ghost below supported
        obtain ⟨ghostOrdered, ghostPath, ghostClear, ghostRecords⟩ :=
          runPlan_submitted_binding_frame reference submits.prefix past start
            execution.application.config began.ordered clear (by omega)
            (fun event lower upper => commits.bindings event lower (by omega)) ghost supported
        let event : graph.EventId := ⟨start + past, by omega⟩
        have ready : ghost.cut.Ready event := ghostOrdered.ready event.isLt
        obtain ⟨owner, payload, binding⟩ := commits.bindings event (Nat.le_add_right _ _)
          (by change start + past < _; omega)
        have owned : graph.actor? event = some owner :=
          EventCode.actor_eq_of_binding (graph.nodes event) binding
        have active : owner ∉ ghost.disqualified := by rw [ghostClear]; simp
        have firstLaw (fuel : Nat) : sourceRun (fuel + 1) ghost =
            (actionDistribution reference ghost event).bind fun action =>
              (ghost.step event ready action).bind (sourceRun fuel) := by
          dsimp only [sourceRun]
          rw [runPlan_canonical_actor reference fuel ghost event ready (fun other pending => by
              by_contra earlier
              exact pending ((ghostOrdered.2 other).mpr (not_le.mp earlier))) owner owned active,
            actionDistribution_of_actor reference ghost owned, dite_eq_right active]
        have fixes (action : graph.Action event) :
            prescribed (fixAction (frozen (start + past) ghost) event action) =
              if compiled owner then
                Function.update (prescribed (frozen (start + past) ghost)) owner
                (turnPolicy deadlines leaks bound turns firstTurnTiming
                  (fixAction (frozen (start + past) ghost) event action) owner)
              else prescribed (frozen (start + past) ghost) := by
          funext actor
          by_cases same : actor = owner
          · subst actor
            by_cases selected : compiled owner
            · simp only [prescribed, ite_eq_left selected, Function.update_self]
            · simp only [prescribed, ite_eq_right selected]
          · have unchanged := turnPolicy_fixAction_of_ne (deadlines := deadlines) (leaks := leaks)
              bound turns (frozen (start + past) ghost) action owned same
            split
            · rw [Function.update_of_ne same]
              simp only [prescribed, unchanged]
            · simp only [prescribed, unchanged]
        have drawn : onLedger (frozen (start + past) ghost) =
            (actionDistribution reference ghost event).bind fun action =>
              onLedger (fixAction (frozen (start + past) ghost) event action) := by
          by_cases selected : compiled owner
          · simp only [onLedger, fixes, ite_eq_left selected]
            have sameLaw : actionDistribution (frozen (start + past) ghost) ghost event =
                actionDistribution reference ghost event := by
              rw [actionDistribution_of_actor _ _ owned, actionDistribution_of_actor _ _ owned,
                dite_eq_right active, dite_eq_right active]
              exact freezeBindingsBefore_at_rank profile start _ ghost owner event owned _ _ rfl
            rw [← sameLaw]
            exact turnPolicy_binding_prefix_mixture relaxed _ selected owned
              (by rw [binding]; exact id)
              (by simp only [prescribed, ite_eq_left selected, frozen]) stop began ghostPath
              ready active
              (fun prior lower upper => commits.bindings prior lower (by
                have : prior.val < start + past := upper
                omega))
              (freezeBindingsBefore_commitsFrom profile _ ghostRecords).prefix
          · simp only [onLedger, fixes, ite_eq_right selected, PMF.bind_const]
        rw [firstLaw rest, drawn]
        simp only [PMF.bind_bind]
        apply bind_congr_on_support _
        intro action selected
        have onward (next : graph.Config) (moved : next ∈ (ghost.step event ready action).support) :
            onLedger (fixAction (frozen (start + past) ghost) event action) =
              (sourceRun rest next).bind
              fun final => onLedger (frozen (start + past + (rest + 1)) final) := by
          obtain ⟨value, chosen, _, committed⟩ := step_submitted_binding_frame ghost ghostClear
            event ready binding action (by
              rw [actionDistribution_of_actor reference ghost owned, dite_eq_right active]
                at selected
              exact submits owner event owned _ _ action selected) next moved
          have step : frozen (start + (past + 1)) next =
              fixAction (frozen (start + past) ghost) event action :=
            congrArg graph.prefixProfile (freezeBindingsBefore_succ profile start event
              (Nat.le_add_right _ _) ready action moved binding value chosen committed.output)
          rw [← step, ih (past + 1) next (by omega) ?_]
          · rw [show start + (past + 1) + rest = start + past + (rest + 1) by omega]
          · rw [show sourceRun (past + 1) = _ from
              funext (graph.runPlan_add (graph.policyPlan reference graph.canonicalScheduler)
                past 1),
              PMF.mem_support_bind_iff]
            refine ⟨ghost, supported, ?_⟩
            change next ∈ (sourceRun (0 + 1) ghost).support
            rw [firstLaw 0, PMF.mem_support_bind_iff]
            exact ⟨action, selected, by simpa only [sourceRun, runPlan, PMF.bind_pure] using moved⟩
        exact (PMF.bind_const _ _).symm.trans (bind_congr_on_support _ onward)
  have result := advance (finish - start) 0 execution.application.config (by omega) (by
    simp only [sourceRun, runPlan, PMF.mem_support_pure_iff])
  simpa only [Nat.add_zero, within, frozen, freezeBindingsBefore_at_start] using result

variable (deviator : Player) (deviation : (reactiveApplication deadlines leaks).Policy)
  (began : HonestPrefix inputs horizon builder bound (· ≠ deviator) start execution)
  {sourceOrigin : graph.sequentialize.Config}
  (same : runKey execution.application.config = runKey (graph.fromSequentialConfig sourceOrigin))
  (clear : sourceOrigin.disqualified = ∅)

include relaxed submits commits began same clear

/-- The same for all clients but one, with the commitments drawn in the program instead of the
graph. The policy that takes the place of the deviating client there does not matter. -/
private theorem ledger_binding_unilateral_source_mixture :
    let players := fun reference => Function.update
      (turnPolicy deadlines leaks bound turns firstTurnTiming reference) deviator deviation
    let placeholder := Function.update profile deviator
      (submittedFailurePolicy (graph := graph.sequentialize) deviator)
    (app).runUntilHorizon builder (players (graph.prefixProfile profile)) stop horizon execution =
      (graph.sequentialize.runPlan (graph.sequentialize.policyPlan
        (graph.sequentialize.prefixProfile placeholder)
          graph.sequentialize.canonicalScheduler) (finish - start) sourceOrigin).bind fun ghost =>
            (app).runUntilHorizon builder (players (graph.sequentialize.prefixProfile
              (graph.sequentialize.freezeBindingsBefore profile start finish ghost))) stop
                horizon execution := by
  classical
  intro players placeholder
  let clients := turnPolicy deadlines leaks bound turns firstTurnTiming
  have ordered : sourceOrigin.cut.IsPrefix start := by
    have cut : execution.application.config.cut = (graph.fromSequentialConfig sourceOrigin).cut :=
      congrArg Prod.fst same
    have actual := began.ordered
    rw [cut] at actual
    exact actual
  have actualClear : execution.application.config.disqualified = ∅ := by
    have records := congrArg (fun key => key.2.2) same
    rw [disqualified_eq_of_completionOf_eq records, graph.fromSequentialConfig_disqualified, clear]
  let prescribed := fun reference actor =>
    if actor ≠ deviator then clients reference actor else deviation
  have prescribedEq (reference : graph.BehavioralProfile) :
      prescribed reference = players reference := by
    funext owner
    by_cases own : owner = deviator
    · subst owner
      simp only [prescribed, players, Function.update_self, ne_eq, not_true_eq_false, ite_false]
    · simp only [prescribed, players, clients, ite_eq_left own, Function.update_of_ne own]
  have drawn := ledger_binding_subfamily_mixture (turns := turns) relaxed profile submits commits
    stop (· ≠ deviator) (fun _ => deviation) began actualClear
  change (app).runUntilHorizon builder (prescribed (graph.prefixProfile profile)) stop horizon
    execution =
    (graph.runPlan (graph.policyPlan (graph.prefixProfile profile) graph.canonicalScheduler)
      (finish - start)
      execution.application.config).bind (fun ghost => (app).runUntilHorizon builder
        (prescribed (graph.prefixProfile (graph.freezeBindingsBefore profile start finish ghost)))
          stop horizon execution) at drawn
  simp_rw [prescribedEq] at drawn
  have normalized := drawn.trans (runPlan_canonical_prefixProfile_bind_frozen_fromSequential
    (graph := graph) profile (finish - start) start finish execution.application.config
      sourceOrigin same
      (fun reference => (app).runUntilHorizon builder (players reference) stop horizon execution))
  change (app).runUntilHorizon builder (players (graph.prefixProfile profile)) stop horizon
    execution =
    (graph.sequentialize.runPlan (graph.sequentialize.policyPlan
      (graph.sequentialize.prefixProfile profile) graph.sequentialize.canonicalScheduler)
      (finish - start) sourceOrigin).bind (fun ghost => (app).runUntilHorizon builder
        (players (graph.sequentialize.prefixProfile (graph.sequentialize.freezeBindingsBefore
          profile start finish ghost))) stop horizon execution) at normalized
  have placeholderSubmits : graph.sequentialize.SubmitsBindings placeholder :=
    EventGraph.SubmitsBindings.update graph.sequentialize submits deviator _
      (graph.sequentialize.policySubmitsBindings_submitPolicy deviator _)
  have playersEq (left right : graph.BehavioralProfile)
      (policies : ∀ owner, owner ≠ deviator → left owner = right owner) :
      players left = players right :=
    by
    funext owner
    by_cases own : owner = deviator
    · subst owner
      simp only [players, Function.update_self]
    · simp only [players, Function.update_of_ne own]
      exact turnPolicy_eq_of_owner (deadlines := deadlines) (leaks := leaks) bound turns
        firstTurnTiming
        left right owner (policies owner own)
  have within : start + (finish - start) = finish := Nat.add_sub_of_le commits.nonempty.le
  apply normalized.trans
  refine runPlan_bind_frozen_of_bindingObservers (graph := graph.sequentialize) deviator profile
    (graph.sequentialize.prefixProfile profile)
    (graph.sequentialize.prefixProfile placeholder)
    (SubmitsBindings.prefix (graph := graph.sequentialize) submits)
    placeholderSubmits.prefix ?_ (finish - start) start finish sourceOrigin sourceOrigin
    ordered ordered (within.trans_le commits.bounded)
    (fun event lower upper => commits.bindings event lower (upper.trans_eq within)) rfl
    (fun reference => (app).runUntilHorizon builder (players reference) stop horizon execution) ?_
  · intro owner foreign
    change graph.sequentialize.prefixPolicy owner (profile owner) =
      graph.sequentialize.prefixPolicy owner (Function.update profile deviator
        (submittedFailurePolicy (graph := graph.sequentialize) deviator) owner)
    rw [Function.update_of_ne foreign]
  · intro left right policies
    exact congrArg (fun reference => (app).runUntilHorizon builder reference stop horizon execution)
      (playersEq left right policies)

/-- **The commitments of the other clients can be drawn first**, in the program at the point where
the run starts, when these clients play the effective openings of a profile. -/
theorem ledger_binding_unilateral_effective_source_mixture :
    let players := fun raw => Function.update (turnPolicy deadlines leaks bound turns
      firstTurnTiming (effectiveOpening (graph.prefixProfile raw))) deviator deviation
    let placeholder := Function.update profile deviator
      (submittedFailurePolicy (graph := graph.sequentialize) deviator)
    (app).runUntilHorizon builder (players profile) stop horizon execution =
      (graph.sequentialize.runPlan (graph.sequentialize.policyPlan
        (graph.sequentialize.prefixProfile placeholder)
          graph.sequentialize.canonicalScheduler) (finish - start) sourceOrigin).bind fun ghost =>
            (app).runUntilHorizon builder (players (graph.sequentialize.freezeBindingsBefore
              profile start finish ghost)) stop horizon execution := by
  have within : start + (finish - start) = finish := Nat.add_sub_of_le commits.nonempty.le
  have law := ledger_binding_unilateral_source_mixture (turns := turns) relaxed
    (effectiveOpening (graph := graph) profile) submits.effectiveOpening commits stop deviator
    deviation began same clear
  dsimp only at law
  have sourceDistribution : graph.sequentialize.runPlan (graph.sequentialize.policyPlan
      (graph.sequentialize.prefixProfile
        (Function.update (effectiveOpening (graph := graph) profile) deviator
          (submittedFailurePolicy (graph := graph.sequentialize) deviator)))
      graph.sequentialize.canonicalScheduler) (finish - start) sourceOrigin =
      graph.sequentialize.runPlan (graph.sequentialize.policyPlan
        (graph.sequentialize.prefixProfile (Function.update profile deviator
          (submittedFailurePolicy (graph := graph.sequentialize) deviator)))
        graph.sequentialize.canonicalScheduler) (finish - start) sourceOrigin := by
    have ordered : sourceOrigin.cut.IsPrefix start := by
      have cut : execution.application.config.cut =
        (graph.fromSequentialConfig sourceOrigin).cut := congrArg Prod.fst same
      have actual := began.ordered
      rw [cut] at actual
      exact actual
    apply runPlan_canonical_prefix_congr (graph := graph.sequentialize) _ _ (finish - start)
      start sourceOrigin ordered (within.trans_le commits.bounded)
    intro event lower upper who actor observation active
    simp only [prefixProfile, prefixPolicy]
    by_cases own : who = deviator
    · subst who
      simp only [Function.update_self]
    · simp only [Function.update_of_ne own]
      obtain ⟨owner, payload, outputEq⟩ := commits.bindings event lower (upper.trans_eq within)
      exact effectiveOpening_of_not_publication profile (by rw [outputEq]; exact id) actor _ _
  rw [sourceDistribution] at law
  have frozen (ghost : graph.sequentialize.Config) :
      graph.sequentialize.freezeBindingsBefore (effectiveOpening (graph := graph) profile)
          start finish ghost =
        effectiveOpening (graph := graph)
          (graph.sequentialize.freezeBindingsBefore profile
          start finish ghost) := by
    change graph.freezeBindingsBefore (effectiveOpening (graph := graph) profile)
        start finish (graph.fromSequentialConfig ghost) =
      effectiveOpening (graph := graph)
        (graph.freezeBindingsBefore profile
        start finish (graph.fromSequentialConfig ghost))
    exact (effectiveOpening_freezeBindingsBefore profile start finish _).symm
  have prefixed (raw : graph.BehavioralProfile) :
      graph.sequentialize.prefixProfile (effectiveOpening (graph := graph) raw) =
        effectiveOpening (graph := graph)
          (graph.prefixProfile raw) := by
    change graph.prefixProfile (effectiveOpening (graph := graph) raw) = _
    exact prefixProfile_effectiveOpening (graph := graph) raw
  simpa only [frozen, prefixed, prefixProfile_effectiveOpening] using law

end

end Vegas
