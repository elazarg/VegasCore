module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Failure.StoredBinding
public import Vegas.Ledger.Outcome.EffectiveOpening
public import Vegas.EventGraph.Prefix.BindingChain
public import Vegas.Ledger.Concurrent.BindingPrefixSampling

@[expose] public section

/-! # Jointly predrawing private bindings for compiled clients

A chosen set of compiled owners can draw their binding decisions before the
complete stopped ledger execution. The joint draw uses the existing canonical
graph run, while other clients and the stopping predicate stay unchanged.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Joint predrawing preserves the full stopped ledger execution law. -/
theorem ledger_binding_subfamily_mixture
    {horizon ledgerCount remaining turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (compiled : Player → Prop) [DecidablePred compiled]
    (background : Player → (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (execution : (app).Execution)
    {seed : graph.Inputs}
    (initialReach : execution.application.config.Reachable seed)
    (start bindingCount : Nat) (ordered : execution.application.config.cut.IsPrefix start)
    (clear : execution.application.config.disqualified = ∅)
    (bounded : start + bindingCount ≤ graph.order.eventCount)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + bindingCount →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (truthful : ∀ owner, compiled owner → OwnSubmissionsAtTurn timeouts leaks execution owner)
    (untouched : ∀ owner, compiled owner →
      ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + bindingCount →
      graph.actor? event = some owner → Untouched event execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining + ledgerCount, none, execution⟩)) :
    let reference := graph.prefixProfile profile
    let clients := fun reference => turnPolicy timeouts leaks
      bound turns
      firstTurnTiming reference
    let prescribed := fun reference actor =>
      if compiled actor then clients reference actor else background actor
    (app).runUntil builder (prescribed reference) stop ledgerCount execution =
      (graph.runPlan (graph.policyPlan reference graph.canonicalScheduler) bindingCount
        execution.application.config).bind fun ghost =>
          (app).runUntil builder
            (prescribed (graph.prefixProfile (graph.freezeBindingsBefore profile start
              (start + bindingCount) ghost))) stop ledgerCount execution := by
  classical
  intro reference clients prescribed
  let sourceRun := graph.runPlan (graph.policyPlan reference graph.canonicalScheduler)
  let frozen := fun rank ghost =>
    graph.prefixProfile (graph.freezeBindingsBefore profile start rank ghost)
  let onLedger := fun reference => (app).runUntil builder (prescribed reference) stop ledgerCount
    execution
  have advance : ∀ rest past (ghost : graph.Config), past + rest ≤ bindingCount →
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
        obtain ⟨ghostOrdered, ghostPath, ghostClear, _, ghostRecords⟩ :=
          runPlan_submitted_binding_frame reference past start execution.application.config ordered
            clear (by omega) (fun event _ _ owner actor observation active action member =>
              submits owner event actor _ _ action member)
            (fun event lower upper => bindings event lower (by omega)) ghost supported
        let event : graph.EventId := ⟨start + past, by omega⟩
        have ready : ghost.cut.Ready event := ghostOrdered.ready event.isLt
        obtain ⟨owner, payload, binding⟩ := bindings event (Nat.le_add_right _ _)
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
                (clients (fixAction (frozen (start + past) ghost) event action) owner)
              else prescribed (frozen (start + past) ghost) := by
          funext actor
          by_cases same : actor = owner
          · subst actor
            by_cases selected : compiled owner
            · simp only [prescribed, ite_eq_left selected, Function.update_self]
            · simp only [prescribed, ite_eq_right selected]
          · have unchanged := turnPolicy_fixAction_of_ne (timeouts := timeouts) (leaks := leaks)
              bound turns (frozen (start + past) ghost) action owned same
            split
            · rw [Function.update_of_ne same]
              simp only [prescribed, clients, unchanged]
            · simp only [prescribed, clients, unchanged]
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
            refine turnPolicy_binding_prefix_mixture builder bound relaxed _ owner event owned
              (by rw [binding]; exact id) _ (by
                simp only [prescribed, ite_eq_left selected, clients, frozen]) stop execution
              initialReach start ordered ghost ghostPath ready active
              (fun prior lower upper => bindings prior lower (by
                have : prior.val < start + past := upper
                omega)) ?_ (truthful owner selected)
              (fun prior lower upper actor => untouched owner selected prior lower (by
                have : prior.val ≤ start + past := upper
                omega) actor) trace
            intro prior lower earlier actor
            obtain ⟨actual, ty, kind, value, recorded, output⟩ := ghostRecords prior lower earlier
            obtain rfl : actual = owner := Option.some.inj
              ((EventCode.actor_eq_of_binding (graph.nodes prior) kind).symm.trans actor)
            exact ⟨ty, kind, value, fun observation active =>
              freezeBindingsBefore_binding profile start _ ghost actual prior actor _ _
                ⟨lower, earlier⟩ kind value output, recorded⟩
          · simp only [onLedger, fixes, ite_eq_right selected, PMF.bind_const]
        rw [firstLaw rest, drawn]
        simp only [PMF.bind_bind]
        apply bind_congr_on_support _
        intro action selected
        have onward (next : graph.Config) (moved : next ∈ (ghost.step event ready action).support) :
            onLedger (fixAction (frozen (start + past) ghost) event action) =
              (sourceRun rest next).bind
              fun final => onLedger (frozen (start + past + (rest + 1)) final) := by
          obtain ⟨value, chosen, _, _, _, output⟩ := step_submitted_binding_frame ghost ghostClear
            event ready owner payload binding action (by
              rw [actionDistribution_of_actor reference ghost owned, dite_eq_right active]
                at selected
              exact submits owner event owned _ _ action selected) next moved
          have step : frozen (start + (past + 1)) next =
              fixAction (frozen (start + past) ghost) event action :=
            congrArg graph.prefixProfile (freezeBindingsBefore_succ profile start event
              (Nat.le_add_right _ _) ready action moved binding value chosen output)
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
  have result := advance bindingCount 0 execution.application.config (by omega) (by
    simp only [sourceRun, runPlan, PMF.mem_support_pure_iff])
  simpa only [Nat.add_zero, frozen, freezeBindingsBefore_at_start] using result

/-- Sample the honest table from the source origin while preserving the full ledger law. -/
theorem ledger_binding_unilateral_source_mixture
    {horizon ledgerCount remaining turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (deviator : Player) (deviation : (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (execution : (app).Execution)
    {seed : graph.Inputs}
    (initialReach : execution.application.config.Reachable seed)
    (sourceOrigin : graph.sequentialize.Config)
    (same : runKey execution.application.config = runKey (graph.fromSequentialConfig sourceOrigin))
    (start bindingCount : Nat) (ordered : sourceOrigin.cut.IsPrefix start)
    (clear : sourceOrigin.disqualified = ∅)
    (bounded : start + bindingCount ≤ graph.order.eventCount)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + bindingCount →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (truthful : ∀ owner, owner ≠ deviator → OwnSubmissionsAtTurn timeouts leaks execution owner)
    (untouched : ∀ owner, owner ≠ deviator →
      ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + bindingCount →
      graph.actor? event = some owner → Untouched event execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining + ledgerCount, none, execution⟩)) :
    let clients := fun reference => turnPolicy timeouts leaks
      bound turns
      firstTurnTiming reference
    let players := fun reference => Function.update (clients reference) deviator deviation
    let placeholder := Function.update profile deviator
      (submittedFailurePolicy (graph := graph.sequentialize) deviator)
    (app).runUntil builder (players (graph.prefixProfile profile)) stop ledgerCount execution =
      (graph.sequentialize.runPlan (graph.sequentialize.policyPlan
        (graph.sequentialize.prefixProfile placeholder)
          graph.sequentialize.canonicalScheduler) bindingCount sourceOrigin).bind fun ghost =>
            (app).runUntil builder (players (graph.sequentialize.prefixProfile
              (graph.sequentialize.freezeBindingsBefore profile start
                (start + bindingCount) ghost))) stop ledgerCount execution := by
  classical
  intro clients players placeholder
  have actualOrdered : execution.application.config.cut.IsPrefix start := by
    have cut : execution.application.config.cut = (graph.fromSequentialConfig sourceOrigin).cut :=
      congrArg Prod.fst same
    rw [cut]
    exact ordered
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
    · simp only [prescribed, players, ite_eq_left own, Function.update_of_ne own]
  have drawn := ledger_binding_subfamily_mixture (timeouts := timeouts) (leaks := leaks)
      (turns := turns) builder bound relaxed profile submits
    (fun owner => owner ≠ deviator) (fun _ => deviation) stop execution initialReach start
      bindingCount
    actualOrdered actualClear bounded bindings truthful untouched trace
  change (app).runUntil builder (prescribed (graph.prefixProfile profile)) stop ledgerCount
    execution =
    (graph.runPlan (graph.policyPlan (graph.prefixProfile profile) graph.canonicalScheduler)
      bindingCount
      execution.application.config).bind (fun ghost => (app).runUntil builder
        (prescribed (graph.prefixProfile (graph.freezeBindingsBefore profile start
          (start + bindingCount) ghost))) stop ledgerCount execution) at drawn
  simp_rw [prescribedEq] at drawn
  have normalized := drawn.trans (runPlan_canonical_prefixProfile_bind_frozen_fromSequential
    (graph := graph) profile bindingCount start (start + bindingCount) execution.application.config
      sourceOrigin same
      (fun reference => (app).runUntil builder (players reference) stop ledgerCount execution))
  change (app).runUntil builder (players (graph.prefixProfile profile)) stop ledgerCount execution
    =
    (graph.sequentialize.runPlan (graph.sequentialize.policyPlan
      (graph.sequentialize.prefixProfile profile) graph.sequentialize.canonicalScheduler)
      bindingCount sourceOrigin).bind (fun ghost => (app).runUntil builder
        (players (graph.sequentialize.prefixProfile (graph.sequentialize.freezeBindingsBefore
          profile start (start + bindingCount) ghost))) stop ledgerCount execution) at normalized
  have prefixSubmits (base : graph.sequentialize.BehavioralProfile)
      (baseSubmits : graph.sequentialize.SubmitsBindings base) :
      graph.sequentialize.SubmitsBindings (graph.sequentialize.prefixProfile base) := by
    intro owner event actor observation active action supported
    exact baseSubmits owner event actor _ _ action supported
  have placeholderSubmits : graph.sequentialize.SubmitsBindings placeholder := by
    intro owner event actor observation active action supported
    dsimp only [placeholder] at supported
    by_cases own : owner = deviator
    · subst owner
      rw [Function.update_self] at supported
      exact graph.sequentialize.policySubmitsBindings_submitPolicy deviator _ event actor
        observation active action supported
    · rw [Function.update_of_ne own] at supported
      exact submits owner event actor observation active action supported
  have playersEq (left right : graph.BehavioralProfile)
      (policies : ∀ owner, owner ≠ deviator → left owner = right owner) :
      players left = players right :=
    by
    funext owner
    by_cases own : owner = deviator
    · subst owner
      simp only [players, Function.update_self]
    · simp only [players, Function.update_of_ne own]
      exact turnPolicy_eq_of_owner (timeouts := timeouts) (leaks := leaks) bound turns
        firstTurnTiming
        left right owner (policies owner own)
  apply normalized.trans
  refine runPlan_bind_frozen_of_bindingObservers (graph := graph.sequentialize) deviator profile
    (graph.sequentialize.prefixProfile profile)
    (graph.sequentialize.prefixProfile placeholder) (prefixSubmits profile submits)
    (prefixSubmits placeholder placeholderSubmits) ?_ bindingCount start (start + bindingCount)
    sourceOrigin sourceOrigin ordered ordered bounded bindings rfl
    (fun reference => (app).runUntil builder (players reference) stop ledgerCount execution) ?_
  · intro owner foreign
    change graph.sequentialize.prefixPolicy owner (profile owner) =
      graph.sequentialize.prefixPolicy owner (Function.update profile deviator
        (submittedFailurePolicy (graph := graph.sequentialize) deviator) owner)
    rw [Function.update_of_ne foreign]
  · intro left right policies
    exact congrArg (fun reference => (app).runUntil builder reference stop ledgerCount execution)
      (playersEq left right policies)

end Vegas

namespace Vegas

open EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Effective-opening clients predraw the same ordinary source binding table. -/
theorem ledger_binding_unilateral_effective_source_mixture
    {horizon ledgerCount remaining turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (deviator : Player) (deviation : (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (execution : (app).Execution)
    {seed : graph.Inputs}
    (initialReach : execution.application.config.Reachable seed)
    (sourceOrigin : graph.sequentialize.Config)
    (same : runKey execution.application.config = runKey (graph.fromSequentialConfig sourceOrigin))
    (start bindingCount : Nat) (ordered : sourceOrigin.cut.IsPrefix start)
    (clear : sourceOrigin.disqualified = ∅)
    (bounded : start + bindingCount ≤ graph.order.eventCount)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + bindingCount →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (truthful : ∀ owner, owner ≠ deviator → OwnSubmissionsAtTurn timeouts leaks execution owner)
    (untouched : ∀ owner, owner ≠ deviator →
      ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + bindingCount →
      graph.actor? event = some owner → Untouched event execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining + ledgerCount, none, execution⟩)) :
    let clients := fun raw => turnPolicy timeouts leaks bound turns
      firstTurnTiming (effectiveOpening (graph.prefixProfile raw))
    let players := fun raw => Function.update (clients raw) deviator deviation
    let placeholder := Function.update profile deviator
      (submittedFailurePolicy (graph := graph.sequentialize) deviator)
    (app).runUntil builder (players profile) stop ledgerCount execution =
      (graph.sequentialize.runPlan (graph.sequentialize.policyPlan
        (graph.sequentialize.prefixProfile placeholder)
          graph.sequentialize.canonicalScheduler) bindingCount sourceOrigin).bind fun ghost =>
            (app).runUntil builder (players (graph.sequentialize.freezeBindingsBefore profile
              start (start + bindingCount) ghost)) stop ledgerCount execution := by
  have law := ledger_binding_unilateral_source_mixture (turns := turns) builder bound relaxed
    (effectiveOpening (graph := graph) profile) submits.effectiveOpening deviator deviation stop
      execution
      initialReach sourceOrigin same start bindingCount ordered clear bounded bindings truthful
        untouched trace
  dsimp only at law
  have sourceDistribution : graph.sequentialize.runPlan (graph.sequentialize.policyPlan
      (graph.sequentialize.prefixProfile
        (Function.update (effectiveOpening (graph := graph) profile) deviator
          (submittedFailurePolicy (graph := graph.sequentialize) deviator)))
      graph.sequentialize.canonicalScheduler) bindingCount sourceOrigin =
      graph.sequentialize.runPlan (graph.sequentialize.policyPlan
        (graph.sequentialize.prefixProfile (Function.update profile deviator
          (submittedFailurePolicy (graph := graph.sequentialize) deviator)))
        graph.sequentialize.canonicalScheduler) bindingCount sourceOrigin := by
    apply runPlan_canonical_prefix_congr (graph := graph.sequentialize) _ _ bindingCount
      start sourceOrigin ordered bounded
    intro event lower upper who actor observation active
    simp only [prefixProfile, prefixPolicy]
    by_cases own : who = deviator
    · subst who
      simp only [Function.update_self]
    · simp only [Function.update_of_ne own]
      obtain ⟨owner, payload, outputEq⟩ := bindings event lower upper
      exact effectiveOpening_of_not_publication profile (by rw [outputEq]; exact id) actor _ _
  rw [sourceDistribution] at law
  have frozen (ghost : graph.sequentialize.Config) :
      graph.sequentialize.freezeBindingsBefore (effectiveOpening (graph := graph) profile)
          start (start + bindingCount) ghost =
        effectiveOpening (graph := graph)
          (graph.sequentialize.freezeBindingsBefore profile
          start (start + bindingCount) ghost) := by
    change graph.freezeBindingsBefore (effectiveOpening (graph := graph) profile)
        start (start + bindingCount) (graph.fromSequentialConfig ghost) =
      effectiveOpening (graph := graph)
        (graph.freezeBindingsBefore profile
        start (start + bindingCount) (graph.fromSequentialConfig ghost))
    exact (effectiveOpening_freezeBindingsBefore profile start (start + bindingCount) _).symm
  have prefixed (raw : graph.BehavioralProfile) :
      graph.sequentialize.prefixProfile (effectiveOpening (graph := graph) raw) =
        effectiveOpening (graph := graph)
          (graph.prefixProfile raw) := by
    change graph.prefixProfile (effectiveOpening (graph := graph) raw) = _
    exact prefixProfile_effectiveOpening (graph := graph) raw
  simpa only [frozen, prefixed, prefixProfile_effectiveOpening] using law

end Vegas
