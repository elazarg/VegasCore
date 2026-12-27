module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Canonical.SeenCompletion
public import Vegas.Ledger.Event.ChanceCompletion
public import Vegas.Ledger.View.Event
public import Vegas.Ledger.ProgramOrder.PrefixPolicy
public import GameTheoryExtensions.Math.Probability.ObservedChoice

@[expose] public section

/-! # An event that the deviating player sees

One player deviates, and the next event is its own or a random draw. In both cases the player sees
the whole step (`Vegas.EventGraph.completeSeen_of_step`). So the step of the ledger can be read off
what the player sees of the ledger, and this gives the policy in the program that takes the same
step.
-/

noncomputable section

namespace Vegas

open EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph.sequentialize}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize)}

local notation "G" => graph.sequentialize
local notation "app" => reactiveApplication deadlines leaks

/-- Once the next event is complete, the ledger has taken one step of the program. -/
private theorem stoppedAt_exists_step {inputs : PMF (G).Inputs} {horizon : Nat}
    {builder : (app).Builder} {players : Player → (app).Policy} {event : (G).EventId}
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder)
    {start final : (app).Execution}
    (stopped : StoppedAt inputs horizon builder players event.val start)
    (reached : final ∈ ((app).runUntilHorizon builder players
      (fun current => event ∈ current.application.config.cut.completed) horizon start).support) :
    event ∈ final.application.config.cut.completed ∧
      ∃ action, Config.rankPrefix (event.val + 1) final.application.config ∈
          ((Config.rankPrefix event.val start.application.config).step event stopped.ready
            action).support ∧
        Relation.ReflTransGen Config.Step
          (Config.rankPrefix (event.val + 1) final.application.config)
          final.application.config := by
  have completed : event ∈ final.application.config.cut.completed := by
    by_cases done : event ∈ start.application.config.cut.completed
    · unfold ReactiveApplication.runUntilHorizon at reached
      rw [(app).runUntil_of_stop builder players _ _ start done, PMF.mem_support_pure_iff]
        at reached
      exact reached ▸ done
    · exact (runUntilHorizon_event_progress completes event start final stopped.supported
        stopped.within done reached).2.2.1
  let before := Config.rankPrefix event.val start.application.config
  have drained : start.application.config = State.drainConfig before := stopped.drained
  refine ⟨completed, Config.exists_step_rankPrefix_of_path stopped.ordered
    (fun _ other => graph.sequentialize_ready_unique _ other stopped.ready) ?_ completed⟩
  refine .trans ?_ (reactive_runUntil_graph_steps deadlines leaks builder players _ _
    start final reached)
  change Relation.ReflTransGen Config.Step before _
  rw [drained]
  exact (State.ofConfig before).drain_graph_steps

/-- The ledger draws a value with the law of the program. -/
private theorem stoppedAt_chance_distribution {inputs : PMF (G).Inputs} {horizon : Nat}
    {builder : (app).Builder} {players : Player → (app).Policy} {event : (G).EventId}
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder)
    (ownerless : (G).actor? event = none) {start : (app).Execution}
    (stopped : StoppedAt inputs horizon builder players event.val start) :
    ((app).runUntilHorizon builder players
        (fun current => event ∈ current.application.config.cut.completed) horizon start).map
          (fun final => Config.rankPrefix (event.val + 1) final.application.config) =
      (Config.rankPrefix event.val start.application.config).step event stopped.ready
        (EventCode.actionOfActorNone ((G).nodes event) ownerless) := by
  let before := Config.rankPrefix event.val start.application.config
  have ready : before.cut.Ready event := stopped.ready
  have same : start.application.config = before :=
    stopped.config_eq fun _ acting => nomatch ownerless.symm.trans acting
  have running : start.application.config.cut.Ready event := same ▸ ready
  let action := EventCode.actionOfActorNone ((G).nodes event) ownerless
  have law := congrArg (PMF.map (Config.rankPrefix (event.val + 1)))
    (chance_completed_config_distribution deadlines leaks
      (fun next => (graph.sequentialize_solitary next).ownerSolitary) builder players event
      ownerless (graph.sequentialize_solitary event) (horizon - start.environmentRecall.length)
      start running (fun _ reached => (stoppedAt_exists_step completes stopped reached).1))
  rw [PMF.map_comp, PMF.map_comp, show start.application.config.step event running action =
    before.step event ready action by congr 1] at law
  refine law.trans ((map_congr_on_support _ fun primary moved => ?_).trans (PMF.map_id _))
  refine Config.rankPrefix_of_path ?_ (State.ofConfig primary).drain_graph_steps
  change primary.cut.IsPrefix _
  rw [before.step_cut event ready action primary moved]
  exact stopped.ordered.complete_at event ready rfl

/-- **An event that the deviating player sees.** At its own event, and while a value is drawn, the
deviating player has a policy in the program that takes the step of the ledger. -/
theorem ledgerPrefix_seen_policyStep {horizon turns : Nat} (builder : (app).Builder)
    (bound : (G).EventId → Nat) (inputs : PMF (G).Inputs) (reference : (G).BehavioralProfile)
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder)
    (deviator : Player) (deviation : (app).Policy) (event : (G).EventId)
    (sees : ∀ owner, (G).actor? event = some owner → owner = deviator) :
    LedgerPrefixPolicyStep builder
      (Function.update (turnPolicy deadlines leaks bound turns firstTurnTiming reference) deviator
        deviation) inputs horizon reference deviator event := by
  classical
  intro noise factor
  let players := Function.update (turnPolicy deadlines leaks bound turns firstTurnTiming reference)
    deviator deviation
  let prior := ledgerPrefix deadlines leaks builder players inputs horizon event.val
  let config := fun execution : (app).Execution =>
    Config.rankPrefix event.val execution.application.config
  let after := fun execution : (app).Execution =>
    Config.rankPrefix (event.val + 1) execution.application.config
  let traffic := bindingTraffic deadlines leaks deviator
  let observe := (G).playerObserve deviator
  let phase := (app).runUntilHorizon builder players
    (fun current => event ∈ current.application.config.cut.completed) horizon
  have serial : (G).ActorSerial := fun next => (graph.sequentialize_solitary next).ownerSolitary
  have facts (start : (app).Execution) (member : start ∈ prior.support) :
      StoppedAt inputs horizon builder players event.val start :=
    ledgerPrefix_supported deadlines leaks builder players inputs horizon completes
      event.val event.isLt.le start member
  have ready (start : (app).Execution) (member : start ∈ prior.support) :
      (config start).cut.Ready event := (facts start member).ready
  have history (start : (app).Execution) (member : start ∈ prior.support) :
      HonestHistory inputs horizon builder bound (· ≠ deviator) start :=
    .of_roundsFrom serial (fun _ other => Function.update_of_ne other _ _)
      (facts start member).supported (facts start member).within
  have moves (start : (app).Execution) (member : start ∈ prior.support)
      (final : (app).Execution) (reached : final ∈ (phase start).support) :
      ∃ action, after final ∈ ((config start).step event (ready start member) action).support ∧
        Relation.ReflTransGen Config.Step (after final) final.application.config :=
    (stoppedAt_exists_step completes (facts start member) reached).2
  let fallback : (G).Action event :=
    (moves _ prior.support_nonempty.choose_spec _
      (phase prior.support_nonempty.choose).support_nonempty.choose_spec).choose
  let pick := fun extra : BindingTraffic deadlines leaks =>
    seenCompletion event extra.2.2.2.2.1.observation
  let advance := completeSeen event fallback
  have picked (start : (app).Execution) (member : start ∈ prior.support)
      (final : (app).Execution) (reached : final ∈ (phase start).support) :
      pick (traffic final) = seenCompletion event (observe (after final)) := by
    obtain ⟨action, moved, path⟩ := moves start member final reached
    exact seenCompletion_of_path deviator event (ready start member) action moved path
  have advanced (start : (app).Execution) (member : start ∈ prior.support)
      (final : (app).Execution) (reached : final ∈ (phase start).support) :
      advance (config start) (pick (traffic final)) = after final := by
    obtain ⟨action, moved, _⟩ := moves start member final reached
    rw [picked start member final reached]
    exact completeSeen_of_step sees (config start) (ready start member) fallback action moved
  obtain ⟨kernel, nextNoise, realized, joint⟩ := exists_read_choice_factorization prior config
    traffic observe noise factor phase traffic
    (fun left leftMember right rightMember same =>
      event_traffic_congr serial builder bound turns reference reference deviator deviation event
        (graph.sequentialize_solitary event) (history left leftMember) (history right rightMember)
        (fun pending => ((facts left leftMember).prefixBoundary pending).ordered.ready event.isLt)
        (fun owner owned other => (other (sees owner owned)).elim) same)
    pick advance observe
    (fun left leftMember leftFinal leftReached right rightMember rightFinal rightReached same => by
      rw [advanced left leftMember leftFinal leftReached,
        advanced right rightMember rightFinal rightReached] at same
      obtain ⟨leftAction, leftMoved, _⟩ := moves left leftMember leftFinal leftReached
      obtain ⟨rightAction, rightMoved, _⟩ := moves right rightMember rightFinal rightReached
      constructor
      · exact (beforeCompletion_playerObserve_of_step deviator _ event _ leftAction _
          leftMoved).symm
          |>.trans ((congrArg (beforeCompletion event) same).trans
            (beforeCompletion_playerObserve_of_step deviator _ event _ rightAction _ rightMoved))
      · rw [picked left leftMember leftFinal leftReached,
          picked right rightMember rightFinal rightReached]
        exact congrArg (seenCompletion event) same)
  let policy : (G).BehavioralPolicy deviator := fun other owned observed active =>
    if equal : event = other then
      equal ▸ (kernel observed).map fun seen => seen.1.getD fallback
    else reference deviator other owned observed active
  refine ⟨policy, nextNoise, ?_⟩
  have readable : (ledgerPrefix deadlines leaks builder players inputs horizon
      (event.val + 1)).map (fun final => (after final, traffic final)) =
      prior.bind fun start => (phase start).map fun final =>
        (advance (config start) (pick (traffic final)), traffic final) := by
    rw [ledgerPrefix_succ, PMF.map_bind]
    apply bind_congr_on_support _
    intro start member
    apply map_congr_on_support _
    intro final reached
    exact congrArg (·, traffic final) (advanced start member final reached).symm
  refine readable.trans (joint.trans (congrArg (fun law => PMF.bind law _) ?_))
  cases owned : (G).actor? event with
  | none =>
      have marginal := congrArg (PMF.map Prod.fst) (readable.trans joint)
      rw [ledgerPrefix_succ] at marginal
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_fun_const, PMF.bind_pure]
        at marginal
      rw [← marginal, PMF.bind_map]
      apply bind_congr_on_support _
      intro start member
      refine (stoppedAt_chance_distribution completes owned (facts start member)).trans ?_
      change _ = (G).runPlan _ 1 (config start)
      rw [runPlan_one_at_prefix _ _ event (facts start member).ordered, eventStep,
        actionDistribution_of_ownerless _ _ owned, PMF.pure_bind]
  | some owner =>
      obtain rfl := sees owner owned
      rw [PMF.bind_map, PMF.bind_map]
      apply bind_congr_on_support _
      intro start member
      have ordered : (config start).cut.IsPrefix event.val := (facts start member).ordered
      change (kernel (observe (config start))).map (advance (config start)) = (G).runPlan _ 1 _
      rw [runPlan_one_at_prefix _ _ event ordered, eventStep, actionDistribution_of_actor _ _ owned]
      have taken : (kernel (observe (config start))).map (advance (config start)) =
          (kernel (observe (config start))).bind fun seen =>
            (config start).step event (ready start member) (seen.1.getD fallback) := by
        rw [← PMF.bind_pure_comp]
        apply bind_congr_on_support _
        intro seen chosen
        obtain ⟨other, otherMember, same, final, reached, rfl⟩ := realized start member seen chosen
        obtain ⟨action, moved, _⟩ := moves other otherMember final reached
        obtain ⟨next, law⟩ := (config other).step_eq_pure_of_actor event (ready other otherMember)
          action owner owned
        have step : (config other).step event (ready other otherMember)
            ((pick (traffic final)).1.getD fallback) =
              PMF.pure (advance (config other) (pick (traffic final))) := by
          rw [advanced other otherMember final reached, picked other otherMember final reached]
          refine (step_recalledAction sees (config other) (ready other otherMember) fallback action
            moved).trans ?_
          rw [law, PMF.mem_support_pure_iff] at moved
          rw [law, moved]
        simpa only [same, Function.comp_apply] using step.symm
      rw [taken]
      by_cases inactive : owner ∈ (config start).disqualified
      · rw [dite_eq_left inactive, PMF.pure_bind]
        refine Eq.trans ?_ (PMF.bind_const (kernel (observe (config start))) _)
        apply bind_congr_on_support _
        intro seen _
        exact (config start).step_eq_of_disqualified event (ready start member) owner owned inactive
          _ _
      · simp only [dite_eq_right inactive, Function.update_self, policy, dite_eq_left,
          PMF.bind_map, Function.comp_def]
        rfl

end Vegas
