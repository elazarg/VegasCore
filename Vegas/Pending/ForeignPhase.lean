module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.PrefixConfiguration
public import Vegas.Pending.CompletionTraffic
public import Vegas.Pending.EventTraffic
public import Vegas.Pending.FirstTurnAction
public import Vegas.Pending.FirstTurnMixture
public import Vegas.Pending.PhysicalPrefixPolicy
public import Vegas.Pending.ShownStep
public import GameTheory.Math.Probability.ConditionalObservation

@[expose] public section

/-! # An event of another player

One player deviates, and the next event belongs to another player, which follows the profile. Then
the ledger takes the same step as the program, and what the deviating player sees on the ledger is
still determined by what it sees in the program, up to independent noise. Commitments and reveals
are not distinguished: `Vegas.AcceptedAction` is the only condition on the action.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Checkpoint

variable {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- The joint law of the configuration and of the traffic when the event is complete. The prior may
contain executions in which the owner is already disqualified; there the ledger has completed the
event before the run starts. -/
private theorem foreign_checkpoint_traffic_factor (serial : graph.ActorSerial)
    {horizon turns : Nat} (scheduler : (app).Scheduler) (delay bound : graph.EventId → Nat)
    (reference : graph.BehavioralProfile)
    (contract : AsyncContract timeouts leaks (inputs.map State.initial) horizon scheduler
      delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (focal owner : Player) (deviation : (app).Policy) (foreign : owner ≠ focal)
    (event : graph.EventId) (owned : graph.actor? event = some owner)
    (solitary : graph.Solitary event) (prior : PMF (app).Execution)
    (config : (app).Execution → graph.Config) :
    let traffic := bindingTraffic timeouts leaks focal
    let observe := graph.playerObserve focal
    let players := Function.update (turnPolicy timeouts leaks bound turns firstTurnTiming reference)
      focal deviation
    let stop := fun final : (app).Execution => event ∈ final.application.config.cut.completed
    let phase := (app).runUntilHorizon scheduler players stop horizon
    ∀ noise : graph.PlayerObservation focal → PMF (BindingTraffic timeouts leaks),
      prior.map (fun start => (config start, traffic start)) =
        (prior.map config).bind (fun before =>
          (noise (observe before)).map fun extra => (before, extra)) →
      (∀ start ∈ prior.support, (config start).cut.Ready event) →
      (∀ start ∈ prior.support, start.application.config = State.drainConfig (config start)) →
      (∀ start ∈ prior.support, owner ∉ (config start).defaulted →
        PrefixBoundary (inputs.map State.initial) scheduler players event.val start) →
      (∀ start ∈ prior.support, start.environmentRecall.length ≤ horizon) →
      (∀ start ∈ prior.support, owner ∉ (config start).defaulted →
        ∀ action ∈ (actionDistribution reference (config start) event).support,
          AcceptedAction (config start) event action) →
      ∃ nextNoise : graph.PlayerObservation focal → PMF (BindingTraffic timeouts leaks),
        (prior.bind fun start => (phase start).map fun final =>
          (final.application.config, traffic final)) =
        prior.bind fun start =>
          if ready : (config start).cut.Ready event then
            (eventStep reference (config start) event ready).bind fun primary =>
              (nextNoise (observe primary)).map fun extra => (State.drainConfig primary, extra)
          else PMF.pure (config start, traffic start) := by
  classical
  intro traffic observe players stop phase noise factor ready native boundary bounded accepted
  have follows : players owner = turnPolicy timeouts leaks bound turns firstTurnTiming reference
      owner := Function.update_of_ne foreign _ _
  let fixed := fun action => Function.update (turnPolicy timeouts leaks bound turns firstTurnTiming
    (fixAction reference event action)) focal deviation
  have fixes (action : graph.Action event) : Function.update players owner
      (turnPolicy timeouts leaks bound turns firstTurnTiming (fixAction reference event action)
        owner) = fixed action :=
    update_turnPolicy_fixAction bound turns reference action owned foreign deviation
  have activeConfig (start : (app).Execution) (member : start ∈ prior.support)
      (active : owner ∉ (config start).defaulted) : start.application.config = config start := by
    rw [native start member]
    apply State.drainConfig_of_quiescent (State.ofConfig (config start))
    intro other eligible
    obtain rfl := solitary _ eligible.1 (ready start member)
    have inactive := eligible.2
    rw [owned] at inactive
    exact active inactive
  have stopped (start : (app).Execution) (member : start ∈ prior.support)
      (inactive : owner ∈ (config start).defaulted) : phase start = PMF.pure start := by
    have eligible : (State.ofConfig (config start)).AutomaticReady event := by
      refine ⟨ready start member, ?_⟩
      rw [owned]
      exact inactive
    exact (automatic_checkpoint_native_stutter timeouts leaks scheduler players horizon start
      (config start) (native start member) event eligible
      (fun _ other => solitary _ other (ready start member))).1
  have history (start : (app).Execution) (member : start ∈ prior.support)
      (active : owner ∉ (config start).defaulted) :
      HonestHistory inputs horizon scheduler focal start :=
    .of_roundsFrom serial (fun _ other => Function.update_of_ne other _ _)
      (boundary start member active).supported (bounded start member)
  let choice := fun before => actionDistribution reference before event
  let advance := fun (before : graph.Config) (action : graph.Action event) =>
    if available : before.cut.Ready event then
      (before.step_eq_pure_of_actor event available action owner owned).choose
    else before
  have stepLaw (before : graph.Config) (available : before.cut.Ready event)
      (action : graph.Action event) :
      before.step event available action = PMF.pure (advance before action) := by
    simp only [advance, dite_eq_left available]
    exact (before.step_eq_pure_of_actor event available action owner owned).choose_spec
  have taken (start : (app).Execution) (support : start ∈ prior.support)
      (action : graph.Action event) : advance (config start) action ∈
        ((config start).step event (ready start support) action).support := by
    rw [stepLaw, PMF.mem_support_pure_iff]
  let branch := fun start action =>
    if owner ∈ (config start).defaulted then PMF.pure start
    else (app).runUntilHorizon scheduler (fixed action) stop horizon start
  have mixed (start : (app).Execution) (member : start ∈ prior.support) :
      phase start = (choice (config start)).bind (branch start) := by
    by_cases inactive : owner ∈ (config start).defaulted
    · simp only [stopped start member inactive, branch, ite_eq_left inactive, PMF.bind_const]
    · have atStart := boundary start member inactive
      have drawn := firstTurn_mixture (horizon := horizon) scheduler bound reference owner event
        players follows start (fun _ other => solitary _ other (by
          rw [activeConfig start member inactive]
          exact ready start member)) atStart.supported (atStart.untouched event le_rfl owner)
        (bounded start member)
      simp only [fixes, activeConfig start member inactive] at drawn
      simpa only [branch, ite_eq_right inactive] using drawn
  have aligned (start : (app).Execution) (member : start ∈ prior.support)
      (action : graph.Action event) (selected : action ∈ (choice (config start)).support) :
      ∀ final ∈ (branch start action).support,
        final.application.config = State.drainConfig (advance (config start) action) := by
    intro final reached
    by_cases inactive : owner ∈ (config start).defaulted
    · simp only [branch, ite_eq_left inactive, PMF.mem_support_pure_iff] at reached
      subst final
      have drained := State.step_drainConfig_of_defaulted (config start) event (ready start member)
        (fun _ other => solitary _ other (ready start member)) owner owned inactive action
      rw [stepLaw, PMF.pure_map] at drained
      have equal : State.drainConfig (advance (config start) action) =
          State.drainConfig (config start) := by
        apply (PMF.mem_support_pure_iff _ _).mp
        rw [← drained, PMF.mem_support_pure_iff]
      exact (native start member).trans equal.symm
    · simp only [branch, ite_eq_right inactive] at reached
      have same := activeConfig start member inactive
      have available : start.application.config.cut.Ready event := same.symm ▸ ready start member
      have atStart := boundary start member inactive
      have law := firstTurn_fixedAction_continuation scheduler delay bound reference
        (fun current => PMF.pure (State.drainConfig current))
        (fun state => congrArg PMF.pure (State.drainConfig_drain_eq state)) contract timely owner
        event owned solitary players follows action start available atStart.supported
        (atStart.untouched event le_rfl) (bounded start member) (by
          rw [same]
          exact (accepted start member inactive action selected).effective)
      have stepEq : start.application.config.step event available action =
          (config start).step event (ready start member) action := by
        congr 1
      rw [fixes, stepEq, stepLaw, PMF.pure_bind] at law
      have drained : State.drainConfig final.application.config =
          State.drainConfig (advance (config start) action) := by
        apply (PMF.mem_support_pure_iff _ _).mp
        rw [← law]
        exact (PMF.mem_support_bind_iff _ _ _).mpr
          ⟨final, reached, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
      obtain ⟨used, within, rounds, _⟩ := (app).runUntil_runRounds scheduler (fixed action) stop
        (horizon - start.environmentRecall.length) start final reached
      obtain ⟨startTrace⟩ := (history start member inactive).trace
      obtain ⟨endTrace⟩ := (app).raw_trace_runRounds (inputs.map State.initial) horizon scheduler
        (fixed action) (horizon - start.environmentRecall.length - used) used start final
        (by simpa only [Nat.sub_add_cancel within] using startTrace) rounds
      exact (State.drainConfig_of_quiescent final.application
        (legalFacts timeouts leaks inputs horizon scheduler _ endTrace).quiescent).symm.trans
          drained
  have rollback (start : (app).Execution) (member : start ∈ prior.support)
      (action : graph.Action event) :
      beforeCompletion event (observe (advance (config start) action)) = observe (config start) :=
    beforeCompletion_playerObserve_of_step focal (config start) event (ready start member) action _
      (taken start member action)
  obtain ⟨nextNoise, joint⟩ := exists_updated_observation_kernel_of_readout prior config traffic
    observe noise factor choice advance observe (fun start action => (branch start action).map
      traffic)
    (fun left leftSupport leftAction _ right rightSupport rightAction _ same => by
      obtain ⟨leftStart, leftMember, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp leftSupport
      obtain ⟨rightStart, rightMember, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rightSupport
      exact (rollback leftStart leftMember leftAction).symm.trans
        ((congrArg (beforeCompletion event) same).trans
          (rollback rightStart rightMember rightAction)))
    (fun left leftMember leftAction leftChosen right rightMember rightAction rightChosen same
        observed => by
      have old := (rollback left leftMember leftAction).symm.trans
        ((congrArg (beforeCompletion event) same).trans (rollback right rightMember rightAction))
      have status : (config left).defaulted = (config right).defaulted :=
        congrArg EventPlayerObservation.defaulted old
      by_cases inactive : owner ∈ (config left).defaulted
      · simp only [branch, ite_eq_left inactive, ite_eq_left (status ▸ inactive), PMF.pure_map,
          observed]
      · have rightActive : owner ∉ (config right).defaulted := status ▸ inactive
        simp only [branch, ite_eq_right inactive, ite_eq_right rightActive]
        have leftConfig := activeConfig left leftMember inactive
        have rightConfig := activeConfig right rightMember rightActive
        refine event_traffic_congr serial scheduler bound turns _ _ focal deviation event solitary
          (history left leftMember inactive) (history right rightMember rightActive)
          (fun _ => by rw [leftConfig]; exact ready left leftMember) ?_ observed
        intro actor acting _
        obtain rfl := Option.some.inj (owned.symm.trans acting)
        refine ⟨(history left leftMember inactive).eventRecorded_eq_false foreign
          ((boundary left leftMember inactive).untouched event le_rfl owner), leftAction,
          rightAction, ?_, ?_, ?_⟩
        · exact actionDistribution_fixAction reference leftAction _ owned (leftConfig ▸ inactive)
        · exact actionDistribution_fixAction reference rightAction _ owned
            (rightConfig ▸ rightActive)
        · rw [leftConfig, rightConfig]
          exact shownAction_eq_of_step_observation_eq foreign owned (ready left leftMember)
            (ready right rightMember) inactive rightActive
            (accepted left leftMember inactive leftAction leftChosen)
            (accepted right rightMember rightActive rightAction rightChosen)
            (taken left leftMember leftAction) (taken right rightMember rightAction) same)
  refine ⟨nextNoise, ?_⟩
  calc
    _ = (prior.bind fun start => (choice (config start)).bind fun action =>
          ((branch start action).map traffic).map fun extra =>
            (advance (config start) action, extra)).map
          (fun pair => (State.drainConfig pair.1, pair.2)) := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      apply bind_congr_on_support _
      intro start supported
      rw [mixed start supported, PMF.map_bind]
      apply bind_congr_on_support _
      intro action selected
      apply map_congr_on_support _
      intro final reached
      rw [aligned start supported action selected final reached]
    _ = _ := by
      rw [joint]
      simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def]
      apply bind_congr_on_support _
      intro start supported
      simp only [dite_eq_left (ready start supported), eventStep, choice, PMF.bind_bind]
      apply bind_congr_on_support _
      intro action _
      rw [stepLaw, PMF.pure_bind]

end Checkpoint

variable {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph.sequentialize}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize)}

local notation "G" => graph.sequentialize
local notation "app" => reactiveApplication timeouts leaks

/-- At an event of another player, the deviating player may keep its policy: the profile takes the
same step in the program. -/
theorem physicalPrefix_foreign_policyStep {horizon turns : Nat} (scheduler : (app).Scheduler)
    (delay bound : (G).EventId → Nat) (inputs : PMF (G).Inputs)
    (reference : (G).BehavioralProfile)
    (contract : AsyncContract timeouts leaks (inputs.map State.initial) horizon scheduler
      delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (focal owner : Player) (deviation : (app).Policy) (foreign : owner ≠ focal)
    (event : (G).EventId) (owned : (G).actor? event = some owner)
    (accepted : ∀ initial ∈ inputs.support, ∀ config : (G).Config, config.Reachable initial →
      config.cut.Ready event → owner ∉ config.defaulted →
      ∀ action ∈ (actionDistribution reference config event).support,
        AcceptedAction config event action) :
    PhysicalPrefixPolicyStep scheduler
      (Function.update (turnPolicy timeouts leaks bound turns firstTurnTiming reference) focal
        deviation) inputs horizon reference focal event := by
  intro noise factor
  let players := Function.update (turnPolicy timeouts leaks bound turns firstTurnTiming reference)
    focal deviation
  let prior := physicalPrefix timeouts leaks scheduler players inputs horizon event.val
  let config := fun execution : (app).Execution =>
    Config.rankPrefix event.val execution.application.config
  have solitary := graph.sequentialize_solitary event
  have facts (execution : (app).Execution) (member : execution ∈ prior.support) :=
    physicalPrefix_supported timeouts leaks scheduler players inputs horizon contract.completes
      event.val event.isLt.le execution member
  have ordered (execution : (app).Execution) (member : execution ∈ prior.support) :
      (config execution).cut.IsPrefix event.val := by
    obtain ⟨_, _, _, _, ordered, _⟩ := facts execution member
    exact ordered
  have aligned (execution : (app).Execution) (member : execution ∈ prior.support) :
      execution.application.config = State.drainConfig (config execution) := by
    obtain ⟨_, _, _, _, _, aligned⟩ := facts execution member
    exact aligned
  have bounded (execution : (app).Execution) (member : execution ∈ prior.support) :
      execution.environmentRecall.length ≤ horizon := by
    obtain ⟨_, _, _, bounded, _, _⟩ := facts execution member
    exact bounded
  have exactConfig (execution : (app).Execution) (member : execution ∈ prior.support)
      (active : owner ∉ (config execution).defaulted) :
      execution.application.config = config execution := by
    refine (aligned execution member).trans
      (State.drainConfig_of_quiescent (State.ofConfig (config execution)) fun other automatic => ?_)
    obtain rfl := solitary _ automatic.1 ((ordered execution member).ready event.isLt)
    have inactive := automatic.2
    rw [owned] at inactive
    exact active inactive
  have boundary (execution : (app).Execution) (member : execution ∈ prior.support)
      (active : owner ∉ (config execution).defaulted) :
      PrefixBoundary (inputs.map State.initial) scheduler players event.val execution := by
    obtain ⟨actualRank, _, boundary, _, primary, _⟩ := facts execution member
    have atRank : actualRank = event.val :=
      boundary.ordered.unique ((exactConfig execution member active).symm ▸ primary)
    exact atRank ▸ boundary
  have serial : (G).ActorSerial := fun next => (graph.sequentialize_solitary next).ownerSolitary
  obtain ⟨nextNoise, joint⟩ := foreign_checkpoint_traffic_factor (graph := G)
    (timeouts := timeouts) (leaks := leaks) (inputs := inputs) serial scheduler delay bound
    reference contract timely focal owner deviation foreign event owned solitary
    prior config noise factor
    (fun execution member => (ordered execution member).ready event.isLt) aligned boundary bounded
    (by
      intro execution member active action chosen
      obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon scheduler
        players execution.environmentRecall.length (bounded execution member) execution
        (boundary execution member active).supported
      obtain ⟨initial, present, invariant⟩ :=
        reactive_history_invariant timeouts leaks inputs horizon scheduler trace
      exact accepted initial present (config execution)
        (exactConfig execution member active ▸ invariant.reachable)
        ((ordered execution member).ready event.isLt) active action chosen)
  refine ⟨reference focal, nextNoise, ?_⟩
  simp only [Function.update_eq_self]
  rw [physicalPrefix_succ]
  have lifted := congrArg
    (PMF.map fun pair => (Config.rankPrefix (event.val + 1) pair.1, pair.2)) joint
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at lifted
  rw [PMF.map_bind, PMF.bind_map, PMF.bind_bind]
  refine lifted.trans (bind_congr_on_support _ fun execution member => ?_)
  have atPrefix := ordered execution member
  have ready := atPrefix.ready event.isLt
  simp only [dite_eq_left ready, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [show (G).runPlan ((G).policyPlan reference (G).canonicalScheduler) 1
      (Config.rankPrefix event.val execution.application.config) =
      eventStep reference (config execution) event ready from
    runPlan_one_at_prefix reference (config execution) event atPrefix]
  apply bind_congr_on_support _
  intro primary moved
  obtain ⟨action, _, stepped⟩ := (PMF.mem_support_bind_iff _ _ _).mp moved
  have atRank : primary.cut.IsPrefix (event.val + 1) := by
    rw [(config execution).step_cut event ready action primary stepped]
    exact atPrefix.complete_at event ready rfl
  have restored : Config.rankPrefix (event.val + 1) (State.drainConfig primary) = primary :=
    Config.rankPrefix_of_path atRank (State.ofConfig primary).drain_graph_steps
  simp only [restored]

end Vegas
