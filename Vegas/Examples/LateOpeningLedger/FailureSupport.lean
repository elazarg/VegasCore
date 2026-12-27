module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Receipt
public import Vegas.Examples.LateOpeningLedger.Paths
public import Vegas.Ledger.Execution.GraphSteps
public import Vegas.EventGraph.PrefixRestriction
public import Interaction.ReactiveRoundTrace
public import Vegas.Examples.LateOpeningLedger.SafeEquilibrium
public import Vegas.Compile.EventGraphParameterReadout

@[expose] public section

/-! # Missing the protected publication leaves a failure in the support of every continuation -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

private theorem pending_history_empty (config : nativeGraph.Config)
    (pending : aliceEvent ∉ config.cut.completed) : config.history = [] := by
  have empty : ∀ event, event ∉ config.cut.completed := by
    intro event done
    change Fin 3 at event
    fin_cases event
    · exact pending done
    · exact pending (config.cut.predecessor_closed done (by decide : aliceEvent ∈
        nativeGraph.order.predecessors bobBindEvent))
    · exact pending (config.cut.predecessor_closed done (by decide : aliceEvent ∈
        nativeGraph.order.predecessors bobRevealEvent))
  cases h : config.history with
  | nil => rfl
  | cons record tail =>
    apply False.elim (empty record.event _)
    apply (config.history_exact _).mp
    rw [h]
    exact List.mem_cons_self

/-- A raw player has no move in the three commands that omit, tick and expire. -/
theorem failure_after_wait (q : Chance) (players : Player → app.Policy)
    (execution : app.Execution) (position : execution.environmentRecall.length = 8)
    (clock : execution.application.clock = 2)
    (ready : execution.application.config.cut.Ready aliceEvent)
    (entered : execution.application.activatedAt aliceEvent = some 0) :
    ∃ expired, app.runRounds (scheduler q) players 2
          (recorded execution .wait execution.application) = PMF.pure expired ∧
      expired.application.config.store (.inr aliceEvent) = some .failure := by
  let waited := recorded execution .wait execution.application
  let ticked := recorded waited (.application .advanceClock)
    { execution.application with clock := execution.application.clock + 1 }
  let physical := ticked.application.complete aliceEvent ready false .failure
  let expired := recorded ticked (.application (.expire aliceEvent)) physical.drain
  have clear : execution.application.config.disqualified = ∅ := by
    unfold EventGraph.Config.disqualified EventGraph.Config.disqualifications
    rw [pending_history_empty _ ready.1]
    rfl
  have s9 : app.round (scheduler q) players waited = PMF.pure ticked := by
    have cursor : waited.environmentRecall.length = 9 := by
      change (execution.environmentRecall ++ [_]).length = 9
      rw [List.length_append, position]
      rfl
    rw [fixed_round q players waited ticked 9 (.application .advanceClock) cursor rfl
      (recorded_clock waited clear)]
    rfl
  have physicalStep : app.environment ticked.application (.expire aliceEvent) =
      PMF.pure physical.drain := by
    change (environmentStep deadlines ticked.application (.expire aliceEvent)).map State.drain = _
    rw [environmentStep_expire_resolve_eq deadlines ticked.application aliceEvent ready 0 entered
      (by change 3 ≤ execution.application.clock + 1 - 0; omega) alice .bool aliceBinding []
      rfl rfl (nodeView_eq_resolve rfl rfl), PMF.pure_map]
    rfl
  have s10 : app.round (scheduler q) players ticked = PMF.pure expired := by
    have cursor : ticked.environmentRecall.length = 10 := by
      change ((execution.environmentRecall ++ [_]) ++ [_]).length = 10
      rw [List.length_append, List.length_append, position]
      rfl
    rw [fixed_round q players ticked expired 10 (.application (.expire aliceEvent)) cursor rfl (by
      simp only [ReactiveApplication.Execution.environmentStep, physicalStep, PMF.pure_map]
      rfl)]
    rfl
  refine ⟨expired, ?_, ?_⟩
  · change app.runRounds _ _ 2 waited = _
    rw [ReactiveApplication.runRounds, s9, PMF.pure_bind, ReactiveApplication.runRounds, s10,
      PMF.pure_bind, ReactiveApplication.runRounds]
  · apply EventGraph.Config.Step.path_store_of_some physical.drain_graph_steps
    exact ticked.application.config.complete_output_same aliceEvent ready false .failure

/-- At every pending lottery state the wait component has mass `1 - q` and settles
Alice's publication as a failure under every subsequent policy. -/
theorem pending_lottery_decomposition (q : Chance) (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control))
    (position : control.execution.environmentRecall.length = 8)
    (pending : aliceEvent ∉ control.execution.application.config.cut.completed)
    (players : Player → app.Policy) :
    ∃ offered omitted : PMF app.Execution,
      app.runRounds (scheduler q) players control.remaining control.execution =
        mix q.1 q.2.1 q.2.2 offered omitted ∧
      ∀ final ∈ omitted.support, final.application.config.store (.inr aliceEvent) =
        some .failure := by
  let e := control.execution
  have cursor : e.environmentRecall.length = 8 := position
  have count : control.remaining = 18 := by
    have budget := command_budget q control trace
    change control.remaining + control.execution.environmentRecall.length = 26 at budget
    omega
  have ready : e.application.config.cut.Ready aliceEvent :=
    ⟨pending, Finset.empty_subset _⟩
  have phase := completion_phase_history q control trace
  obtain ⟨_, invariant⟩ := phase.invariant
  obtain ⟨stamp, occurred⟩ := invariant.activatedAt_eq_some_of_ready_actor aliceEvent ready rfl
  have entered : e.application.activatedAt aliceEvent = some 0 :=
    (phase.aliceTimer stamp occurred) ▸ occurred
  have clk : e.application.clock = 2 := by
    rw [show e.application.clock = _ from clock_history q control trace, cursor]
    decide
  obtain ⟨expired, steps, stored⟩ := failure_after_wait q players e cursor clk ready entered
  let view := e.observeEnvironment app
  let offered := (app.dispatch players (app.includeLatest alice view) e).bind
    (app.runRounds (scheduler q) players 17)
  refine ⟨offered, app.runRounds (scheduler q) players 15 expired, ?_, ?_⟩
  · rw [count, ReactiveApplication.runRounds, ReactiveApplication.round]
    change (((command q e.environmentRecall.length view).bind _).bind _) = _
    rw [cursor]
    change (((mix q.1 q.2.1 q.2.2 (PMF.pure (app.includeLatest alice view)) (PMF.pure .wait)).bind
      _).bind _) = _
    rw [mix_bind, PMF.pure_bind, PMF.pure_bind, mix_bind]
    apply congrArg (mix q.1 q.2.1 q.2.2 offered)
    change ((e.environmentStep app .wait).bind _).bind _ = _
    rw [recorded_wait, PMF.pure_bind]
    change (PMF.pure _).bind _ = _
    rw [PMF.pure_bind, show 17 = 2 + 15 from rfl, ReactiveApplication.runRounds_add, steps,
      PMF.pure_bind]
  · intro final reached
    exact EventGraph.Config.Step.path_store_of_some
      (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players 15 expired final
        reached) _ _ stored

/-- At the lottery, every reachable raw state with Alice's event still pending admits
a terminal failure under every continuation policy, including policies with additional packets. -/
theorem pending_lottery_forces_failure_support (q : Chance) (canDrop : q.1 < 1)
    (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control))
    (position : control.execution.environmentRecall.length = 8)
    (pending : aliceEvent ∉ control.execution.application.config.cut.completed)
    (players : Player → app.Policy) :
    ∃ final ∈ (app.runRounds (scheduler q) players control.remaining control.execution).support,
      final.application.config.store (.inr aliceEvent) = some .failure := by
  obtain ⟨offered, omitted, law, fail⟩ :=
    pending_lottery_decomposition q control trace position pending players
  obtain ⟨final, supported⟩ := omitted.support_nonempty
  rw [law]
  exact ⟨final, mem_support_mix_right _ _ _ canDrop supported, fail final supported⟩

/-- Necessary for any intended-law implementation, even before imposing rationality.
If terminal failure has zero probability, every supported prefix already completed Alice's
publication when the discretionary inclusion lottery starts. -/
theorem success_forces_completion_before_lottery (q : Chance) (canDrop : q.1 < 1)
    (players : Player → app.Policy) (allowed : ∀ who, menu.Admissible initial horizon
      (scheduler q) who (players who))
    (noFailure : ∀ final ∈ (app.roundsFrom initial (scheduler q) players horizon).support,
      final.application.config.store (.inr aliceEvent) ≠ some .failure)
    (execution : app.Execution)
    (reached : execution ∈ (app.roundsFrom initial (scheduler q) players 8).support) :
    aliceEvent ∈ execution.application.config.cut.completed := by
  by_contra pending
  obtain ⟨trace⟩ := menu.trace_roundsFrom_of_admissible initial horizon (scheduler q) players
    allowed 8 (by decide) execution reached
  obtain ⟨seed, initialSupport, prefixSupport⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  have cursor : execution.environmentRecall.length = 8 :=
    app.runRounds_environmentRecall_length (scheduler q) players 8 _ execution prefixSupport
  obtain ⟨final, continued, failure⟩ := pending_lottery_forces_failure_support q canDrop _
    (menu.toRawTrace _ _ _ trace) cursor pending players
  apply noFailure final _ failure
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨seed, initialSupport, ?_⟩
  change final ∈ (app.runRounds (scheduler q) players (8 + 18)
    (ReactiveApplication.Execution.initial app seed)).support
  rw [ReactiveApplication.runRounds_add]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨execution, prefixSupport, continued⟩

private theorem bob_handler_rejects (state : app.State) (packet : Message Player app.Payload)
    (sender : packet.sender = bob) (pending : aliceEvent ∉ state.config.cut.completed) :
    app.handle state packet = none := by
  cases result : app.handle state packet with
  | none => rfl
  | some next =>
    obtain ⟨_, native, accepted, _⟩ := reactiveApplication_handle_eq_some deadlines leaks
      state next packet result
    obtain ⟨event, named, ready, _, _⟩ := handle_config_mem_step deadlines _ _ _ accepted
    have owned := handle_sender_actor deadlines _ native _ accepted event named
    change nativeGraph.actor? event = some packet.sender at owned
    rw [sender] at owned
    change Fin 3 at event
    fin_cases event
    · exact (show (some alice : Option Player) ≠ some bob by decide) owned |>.elim
    · exact (pending (ready.2 (by decide : aliceEvent ∈
        nativeGraph.order.predecessors bobBindEvent))).elim
    · exact (pending (ready.2 (by decide : aliceEvent ∈
        nativeGraph.order.predecessors bobRevealEvent))).elim

private theorem interim_round_config (q : Chance) (players : Player → app.Policy)
    (before after : app.Execution) (start : 2 ≤ before.environmentRecall.length)
    (stop : before.environmentRecall.length < 8)
    (pending : aliceEvent ∉ before.application.config.cut.completed)
    (run : after ∈ (app.round (scheduler q) players before).support) :
    after.application.config = before.application.config := by
  obtain ⟨cmd, chosen, dispatched⟩ := (PMF.mem_support_bind_iff _ _ _).mp run
  obtain ⟨mid, moved, resumed⟩ := (PMF.mem_support_bind_iff _ _ _).mp dispatched
  have keep : after.application.config = mid.application.config := by
    cases a : cmd.actor? app with
    | none =>
      rw [a] at resumed
      cases (PMF.mem_support_pure_iff _ _).mp resumed
      rfl
    | some who =>
      rw [a] at resumed
      obtain ⟨action, _, rfl⟩ := PMF.support_map .. ▸ resumed
      exact (reactive_respond_application deadlines leaks mid who action).1
  apply keep.trans
  have casesCmd : cmd = .application .advanceClock ∨ (∃ who, cmd = .activate who) ∨
      cmd = app.includeLatest bob (before.observeEnvironment app) := by
    change cmd ∈ (LateOpeningLedger.command q before.environmentRecall.length _).support at chosen
    generalize before.environmentRecall.length = position at start stop chosen
    interval_cases position <;> obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inr rfl) |
      exact Or.inr (Or.inl ⟨_, rfl⟩)
  rcases casesCmd with rfl | ⟨who, rfl⟩ | rfl
  · have clear : before.application.config.disqualified = ∅ := by
      unfold EventGraph.Config.disqualified EventGraph.Config.disqualifications
      rw [pending_history_empty _ pending]
      rfl
    rw [recorded_clock before clear] at moved
    cases (PMF.mem_support_pure_iff _ _).mp moved
    rfl
  · rw [ReactiveApplication.Execution.activation_samples, PMF.support_map] at moved
    obtain ⟨_, _, rfl⟩ := moved
    rfl
  · unfold ReactiveApplication.includeLatest at moved
    split at moved
    · rw [recorded_wait] at moved
      cases (PMF.mem_support_pure_iff _ _).mp moved
      rfl
    · rename_i chosenMessage found
      have sender : chosenMessage.sender = bob := by simpa using List.find?_some found
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at moved
      cases (PMF.mem_support_pure_iff _ _).mp moved
      change (before.includePending app chosenMessage.id).application.config = _
      unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
      cases located : before.network.lookup chosenMessage.id with
      | none => rfl
      | some original =>
        have equal : original.id = chosenMessage.id := by simpa using List.find?_some located
        have author : original.sender = bob := (congrArg Prod.fst equal).trans sender
        change ((app.handle before.application original).getD before.application).config = _
        rw [bob_handler_rejects _ _ author pending]
        rfl

theorem interim_pending (q : Chance) (players : Player → app.Policy) (count : Nat)
    (before after : app.Execution) (start : 2 ≤ before.environmentRecall.length)
    (stop : before.environmentRecall.length + count ≤ 8)
    (pending : aliceEvent ∉ before.application.config.cut.completed)
    (run : after ∈ (app.runRounds (scheduler q) players count before).support) :
    aliceEvent ∉ after.application.config.cut.completed := by
  induction count generalizing before with
  | zero => cases (PMF.mem_support_pure_iff _ _).mp run; exact pending
  | succ count ih =>
    obtain ⟨mid, step, rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp run
    have cursor := app.round_environmentRecall_length (scheduler q) players before mid step
    have config := interim_round_config q players before mid start (by omega) pending step
    exact ih mid (by omega) (by omega) (config.symm ▸ pending) rest

/-- Any raw profile with the intended sure publication must obtain that publication
in the protected service, before the first late callback, on every supported path. -/
theorem success_requires_protected_service (q : Chance) (canDrop : q.1 < 1)
    (players : Player → app.Policy) (allowed : ∀ who, menu.Admissible initial horizon
      (scheduler q) who (players who))
    (noFailure : ∀ final ∈ (app.roundsFrom initial (scheduler q) players horizon).support,
      final.application.config.store (.inr aliceEvent) ≠ some .failure)
    (early : app.Execution)
    (reached : early ∈ (app.roundsFrom initial (scheduler q) players 2).support) :
    aliceEvent ∈ early.application.config.cut.completed := by
  by_contra pending
  obtain ⟨seed, source, prefixRun⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  have cursor : early.environmentRecall.length = 2 :=
    app.runRounds_environmentRecall_length (scheduler q) players 2 _ early prefixRun
  obtain ⟨later, continuation⟩ := (app.runRounds (scheduler q) players 6 early).support_nonempty
  apply interim_pending q players 6 early later (by omega) (by omega) pending continuation
  apply success_forces_completion_before_lottery q canDrop players allowed noFailure later
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨seed, source, ?_⟩
  change later ∈ (app.runRounds (scheduler q) players (2 + 6)
    (ReactiveApplication.Execution.initial app seed)).support
  rw [ReactiveApplication.runRounds_add]
  exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨early, prefixRun, continuation⟩

private theorem safe_readout_publishes (final : app.Execution) (bit : Bool) (label : Fin 3)
    (read : sourceReadout setup deadlines leaks (app.finished final) =
      some (finalConfig bit label true safe true)) :
    final.application.config.store (.inr aliceEvent) = some (.success bit) := by
  change serviceSourceReadout _ _ _ _ (some _) = _ at read
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at read
  obtain ⟨cells, decoded, config⟩ := Option.map_eq_some_iff.mp read
  have same := congrArg SourceProgram.Config.state config
  change cells = (finalConfig bit label true safe true).state at same
  subst cells
  exact decodeState?_agrees (terminalRefs program) final.application.config.store _ decoded
    alicePublication

/-- This necessary condition applies to every intended SE and every admissible raw profile
that reproduces its typed terminal law. -/
theorem intended_law_requires_protected_service (q : Chance) (canDrop : q.1 < 1)
    (reward : ℝ) (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter (grossUtility reward) intended)
    (players : Player → app.Policy) (allowed : ∀ who, menu.Admissible initial horizon
      (scheduler q) who (players who))
    (matchesSource : (app.roundsFrom initial (scheduler q) players horizon).map
        (fun final => sourceReadout setup deadlines leaks (app.finished final)) =
      (setup.intendedModel.runBehavioralTerminalFrom setup.intended_bounded.wellFoundedHistories
        intended.strategy setup.intendedProtocol.initHistory).map
        (fun h => setup.protocolReadout h.state))
    (early : app.Execution)
    (reached : early ∈ (app.roundsFrom initial (scheduler q) players 2).support) :
    aliceEvent ∈ early.application.config.cut.completed := by
  apply success_requires_protected_service q canDrop players allowed _ early reached
  intro final supported
  have read : sourceReadout setup deadlines leaks (app.finished final) ∈
      ((app.roundsFrom initial (scheduler q) players horizon).map
        (fun e => sourceReadout setup deadlines leaks (app.finished e))).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  rw [matchesSource, intended_safe_readout reward intended equilibrium, PMF.support_map] at read
  obtain ⟨draw, _, source⟩ := read
  rw [safe_readout_publishes final draw.1 draw.2 source.symm]
  simp

end Vegas.Examples.LateOpeningLedger
