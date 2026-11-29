module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerClientStep
public import VegasExperiments.TickLedgerHonestRequest
public import VegasExperiments.TickLedgerOwnedContinuation
public import VegasExperiments.TickLedgerIntendedReadout
public import GameTheoryExtensions.Analysis.Protocol.StoppedHistoryInvariant

@[expose] public section

/-! # The canonical readout after a compiled behavioral tick -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

private theorem independentProduct_of_waiting_others {Player Move : Type}
    [DecidableEq Player] [Fintype Player]
    (laws : Player → PMF Move) (who : Player) (wait : Move)
    (idle : ∀ other, other ≠ who → laws other = PMF.pure wait) :
    independentProduct laws = (laws who).map (Function.update (fun _ => wait) who) := by
  let product := independentProduct laws
  calc
    _ = product.map id := (PMF.map_id _).symm
    _ = product.map (fun draw => Function.update (fun _ => wait) who (draw who)) := by
      apply map_congr_on_support _
      intro draw chosen
      funext other
      by_cases same : other = who
      · subst other
        simp only [id_eq, Function.update_self]
      · have drawn : draw other ∈ (laws other).support := by
          rw [← independentProduct_map_eval laws other]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨draw, chosen, rfl⟩
        rw [idle other same, PMF.mem_support_pure_iff] at drawn
        simpa only [id_eq, Function.update_of_ne same] using drawn
    _ = _ := by
      change (independentProduct laws).map
        (Function.update (fun _ => wait) who ∘ fun draw => draw who) = _
      rw [← PMF.map_comp, independentProduct_map_eval]

variable {Player Watcher : Type} [DecidableEq Player] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)

local notation "Graph" => setup.informationGraph
local notation "App" => EventGraphRuntime.State Graph
local notation "World" => TickLedger.State Player Unit Watcher (WireBody Graph) App
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission Graph)
local notation "compiled" => compiledContract (Watcher := Watcher) setup timeouts

private def RecalledTurnsCompleted
    (ledger : Ledger (Builder := Unit) (Watcher := Watcher) Graph)
    {state : Option World} (trace : (TickLedger.protocol ledger (compiled)).Trace state) : Prop :=
  ∀ who entry, entry ∈ ((game setup timeouts ledger).infoOf who trace).2 →
    ∀ view, entry.1 = some view → ∀ event,
      view.publicState.ownTurn? who = some event →
      ∃ world, state = some world ∧ event ∈ world.app.config.cut.completed

private theorem cutoff_compiled_tick
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (state : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    {inputs : (Graph).Inputs} (timers : ReadyInTime inputs state.app)
    (intended : Profile setup.intendedModel.behavioralSignature) (fee : Player → Nat)
    (clean : CleanContinuation (sourceClients setup intended) state.app.config)
    (recalled : RecalledTurnsCompleted setup timeouts
      (TickLedger.cutoffService close settle capacity release gossip watch) trace) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    let reference := sourceClients setup intended
    let law (who : Player) := request setup timeouts ledger reference fee who
      ((game setup timeouts ledger).infoOf who trace)
    let transition := (independentProduct law).bind (TickLedger.tick ledger (compiled) state)
    (transition.bind (fun world => canonicalContinuation reference world.app.config) =
      canonicalContinuation reference state.app.config) ∧
    ∀ next ∈ transition.support, ReadyInTime inputs next.app ∧
      ∀ who event, state.app.publicView.ownTurn? who = some event →
        event ∈ next.app.config.cut.completed := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let reference := sourceClients setup intended
  let model := game setup timeouts ledger
  let finish := canonicalContinuation reference
  let law (who : Player) := request setup timeouts ledger reference fee who (model.infoOf who trace)
  have idles (who : Player) (hasNoTurn : ∀ event, state.app.config.cut.Ready event →
      (Graph).actor? event ≠ some who) : law who = PMF.pure TickLedger.Request.wait := by
    apply compiled_request_wait setup timeouts ledger intended fee state trace who
    cases turn : state.app.publicView.ownTurn? who with
    | none => rfl
    | some event =>
        obtain ⟨ready, owned⟩ := state.app.publicView.ownTurn?_spec who event turn
        exact (hasNoTurn event ((state.app.publicView_eventReady event).mp ready) owned).elim
  let draw := (independentProduct law).bind (TickLedger.tick ledger (compiled) state)
  change (draw.bind _ = _) ∧
    ∀ next ∈ draw.support, ReadyInTime inputs next.app ∧
      ∀ who event, state.app.publicView.ownTurn? who = some event →
        event ∈ next.app.config.cut.completed
  dsimp only [draw]
  by_cases hasOwner : ∃ event, state.app.config.cut.Ready event ∧
      ∃ who, (Graph).actor? event = some who
  · obtain ⟨event, ready, who, owner⟩ := hasOwner
    have active : who ∉ state.app.config.defaulted := by simp [clean.current]
    obtain ⟨entered, stamp⟩ := Option.isSome_iff_exists.mp
      ((timers.valid.activated_iff event).mpr ⟨ready, by simp [owner]⟩)
    have timely : state.app.WithinDeadline timeouts event := by
      have recent := timers.recent event entered stamp
      have duration := durations event who owner
      rw [State.WithinDeadline, stamp]
      omega
    have fresh : (model.infoOf who trace).2.findSome?
        (retrySubmission setup timeouts who event) = none := by
      rw [List.findSome?_eq_none_iff]
      rintro ⟨prior, move⟩ member
      cases prior with
      | none => rfl
      | some visible =>
          have noTurn : visible.publicState.ownTurn? who ≠ some event := by
            intro turn
            obtain ⟨prior, previous, completed⟩ :=
              recalled who (some visible, move) member visible rfl event turn
            cases previous
            exact ready.1 completed
          cases move with
          | none => rfl
          | some request => cases request <;> simp [retrySubmission, noTurn]
    have rests (other : Player) (different : other ≠ who) :
        law other = PMF.pure TickLedger.Request.wait := by
      apply idles
      intro another otherReady otherOwner
      have same := (Graph).sequentialize_ready_unique state.app.config.cut otherReady ready
      subst another
      exact different (Option.some.inj (otherOwner.symm.trans owner))
    have visible := TickLedger.current_view ledger (compiled) State.publicView
      State.playerView who trace
    have requesting := request_of_no_recorded_submission setup timeouts ledger reference fee
      who state
      event owner (ownTurn?_of_ready setup state.app ready owner) active _ visible fresh
    rw [independentProduct_of_waiting_others law who .wait rests, PMF.bind_map,
      show law who = _ from requesting, PMF.bind_map]
    have remaining := runPlan_remaining_canonical_step reference state.app.config event ready
      (fun _ otherReady =>
        ((Graph).sequentialize_ready_unique state.app.config.cut ready otherReady).le)
    have served (action : (Graph).Action event)
        (drawn : action ∈ (actionDistribution reference state.app.config event).support) :
        let choice := (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
          who event action (state.app.playerView who)).transmission
        let joint := Function.update (fun _ => TickLedger.Request.wait) who
          (choice.elim TickLedger.Request.wait fun material => .send (fee who) material)
        let next := TickLedger.tick ledger (compiled) state joint
        (next.bind (fun world => finish world.app.config) =
          (state.app.config.step event ready action).bind finish) ∧
        ∀ world ∈ next.support, ReadyInTime inputs world.app ∧
          event ∈ world.app.config.cut.completed := by
      obtain ⟨material, sends⟩ := Option.isSome_iff_exists.mp
        (sourceClients_transmit setup timeouts ledger intended state trace event ready who owner
          clean action drawn)
      simp only [sends, Option.elim_some]
      exact cutoff_tick_canonical setup timeouts close settle capacity release gossip watch
        enough durations state trace timers.valid reference who event ready owner active timely
        action material sends _ (fee who) (Function.update_self ..)
        (fun other different => Function.update_of_ne different _ _)
        (fun next reached =>
          (CleanContinuation.event setup clean ready
            ((PMF.mem_support_bind_iff _ _ _).mpr ⟨action, drawn, reached⟩)).current)
    refine ⟨?_, ?_⟩
    · change _ = canonicalContinuation reference state.app.config
      rw [show canonicalContinuation reference state.app.config =
        (eventStep reference state.app.config event ready).bind finish from remaining]
      unfold eventStep
      rw [PMF.bind_bind, PMF.bind_bind]
      exact bind_congr_on_support _ fun action drawn => (served action drawn).1
    · intro next reached
      obtain ⟨action, drawn, arrives⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      obtain ⟨recent, completes⟩ := (served action drawn).2 next arrives
      refine ⟨recent, ?_⟩
      intro other another turn
      have otherReady := (state.app.publicView_eventReady another).mp
        (state.app.publicView.ownTurn?_spec other another turn).1
      rwa [(Graph).sequentialize_ready_unique _ otherReady ready]
  · have noTurn (event : (Graph).EventId) (ready : state.app.config.cut.Ready event) :
        (Graph).actor? event = none := by
      cases owned : (Graph).actor? event with
      | none => rfl
      | some who => exact (hasOwner ⟨event, ready, who, owned⟩).elim
    have waits : law = fun _ => PMF.pure TickLedger.Request.wait := by
      funext who
      apply idles
      intro event ready
      rw [noTurn event ready]
      intro impossible
      cases impossible
    rw [waits, independentProduct_pure, PMF.pure_bind]
    obtain ⟨continues, recent⟩ := tick_canonical_without_ready_owner setup timeouts ledger
      durations state trace timers.valid reference clean.current noTurn (fun _ => .wait)
    refine ⟨continues, fun next reached => ⟨recent next reached, ?_⟩⟩
    intro who event turn
    obtain ⟨ready, owned⟩ := state.app.publicView.ownTurn?_spec who event turn
    rw [noTurn event ((state.app.publicView_eventReady event).mp ready)] at owned
    cases owned

private theorem recalledTurnsCompleted_extend
    (ledger : Ledger (Builder := Unit) (Watcher := Watcher) Graph)
    {before : Option World} {next : World}
    (prior : (TickLedger.protocol ledger (compiled)).Trace before)
    (joint : Player → Option Move)
    (legal : (TickLedger.protocol ledger (compiled)).Legal before joint)
    (realized : some next ∈ ((TickLedger.protocol ledger (compiled)).step before
      ⟨joint, legal⟩).support)
    (recalled : RecalledTurnsCompleted setup timeouts ledger prior)
    (keeps : ∀ world, before = some world →
      world.app.config.cut.completed ⊆ next.app.config.cut.completed)
    (completes : ∀ world, before = some world → ∀ who event,
      world.app.publicView.ownTurn? who = some event → event ∈ next.app.config.cut.completed) :
    RecalledTurnsCompleted setup timeouts ledger (.extend prior joint legal realized) := by
  let model := game setup timeouts ledger
  intro who entry member view seen event turn
  change entry ∈ ((TickLedger.signals ledger (compiled) State.publicView State.playerView).infoOf
    who (.extend prior joint legal realized)).2 at member
  rw [InfoSignals.infoOf_extend] at member
  change entry ∈ (model.infoOf who prior).2 ++ [((model.infoOf who prior).1, joint who)] at member
  refine ⟨next, rfl, ?_⟩
  rcases List.mem_append.mp member with past | latest
  · obtain ⟨world, previous, completed⟩ := recalled who entry past view seen event turn
    exact keeps world previous completed
  · obtain rfl := List.mem_singleton.mp latest
    change (model.infoOf who prior).1 = some view at seen
    have current : (model.infoOf who prior).1 =
        TickLedger.localView ledger (compiled) State.publicView State.playerView who before :=
      TickLedger.current_view ledger (compiled) State.publicView State.playerView who prior
    rw [current] at seen
    cases before with
    | none => cases seen
    | some world =>
        cases seen
        exact completes world rfl who event turn

/-- The initialized compiled clients realize the intended source readout
under the cutoff service. The service reserves one inclusion place per
participant and watcher, and the timer bound lets every newly ready owner
send in the following slot. -/
theorem cutoff_compile_readout_eq
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (deadline : (Graph).order.eventCount * deadlineSpan timeouts ≤ settle)
    (formed : setup.WellFormed) (intended : Profile setup.intendedModel.behavioralSignature)
    (fee : Player → Nat) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    (((game setup timeouts ledger).runBehavioral (compile setup timeouts ledger intended fee)
      (settle + 1)).map (readout setup timeouts ledger)) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun history => setup.protocolReadout history.state) := by
  classical
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let protocol := TickLedger.protocol ledger (compiled)
  let model := game setup timeouts ledger
  let profile := compile setup timeouts ledger intended fee
  let reference := sourceClients setup intended
  have source := sourceClients_canonical_spec setup formed intended
  let holds (history : History setup timeouts ledger) : Prop :=
    RecalledTurnsCompleted setup timeouts ledger history.trace ∧
      ∀ world : World, history.state = some world →
        CleanContinuation reference world.app.config ∧
        ∃ inputs, ReadyInTime inputs world.app
  have invariant : ∀ elapsed (history : History setup timeouts ledger),
      history ∈ (model.runBehavioral profile elapsed).support → holds history := by
    apply model.runBehavioralFrom_support_history_induction profile _ holds
    · constructor
      · intro who entry member
        cases member
      · intro _ impossible
        cases impossible
    · intro elapsed history _ prior running next advanced
      rcases history with ⟨before, trace⟩
      obtain ⟨recalled, cleanBefore⟩ := prior
      have extension := advanced
      rw [model.runBehavioralFrom_succ_of_not_terminal profile 0 running,
        PMF.mem_support_bind_iff] at extension
      obtain ⟨draw, _, stepped⟩ := extension
      rw [PMF.mem_support_bindOnSupport_iff] at stepped
      obtain ⟨target, realized, reached⟩ := stepped
      change next ∈ (PMF.pure _).support at reached
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      cases before with
      | none =>
          change target ∈ PMF.support
            ((compiled).initial.map (fun app => some (TickLedger.State.start app))) at realized
          obtain ⟨app, initial, identity⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
          subst target
          refine ⟨recalledTurnsCompleted_extend setup timeouts ledger _ _ _ _ recalled
            (by
              intro _ impossible
              cases impossible) (by
              intro _ impossible
              cases impossible),
            ?_⟩
          intro world same
          cases same
          refine ⟨source.2 app initial, ?_⟩
          obtain ⟨seed, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp initial
          have valid := State.initial_invariant (graph := (Graph)) (setup.eventInputs seed)
          exact ⟨_, valid, (source.2 _ initial).current, fun event entered stamp => by
            have atStart := valid.activated_le event entered stamp
            change 0 - entered ≤ 1
            omega⟩
      | some state =>
          change target ∈ ((TickLedger.tick ledger (compiled) state
            (fun who => (draw.1 who).getD .wait)).map some).support at realized
          obtain ⟨world, moved, identity⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
          subst target
          obtain ⟨clean, inputs, timers⟩ := cleanBefore state rfl
          have step := cutoff_compiled_tick setup timeouts close settle capacity release gossip
            watch enough durations state trace timers intended fee clean recalled
          have runningClock : state.clock < settle := Nat.lt_of_not_ge running
          have projected := compiled_step_bind setup timeouts ledger intended fee state trace
            runningClock PMF.pure
          have inDraw : some world ∈
              (((model).runBehavioralFrom profile 1 ⟨some state, trace⟩).bind
                (fun history => PMF.pure history.state)).support :=
            (PMF.mem_support_bind_iff _ _ _).mpr
              ⟨_, advanced, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
          rw [projected, ← PMF.bind_bind] at inDraw
          obtain ⟨arrived, member, same⟩ := (PMF.mem_support_bind_iff _ _ _).mp inDraw
          have identity := Option.some.inj ((PMF.mem_support_pure_iff _ _).mp same)
          subst arrived
          have aligned := typed_clock_eq setup timeouts ledger ⟨some state, trace⟩ state rfl
          have growth := tick_progress timeouts ledger (compiled).initial state world
            (fun who => (draw.1 who).getD .wait) inputs timers.valid aligned moved
          obtain ⟨recent, completes⟩ := step.2 world member
          refine ⟨recalledTurnsCompleted_extend setup timeouts ledger _ _ _ _ recalled
            (fun _ same => by cases same; exact growth.completed)
            (fun _ same => by cases same; exact completes), ?_⟩
          intro other same
          cases same
          exact ⟨clean.transfer (project := fun world : World => world.app.config) step.1 member,
            inputs, recent⟩
  refine (run_readout_eq_of_local_laws setup timeouts ledger reference
    deadline profile ?_).trans source.1
  intro elapsed history reached started
  rcases history with ⟨state, trace⟩
  cases state with
  | none => cases started
  | some state =>
      by_cases running : state.clock < settle
      · obtain ⟨recalled, facts⟩ := invariant elapsed ⟨some state, trace⟩ reached
        obtain ⟨clean, inputs, timers⟩ := facts state rfl
        have continues := (cutoff_compiled_tick setup timeouts close settle capacity release
          gossip watch enough durations state trace timers intended fee clean recalled).1
        let project (final : (Graph).Config) : Option (Config Player L setup.program.terminalCtx) :=
          if done : final.cut.Terminal then
            some (setup.graphReadout setup.informationDependencies ⟨final, done⟩) else none
        have mapped := congrArg (PMF.map project) continues
        simp only [PMF.map_bind, PMF.bind_bind] at mapped
        rw [compiled_step_bind setup timeouts ledger intended fee state trace running
          (canonicalReadoutLaw setup timeouts ledger reference)]
        exact mapped
      · have settled : protocol.terminal (some state) := Nat.le_of_not_gt running
        rw [model.runBehavioralFrom_of_terminal profile 1 settled, PMF.pure_bind]

/-- A revision can change recipient observations, retry behavior and
publication. A per-transition retained fraction bounds the distance to the
intended source law on the actual revised compiled clients. -/
theorem cutoff_revision_readout_withinTV
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (deadline : (Graph).order.eventCount * deadlineSpan timeouts ≤ settle)
    (formed : setup.WellFormed) (intended : Profile setup.intendedModel.behavioralSignature)
    (fee : Player → Nat)
    (policies : TickLedger.Policies Player Unit Watcher
      (WitnessedSubmission Graph) (WireBody Graph))
    (retention : Set.Ioc (0 : ℝ) 1)
    (retained : TickLedger.RetainsTransitions
      (TickLedger.cutoffService close settle capacity release gossip watch)
      (compiled) policies retention) :
    let base := TickLedger.cutoffService close settle capacity release gossip watch
    let ledger := base.withPolicies policies
    PMF.WithinTV (1 - retention.val ^ (settle + 1))
      (((game setup timeouts ledger).runBehavioral (compile setup timeouts ledger intended fee)
        (settle + 1)).map (readout setup timeouts ledger))
      ((setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun history => setup.protocolReadout history.state)) := by
  let base := TickLedger.cutoffService close settle capacity release gossip watch
  let observe (world : Option World) := readConfig setup (world.map TickLedger.State.app)
  have compared := TickLedger.revision_readout_withinTV base (compiled) policies retention
    retained State.publicView State.playerView observe
    (compile setup timeouts base intended fee) (settle + 1)
  have exactReadout := cutoff_compile_readout_eq setup timeouts close settle capacity release
    gossip watch enough durations deadline formed intended fee
  exact exactReadout ▸ compared

end VegasExperiments.TickLedgerCompiler
