module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.ArrivalIncentives
public import Vegas.Examples.OddsEvensFairDistribution
public import GameTheory.Protocol.FiniteHorizon
public import GameTheory.Analysis.Protocol.AssessmentCompactness
public import GameTheory.Analysis.Protocol.BehavioralBayes
public import GameTheory.Math.Probability.RelativeTremble
public import GameTheory.Math.Probability.UniformTremble
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Odds–Evens with a pending opening at a decision

Both players bind before either publication is enabled. Even can then
broadcast its authentic opening at tick one. It remains pending at Odd's
callback at tick two, and the builder includes submitted openings at tick
three. Odd's private callback sees the packet if its route has delivered it.
The builder's route and its protected inclusion are independent of this
player route. Opening actions can only publish the player's bound bit.
-/

noncomputable section

namespace VegasExperiments.PendingOpening

open Vegas Vegas.Examples Vegas.SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability Vegas.EventGraphRuntime

abbrev Player := OddsEvens.Player

inductive State
  | bindEven
  | bindOdd (even : Bool)
  | openEven (even odd : Bool)
  | openOdd (even odd sentEven : Bool)
  | settled (even odd sentEven sentOdd : Bool)
  deriving DecidableEq, Fintype

/-- The fourth stage still has an outstanding packet if Even broadcast.
The application has yet to publish either opening to the ledger. -/
def State.pending : State → Option (Nat × Bool)
  | .openOdd e _ true => some (1, e)
  | _ => none

def State.clock : State → Nat
  | .bindEven | .bindOdd _ => 0
  | .openEven .. => 1
  | .openOdd .. => 2
  | .settled .. => 3

/-- The recipient reads an arriving pending packet at its callback. -/
def arrived (delay : Nat) (state : State) : Option Bool :=
  state.pending.bind fun (clock, bit) =>
    if clock + delay ≤ state.clock then some bit else none

inductive View
  | idle
  | bind
  | opening (own : Bool) (received : Option Bool)
  deriving DecidableEq, Fintype

def view (delay : Nat) : Player → State → View
  | false, .bindEven | true, .bindOdd _ => .bind
  | false, .openEven e _ => .opening e none
  | true, state@(.openOdd _ o _) => .opening o (arrived delay state)
  | _, _ => .idle

/-- At the same decision the packet is still pending in both networks.
A one-tick route reveals the other binding. A two-tick route does not. -/
theorem different_views (even odd : Bool) :
    view 1 true (.openOdd even odd true) = .opening odd (some even) ∧
      view 2 true (.openOdd even odd true) = .opening odd none := by
  decide +revert

def State.actor : State → Option Player
  | .bindEven | .openEven .. => some false
  | .bindOdd _ | .openOdd .. => some true
  | .settled .. => none

def State.mover (state : State) : Player := state.actor.getD false

def State.finished (state : State) : Prop := state.actor = none

def State.advance : State → Bool → State
  | .bindEven, bit => .bindOdd bit
  | .bindOdd e, bit => .openEven e bit
  | .openEven e o, sent => .openOdd e o sent
  | .openOdd e o sentEven, sentOdd => .settled e o sentEven sentOdd
  | s@(.settled ..), _ => s

def State.rank : State → Nat
  | .bindEven => 0
  | .bindOdd .. => 1
  | .openEven .. => 2
  | .openOdd .. => 3
  | .settled .. => 4

abbrev execution : ExecutionProtocol Player where
  State := State
  Action _ := Bool
  init := .bindEven
  active state who := state.actor = some who
  terminal := State.finished
  available _ _ := Set.univ
  step state joint := PMF.pure (state.advance ((joint.1 state.mover).getD false))
  progress state running := by
    refine ⟨fun who => if state.actor = some who then some false else none, fun who => ?_⟩
    cases state <;> cases who <;> simp [State.actor]

abbrev signals (delay : Nat) : InfoSignals execution where
  PublicSignal := Unit
  PrivateSignal _ := View
  initialPublic := ()
  initialPrivate who := view delay who .bindEven
  publicSignal _ := ()
  privateSignal who event := view delay who event.target
  InfoState _ := View
  initInfo _ signal _ := signal
  pushInfo _ _ _ signal _ := signal

theorem info_eq (delay : Nat) (who : Player) {state} (trace : execution.Trace state) :
    (signals delay).infoOf who trace = view delay who state := by
  cases trace <;> rfl

def menu : View → Set (Option Bool)
  | .idle => {none}
  | _ => {move | move.isSome}

abbrev model (delay : Nat) : InformationModel execution where
  toInfoSignals := signals delay
  menu _ := menu
  menu_adequate who state trace choice := by
    rw [info_eq delay who trace]
    cases state <;> cases who <;> cases choice <;>
      simp [view, menu, LegalOption, State.actor]

theorem step_eq {state target : State} {joint : Player → Option Bool}
    (legal : execution.Legal state joint)
    (reached : target ∈ (execution.step state ⟨joint, legal⟩).support) :
    target = state.advance ((joint state.mover).getD false) :=
  (PMF.mem_support_pure_iff _ _).mp reached

private theorem rank_trace {state} : (trace : execution.Trace state) →
    state.rank = trace.length
  | .start => rfl
  | .extend (source := priorState) prior joint legal reached => by
    rw [congrArg State.rank (step_eq legal reached), Trace.length, ← rank_trace prior]
    cases priorState with
    | settled => exact (legal.1 rfl).elim
    | _ => rfl

theorem bounded : execution.BoundedHorizon 4 := by
  intro state trace length
  rw [← rank_trace trace] at length
  cases state <;> simp_all [State.rank, State.finished, State.actor]

def State.parent : State → State
  | .bindEven | .bindOdd _ => .bindEven
  | .openEven e _ => .bindOdd e
  | .openOdd e o _ => .openEven e o
  | .settled e o sentEven _ => .openOdd e o sentEven

def State.lastChoice : State → Bool
  | .bindEven => false
  | .bindOdd bit | .openEven _ bit | .openOdd _ _ bit | .settled _ _ _ bit => bit

theorem legal_joint {state : State} {joint : Player → Option Bool}
    (legal : execution.Legal state joint) :
    joint = execution.singletonJoint state.mover (some ((joint state.mover).getD false)) := by
  have acts : execution.active state state.mover := by
    cases state <;> first | rfl | exact (legal.1 rfl).elim
  obtain ⟨choice, hc⟩ := (execution.legalOption_of_legal legal state.mover)
    |>.exists_eq_some_of_active (joint state.mover) acts
  rw [hc]
  funext who
  by_cases owner : who = state.mover
  · subst who
    simp [singletonJoint, hc]
  · have inactive : ¬ execution.active state who := by
      cases state <;> simp_all [State.mover, State.actor]
    have noChoice := (execution.legalOption_of_legal legal who)
      |>.eq_none_of_inactive (joint who) inactive
    simp [singletonJoint, owner, noChoice]

theorem step_parent {state target : State} {joint : Player → Option Bool}
    (legal : execution.Legal state joint)
    (reached : target ∈ (execution.step state ⟨joint, legal⟩).support) :
    state = target.parent ∧
      joint = execution.singletonJoint target.parent.mover (some target.lastChoice) := by
  have same := step_eq legal reached
  have choices := legal_joint legal
  rw [same]
  cases state <;> first | exact ⟨rfl, choices⟩ | exact (legal.1 rfl).elim

theorem treeShaped : execution.IsTreeShaped := by
  apply ExecutionProtocol.isTreeShaped_of_predecessor_unique
  · intro state joint legal reached
    have same := step_eq legal reached
    cases state <;> cases same
  · intro target first second firstJoint secondJoint firstLegal secondLegal
      fromFirst fromSecond
    obtain ⟨a, b⟩ := step_parent firstLegal fromFirst
    obtain ⟨c, d⟩ := step_parent secondLegal fromSecond
    exact ⟨a.trans c.symm, b.trans d.symm⟩

instance : Finite execution.History :=
  let : Fintype execution.State := inferInstanceAs (Fintype State)
  let : Fintype execution.History := execution.historyFintype treeShaped
  inferInstance

/-- The local history available at a decision determines prior own moves. -/
def recordedPlay (delay : Nat) : Player → State → List (View × Bool)
  | false, .bindOdd e | false, .openEven e _ => [(.bind, e)]
  | false, .openOdd e _ sent | false, .settled e _ sent _ =>
    [(.opening e none, sent), (.bind, e)]
  | true, .openEven _ o | true, .openOdd _ o _ => [(.bind, o)]
  | true, .settled e o sent opened =>
    [(view delay true (.openOdd e o sent), opened), (.bind, o)]
  | _, _ => []

theorem ownPlay_eq (delay : Nat) (who : Player) {state}
    (trace : execution.Trace state) :
    (model delay).ownPlay who trace = recordedPlay delay who state := by
  induction trace with
  | start => cases who <;> rfl
  | @extend source target prior joint legal reached ih =>
    obtain ⟨parent, moved⟩ := step_parent legal reached
    rw [InfoSignals.ownPlay_extend, ih, info_eq, parent, moved]
    cases target with
    | bindEven =>
      have impossible := step_eq legal reached
      rw [parent] at impossible
      cases impossible
    | _ => cases who <;> rfl

private theorem recordedPlay_eq_of_view (delay : Nat) (who : Player) {first second : State}
    {action : Bool} (available : some action ∈ menu (view delay who first))
    (same : view delay who first = view delay who second) :
    recordedPlay delay who first = recordedPlay delay who second := by
  cases who <;> cases first <;> cases second <;>
    simp_all [view, menu, recordedPlay]

theorem decisionRecall (delay : Nat) : (model delay).DecisionRecall := by
  intro who site first second
  obtain ⟨_, _, action, available⟩ := site.2
  have sameFirst := (info_eq delay who first.1.trace).symm.trans first.2
  have sameSecond := (info_eq delay who second.1.trace).symm.trans second.2
  change some action ∈ menu site.1 at available
  rw [ownPlay_eq, ownPlay_eq]
  rw [← sameFirst] at available
  exact recordedPlay_eq_of_view delay who available (sameFirst.trans sameSecond.symm)

variable (delay : Nat)

abbrev Policy := (model delay).BehavioralPolicy
abbrev Profile := ∀ who, Policy delay who

def choose (who : Player) (seen : View) (bit : Bool) : (model delay).Choice who seen :=
  ⟨match seen with | .idle => none | _ => some bit,
    by cases seen <;> simp [menu]⟩

def decision (profile : Profile delay) (who : Player) (seen : View) : PMF Bool :=
  (profile who seen).map fun choice => choice.1.getD false

/-- Independent uniform bindings and unconditional publication of the bound
bit are implementable even when the publication callback has extra input. -/
def client : Profile delay := fun who seen =>
  match seen with
  | .bind => (uniformLaw Bool).map (choose delay who .bind)
  | other => PMF.pure (choose delay who other true)

@[simp] theorem client_bind (who : Player) :
    decision delay (client delay) who .bind = uniformLaw Bool := by
  change (((uniformLaw Bool).map (choose delay who .bind)).map
    (fun choice => choice.1.getD false)) = _
  rw [PMF.map_comp]
  exact PMF.map_id _

@[simp] theorem client_open (who : Player) (bit : Bool) (received : Option Bool) :
    decision delay (client delay) who (.opening bit received) = PMF.pure true := by
  change ((PMF.pure (choose delay who (.opening bit received) true)).map
    (fun choice => choice.1.getD false)) = _
  rw [PMF.pure_map]
  rfl

def stateRun (profile : Profile delay) : Nat → State → PMF State
  | 0, state => PMF.pure state
  | remaining + 1, state =>
    if state.actor.isNone then PMF.pure state else
      (decision delay profile state.mover (view delay state.mover state)).bind fun move =>
        stateRun profile remaining (state.advance move)

/-- Marginalizing the actual history runner gives the phase-by-phase runner.
No information or action data is identified across delay settings. -/
theorem stateRun_eq (profile : Profile delay) (steps : Nat) (history : execution.History) :
    ((model delay).runBehavioralFrom profile steps history).map History.state =
      stateRun delay profile steps history.state := by
  induction steps generalizing history with
  | zero =>
    change (PMF.pure history).map History.state = _
    rw [PMF.pure_map]
    rfl
  | succ steps induction =>
    by_cases stopped : execution.terminal history.state
    · rw [InformationModel.runBehavioralFrom_of_terminal _ _ _ stopped, PMF.pure_map, stateRun]
      have finished : history.state.actor = none := stopped
      simp only [finished, Option.isNone_none, ↓reduceIte]
    · rw [InformationModel.runBehavioralFrom_succ_of_not_terminal _ _ _ stopped,
        InformationModel.behavioralJoint_eq_map_of_at_most_one_active
          _ _ _ _ history.state.mover (by
            intro who active
            change history.state.actor = some who at active
            simp [State.mover, active]), PMF.bind_map, stateRun]
      have running : history.state.actor.isNone = false := by
        cases phase : history.state.actor with
        | none => exact (stopped phase).elim
        | some who => rfl
      simp only [running, Bool.false_eq_true, ↓reduceIte, decision, PMF.bind_map]
      rw [← info_eq delay history.state.mover history.trace]
      rw [PMF.map_bind]
      apply bind_congr_on_support
      intro choice _
      simp only [Function.comp_def, execution, PMF.pure_bindOnSupport]
      rw [induction]
      have identifies : execution.singletonJoint history.state.mover choice.1
          history.state.mover = choice.1 := by simp [singletonJoint]
      change stateRun delay profile steps
        (history.state.advance
          ((execution.singletonJoint history.state.mover choice.1 history.state.mover).getD false))
           = _
      rw [identifies]

abbrev Publication := PublicationResult Bool

def published (bit sent : Bool) : Publication :=
  if sent then .success bit else .failure

/-- The typed readout retains both bindings and both publication results. -/
abbrev Outcome := (Bool × Bool) × (Publication × Publication)

def readout : State → Outcome
  | .settled e o se so => ((e, o), (published e se, published o so))
  | _ => ((false, false), (.failure, .failure))

def cash (result : Outcome) (who : Player) : ℝ :=
  OddsEvens.cash result.2.1 result.2.2 who

def payoff (history : execution.History) (who : Player) : ℝ :=
  cash (readout history.state) who

def completed (bits : Bool × Bool) : Outcome :=
  (bits, (.success bits.1, .success bits.2))

def evaluated (profile : Profile delay) : PMF Outcome :=
  (stateRun delay profile 4 .bindEven).map readout

theorem evaluated_eq (profile : Profile delay) :
    (((model delay).runBehavioral profile 4).map History.state).map readout =
      evaluated delay profile :=
  congrArg (PMF.map readout) (stateRun_eq delay profile 4 execution.initHistory)

theorem evaluated_formula (profile : Profile delay) :
    evaluated delay profile = (decision delay profile false .bind).bind fun e =>
      (decision delay profile true .bind).bind fun o =>
        (decision delay profile false (.opening e none)).bind fun se =>
          (decision delay profile true (view delay true (.openOdd e o se))).map fun so =>
            ((e, o), (published e se, published o so)) := by
  simp only [evaluated, stateRun, State.actor, Option.isNone_some, Bool.false_eq_true, ite_false,
    State.mover, Option.getD_some, view, State.advance, PMF.map_bind, PMF.pure_map, readout]
  rfl

theorem client_odd (e o se : Bool) :
    decision delay (client delay) true (view delay true (.openOdd e o se)) =
      PMF.pure true :=
  client_open delay true o _

/-- The honest law matches the untimed fair binding game before converting to
the full initialized typed configuration and cash readout. -/
theorem prescribed_eq :
    evaluated delay (client delay) = ArrivalIncentives.fairReadout.map completed := by
  simp only [evaluated_formula, client_bind, client_open, client_odd, PMF.pure_bind,
    PMF.pure_map, published, ↓reduceIte,
    ArrivalIncentives.fairReadout, ArrivalIncentives.fair,
    PMF.map_bind, PMF.map_comp, Function.comp_def, completed]
  rfl

/-- The change in observations occurs on prescribed play. At the callback,
the distribution over views retains the earlier bit exactly on the fast route. -/
theorem callback_view_law :
    ((model delay).runBehavioral (client delay) 3).map (fun h => view delay true h.state) =
      ArrivalIncentives.fairReadout.map (fun bits =>
        .opening bits.2 (if 1 + delay ≤ 2 then some bits.1 else none)) := by
  change ((model delay).runBehavioralFrom (client delay) 3 execution.initHistory).map
    (view delay true ∘ History.state) = _
  rw [← PMF.map_comp, stateRun_eq]
  change (stateRun delay (client delay) 3 .bindEven).map (view delay true) = _
  simp only [stateRun, State.actor, Option.isNone_some, Bool.false_eq_true, ite_false,
    State.mover, Option.getD_some, view, State.advance, client_bind, client_open, PMF.pure_bind,
    PMF.map_bind, PMF.pure_map, ArrivalIncentives.fairReadout, ArrivalIncentives.fair,
    PMF.map_comp, Function.comp_def, arrived, State.pending, State.clock, Option.bind_some]
  rfl

def settledReadout (result : Outcome) :
    Option (Config Player simpleExpr OddsEvens.program.terminalCtx) ×
      (Player → ℝ) :=
  (if result.2 = (PublicationResult.success result.1.1, .success result.1.2) then
    some (OddsEvens.bitConfig result.1.1 result.1.2) else none, cash result)

theorem intended_typed_cash_law :
    (evaluated delay (client delay)).map settledReadout = OddsEvens.uniformJointDistribution := by
  rw [prescribed_eq, PMF.map_comp]
  simp only [ArrivalIncentives.fairReadout, ArrivalIncentives.fair,
    PMF.map_bind, PMF.map_comp, Function.comp_def, completed, settledReadout, ite_true,
    OddsEvens.uniformJointDistribution]
  rfl

theorem update_decision_own (profile : Profile delay) (who : Player)
    (replacement : Policy delay who) (seen : View) :
    decision delay
      (GameTheory.Profile.update (sig := (model delay).behavioralSignature)
        profile who replacement) who seen =
      (replacement seen).map (fun choice => choice.1.getD false) := by
  unfold decision
  rw [GameTheory.Profile.update_same]

theorem update_decision_other (profile : Profile delay) {who other : Player}
    (different : other ≠ who) (replacement : Policy delay who) (seen : View) :
    decision delay
      (GameTheory.Profile.update (sig := (model delay).behavioralSignature)
        profile who replacement) other seen = decision delay profile other seen := by
  unfold decision
  rw [GameTheory.Profile.update_of_ne _ _ different]

private theorem cash_le_binding (e o sent : Bool) (who : Player) :
    cash ((e, o), (published e (if who then true else sent),
      published o (if who then sent else true))) who ≤
      ArrivalIncentives.bindingPayoff (e, o) who := by
  cases e <;> cases o <;> cases sent <;> cases who <;>
    norm_num [cash, published, ArrivalIncentives.bindingPayoff, OddsEvens.cash,
      OddsEvens.even, OddsEvens.odd]

/-- Erase a whole target deviation to its binding law. Conditional on both
bound bits, the deviator's new decision can only preserve or lower its
payoff against the prescribed peer. The opening policy itself may use the
arrival signal and have a different law in every continuation. -/
theorem deviation_value_le (who : Player) (replacement : Policy delay who) :
    let alternative : (ArrivalIncentives.bindingForm 0).sig.Strategy who :=
      fun _ => (replacement .bind).map (fun choice => choice.1.getD false)
    expect (evaluated delay
      (GameTheory.Profile.update (sig := (model delay).behavioralSignature)
        (client delay) who replacement)) (cash · who) ≤
      expect ((ArrivalIncentives.bindingForm 0).play
        (GameTheory.Profile.update ArrivalIncentives.fair who alternative))
        (ArrivalIncentives.bindingPayoff · who) := by
  dsimp only
  rw [evaluated_formula]
  cases who with
  | false =>
    simp only [update_decision_own,
      update_decision_other delay _ (by decide : true ≠ false), client_bind, client_odd,
      PMF.pure_map, expect_bind_of_finite, OddsEvens.even,
      OddsEvens.odd, GameTheory.Profile.update_same,
      GameTheory.Profile.update_of_ne _ _ (by decide : true ≠ false),
      ArrivalIncentives.fair, expect_map, Function.comp_def]
    apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    intro e _
    apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    intro o _
    apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
    intro sent _
    rw [expect_pure]
    exact cash_le_binding (e.1.getD false) o (sent.1.getD false) false
  | true =>
    simp only [update_decision_own,
      update_decision_other delay _ (by decide : false ≠ true), client_bind, client_open,
      PMF.pure_bind, expect_bind_of_finite, OddsEvens.even,
      OddsEvens.odd, GameTheory.Profile.update_same,
      GameTheory.Profile.update_of_ne _ _ (by decide : false ≠ true),
      ArrivalIncentives.fair, expect_map, Function.comp_def]
    apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    intro e _
    apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    intro o _
    apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
    intro sent _
    exact cash_le_binding e (o.1.getD false) (sent.1.getD false) true

theorem history_value_eq (profile : Profile delay) (who : Player) :
    expect ((model delay).runBehavioral profile 4) (payoff · who) =
      expect (evaluated delay profile) (cash · who) := by
  rw [← evaluated_eq, expect_map, expect_map]
  rfl

theorem prescribed_value (who : Player) :
    expect (ArrivalIncentives.bindingForm 0 |>.play ArrivalIncentives.fair)
        (ArrivalIncentives.bindingPayoff · who) =
      expect ((model delay).runBehavioral (client delay) 4) (payoff · who) := by
  rw [history_value_eq, prescribed_eq, expect_map]
  rfl

/-- Exact Nash preservation via a gain bound in the two-binding source
game. The target admits signal-dependent opening deviations. -/
theorem nash : IsNash ((model delay).toBehavioralGameForm 4) (euPreference payoff)
    (client delay) := by
  apply (isNash_iff_isεNash_zero _ _).mpr
  have source := (isNash_iff_isεNash_zero _ _).mp ArrivalIncentives.fair_nash_before_delivery
  have transfer := GameForm.isεNash_of_expected_gain_coverage
    (target := (model delay).toBehavioralGameForm 4) (targetUtility := payoff)
    (candidate := client delay) (error := 0) source ?_
  · simpa only [add_zero] using transfer
  · intro who replacement
    refine ⟨fun _ => (replacement .bind).map (fun choice => choice.1.getD false), ?_⟩
    simp only [prescribed_value delay who, add_zero]
    exact sub_le_sub_right ((history_value_eq delay _ who).trans_le
      (deviation_value_le delay who replacement)) _

/-- An example replacement that refuses to open after receiving Even's
pending packet and otherwise follows the prescribed client. -/
def omitAfterArrival : Policy delay true
  | .opening bit (some opponent) =>
    PMF.pure (choose delay true (.opening bit (some opponent)) false)
  | seen => client delay true seen

def contingentProfile : Profile delay :=
  GameTheory.Profile.update (sig := (model delay).behavioralSignature)
    (client delay) true (omitAfterArrival delay)

private theorem contingent_binds (who : Player) :
    decision delay (contingentProfile delay) who .bind = uniformLaw Bool := by
  cases who
  · rw [contingentProfile, update_decision_other delay _ (by decide : false ≠ true),
      client_bind]
  · rw [contingentProfile, update_decision_own]
    exact client_bind delay true

private theorem contingent_even (bit : Bool) :
    decision delay (contingentProfile delay) false (.opening bit none) = PMF.pure true := by
  rw [contingentProfile, update_decision_other delay _ (by decide : false ≠ true),
    client_open]

/-- One legal strategy has different expected payoffs under the two routes.
The gain proof tolerates this change in deviation laws. -/
theorem contingent_payoff :
    expect (evaluated 1 (contingentProfile 1)) (cash · true) = 0 ∧
      expect (evaluated 2 (contingentProfile 2)) (cash · true) = 100 := by
  have fast (e o : Bool) :
      decision 1 (contingentProfile 1) true (view 1 true (.openOdd e o true)) =
        PMF.pure false := by
    rw [(different_views e o).1, contingentProfile, update_decision_own]
    change (PMF.pure (choose 1 true (.opening o (some e)) false)).map
      (fun choice => choice.1.getD false) = _
    rw [PMF.pure_map]
    rfl
  have slow (e o : Bool) :
      decision 2 (contingentProfile 2) true (view 2 true (.openOdd e o true)) =
        PMF.pure true := by
    rw [(different_views e o).2, contingentProfile, update_decision_own]
    exact client_open 2 true o none
  constructor
  · have noCash (e o : Bool) : cash ((e, o), (published e true, published o false)) true = 0 := by
      norm_num [cash, published, OddsEvens.cash, OddsEvens.odd]
    simp only [evaluated_formula, contingent_binds, contingent_even, PMF.pure_bind, fast,
      PMF.pure_map, expect_bind_of_finite, expect_pure, noCash, expect_constant]
  · have same : evaluated 2 (contingentProfile 2) = evaluated 2 (client 2) := by
      simp only [evaluated_formula, contingent_binds, contingent_even, PMF.pure_bind, slow,
        client_bind, client_open, client_odd]
    rw [same, prescribed_eq, expect_map]
    exact ArrivalIncentives.fair_value true

/-- For each route a single fully mixed sequence supplies all the beliefs,
including those after a missing opening on a route that would deliver it. -/
theorem consistent_client :
    ∃ assessment : (model delay).BehavioralAssessment,
      assessment.strategy = client delay ∧
      assessment.IsSequentiallyConsistent
        (decisionRecall delay).decisionInformationAntichain := by
  classical
  let t := relativeTremble (fun _ => 1)
  have positive := relativeTremble_pos (fun _ => 1) (fun _ => zero_lt_one)
  have small := relativeTremble_lt_one (fun _ => 1)
  have vanishes := relativeTremble_tendsto (fun _ => 1) (fun _ => zero_lt_one)
  let choiceFintype (who : Player) (seen : View) :
      Fintype ((model delay).Choice who seen) := Fintype.ofFinite _
  let _ (who : Player) (seen : View) : Nonempty ((model delay).Choice who seen) :=
    ⟨choose delay who seen false⟩
  let uniform (who : Player) (seen : View) : PMF ((model delay).Choice who seen) :=
    @uniformLaw _ (choiceFintype who seen) _
  let perturbed (n : Nat) : Profile delay := fun who seen =>
    mix (t n) (positive n).le (small n).le (uniform who seen) (client delay who seen)
  have mixed (n : Nat) (who : Player) (site : (model delay).InformationSite who)
      (choice : (model delay).Choice who site.1) :
      choice ∈ (perturbed n who site.1).support :=
    @mem_support_mix_uniform _ (choiceFintype who site.1) _ (t n)
      (positive n) (small n).le (client delay who site.1) choice
  let sequence (n : Nat) :=
    (model delay).bayesAssessment (perturbed n) (mixed n)
      (decisionRecall delay).decisionInformationAntichain
  let _ (who : Player) (site : (model delay).InformationSite who) :
      Finite ((model delay).InformationHistory who site.1) := inferInstance
  have _ : ∀ who, Countable ((model delay).InfoState who) :=
    fun _ => inferInstanceAs (Countable View)
  obtain ⟨limit, subseq, subseqIncreasing, strategies, joint⟩ :=
    (model delay).exists_subseq_behavioralAssessmentConvergesPointwise sequence
  refine ⟨limit, ?_, joint.isSequentiallyConsistent
    (decisionRecall delay).decisionInformationAntichain ?_ ?_⟩
  · funext who seen
    exact (strategies who seen).unique
      (pmfConvergesPointwise_mix_zero (fun n => t (subseq n))
        (fun n => (positive (subseq n)).le) (fun n => (small (subseq n)).le)
        (vanishes.comp subseqIncreasing.tendsto_atTop) _ _)
  · intro n
    exact mixed (subseq n)
  · intro n
    exact (model delay).bayesAssessment_isBayesConsistent _ _ _

/-- The generic reached-site reduction can discharge both binding choices:
the uniform first binding gives their sole information sites positive mass. -/
theorem bind_positive (who : Player) (site : (model delay).InformationSite who)
    (bind : site.1 = .bind) : 0 < (model delay).informationMass (client delay) who site := by
  classical
  apply ((model delay).informationMass_pos_iff _ _ _).mpr
  cases who
  · refine ⟨⟨execution.initHistory, bind.symm⟩, ?_⟩
    change 0 < (PMF.pure execution.initHistory) execution.initHistory
    simp
  · let joint := execution.singletonJoint false (some false)
    have legal : execution.Legal .bindEven joint := by
      refine ⟨fun impossible => ?_, ?_⟩
      · cases impossible
      · intro p
        cases p <;> simp [joint, State.actor]
    have received : State.bindOdd false ∈ (execution.step execution.init ⟨joint, legal⟩).support :=
      (PMF.mem_support_pure_iff _ _).mpr rfl
    let branch : execution.History := ⟨.bindOdd false, .extend .start joint legal received⟩
    refine ⟨⟨branch, (info_eq delay true branch.trace).trans bind.symm⟩, ?_⟩
    apply (PMF.apply_pos_iff _ _).mpr
    change branch ∈ ((model delay).runBehavioralFrom (client delay) 1 execution.initHistory).support
    rw [InformationModel.runBehavioralFrom_succ_of_not_terminal _ _ _ legal.1,
      InformationModel.behavioralJoint_eq_map_of_at_most_one_active _ _ _ _ false (by
        intro who reached
        cases who <;> first | rfl | cases reached), PMF.bind_map]
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨choose delay false .bind false, ?_, ?_⟩
    · change choose delay false .bind false ∈
        ((uniformLaw Bool).map (choose delay false .bind)).support
      exact PMF.mem_support_map_iff _ _ _ |>.mpr ⟨false, mem_support_uniformLaw _, rfl⟩
    · simp only [execution, PMF.pure_bindOnSupport, InformationModel.runBehavioralFrom,
        runRandomizedFor_zero]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl

private theorem opening_value_le (who : Player) (state : State) (bit : Bool)
    (signal : Option Bool) (seen : view delay who state = .opening bit signal)
    (replacement : Policy delay who) :
    expect (stateRun delay
      (GameTheory.Profile.update (sig := (model delay).behavioralSignature)
        (client delay) who replacement) 4 state) (fun s => cash (readout s) who) ≤
      expect (stateRun delay (client delay) 4 state) (fun s => cash (readout s) who) := by
  cases who <;> cases state <;> simp only [view, reduceCtorEq] at seen
  · rename_i e o
    simp only [stateRun, State.actor, Option.isNone_some, Option.isNone_none, Bool.false_eq_true,
      ite_false, ite_true, State.advance, State.mover, Option.getD_some, view, update_decision_own,
      update_decision_other delay _ (by decide : true ≠ false), client_open, PMF.pure_bind,
      expect_bind_of_finite, expect_pure, readout]
    apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
    intro sent _
    exact cash_le_binding e o sent false
  · rename_i e o sentEven
    simp only [stateRun, State.actor, Option.isNone_some, Option.isNone_none, Bool.false_eq_true,
      ite_false, ite_true, State.advance, State.mover, Option.getD_some, view, update_decision_own,
      client_open, PMF.pure_bind, expect_bind_of_finite, expect_pure, readout]
    apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
    intro sent _
    have canOpen := OddsEvens.successful_opening_strictly_improves true o
      (published e sentEven) (published e sentEven)
    cases sent
    · have improves : OddsEvens.cash (published e sentEven) .failure true ≤
          OddsEvens.cash (published e sentEven) (.success o) true := canOpen.le
      change (OddsEvens.cash (published e sentEven) .failure true : ℝ) ≤
        ↑(OddsEvens.cash (published e sentEven) (.success o) true)
      exact_mod_cast improves
    · exact le_rfl

theorem unreached_optimal (assessment : (model delay).BehavioralAssessment)
    (strategy : assessment.strategy = client delay)
    (who : Player) (site : (model delay).InformationSite who)
    (unreached : (model delay).informationMass assessment.strategy who site = 0)
    (choice : (model delay).Choice who site.1) :
    (assessment.truncatedContinuationContext site (payoff · who) 4).value
        ((assessment.strategy who).withLaw site.1 (PMF.pure choice)) ≤
      (assessment.truncatedContinuationContext site (payoff · who) 4).value
        (assessment.strategy who) := by
  have opening : ∃ bit seen, site.1 = .opening bit seen := by
    cases info : site.1 with
    | idle =>
      obtain ⟨_, _, move, allowed⟩ := site.2
      change some move ∈ menu site.1 at allowed
      simp [info, menu] at allowed
    | bind =>
      have positive := bind_positive delay who site info
      rw [strategy] at unreached
      exact (ne_of_gt positive unreached).elim
    | opening bit seen => exact ⟨bit, seen, rfl⟩
  obtain ⟨bit, signal, opening⟩ := opening
  simp only [InformationModel.BehavioralAssessment.truncatedContinuationContext_value, strategy,
    GameTheory.Profile.update_eq_self, expect_bind_of_finite]
  apply expect_mono _ (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  intro history _
  have observation := (info_eq delay who history.1.trace).symm.trans
    (history.2.trans opening)
  have comparison := opening_value_le delay who history.1.state bit signal observation
    ((client delay who).withLaw site.1 (PMF.pure choice))
  rw [← stateRun_eq, ← stateRun_eq, expect_map, expect_map] at comparison
  exact comparison

/-- The same compiled clients preserve Nash and sequential equilibrium and
produce the intended joint typed and cash law at every recipient delay. -/
theorem preservation :
    ∃ assessment : (model delay).BehavioralAssessment,
      assessment.IsSequentialEquilibrium (decisionRecall delay).decisionInformationAntichain
        bounded.wellFoundedHistories (fun who history => payoff history who) ∧
      IsNash ((model delay).toBehavioralGameForm 4) (euPreference payoff) assessment.strategy ∧
      ((model delay).runBehavioral assessment.strategy 4).map
        (settledReadout ∘ readout ∘ History.state) = OddsEvens.uniformJointDistribution := by
  obtain ⟨assessment, strategy, consistent⟩ := consistent_client delay
  have equilibrium : IsNash ((model delay).toBehavioralGameForm 4) (euPreference payoff)
      assessment.strategy := strategy.symm ▸ nash delay
  refine ⟨assessment, ?_, equilibrium, ?_⟩
  · apply (assessment.isSequentialEquilibrium_iff_truncated_of_bounded _
      (decisionRecall delay).decisionInformationAntichain bounded.wellFoundedHistories
      bounded (fun who history => payoff history who)).mpr
    exact (assessment.isSequentialEquilibriumFor_iff_nash_and_unreached _
      (decisionRecall delay) bounded payoff).mpr
      ⟨consistent, equilibrium, unreached_optimal delay assessment strategy⟩
  · rw [strategy, ← PMF.map_comp, ← PMF.map_comp, evaluated_eq]
    exact intended_typed_cash_law delay

end VegasExperiments.PendingOpening
