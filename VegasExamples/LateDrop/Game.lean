module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.StateKernel
public import GameTheory.Analysis.Protocol.Beliefs.ConsistencyCompletion
public import GameTheory.Analysis.Protocol.Beliefs.ReachBounds
public import GameTheory.Math.Probability.ExpectationAtoms
public import GameTheory.Math.Probability.ExpectationBind
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Openings that can be sent late and dropped

A sender has committed to a value and may open it at a first turn, where an
opening is always included. In the larger game (`late = true`) a sender that
waited may still send its opening at a second turn, where it is included with
probability `q` and dropped otherwise. In the smaller game (`late = false`) the
second turn offers silence only. Both games have the same states, histories,
information and payoffs, and differ only in this menu entry.

The sender has one of three types. Types `low` and `high` committed to the same
bit and want to open. Type `loath` committed to the other bit and does not. The
insider knows the committed bit. The listener learns it from a successful
opening.

* After a success the listener takes a safe answer or guesses that the type is
  `high`.
* After a failure the insider keeps quiet or asks for a review. After a review
  the listener punishes or excuses. Punishing pays only against `high`.

The failure of an opening pays the sender zero whatever happens afterwards. The
listener does not see whether a failed opening was ever sent.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

/-- The sender's private type. -/
inductive LateDrop.Kind
  | low
  | high
  | loath
  deriving DecidableEq, Fintype, Inhabited

/-- The prior over sender types and the inclusion law of a late opening. -/
structure LateDrop where
  /-- The prior over types. -/
  prior : PMF LateDrop.Kind
  /-- The two types that want to open are equally likely. -/
  balanced : prior .low = prior .high
  /-- They have positive probability. -/
  opens : prior .low ≠ 0
  /-- Whether a late opening is included. -/
  inclusion : PMF Bool

namespace LateDrop

/-- The three players. -/
inductive Role
  | sender
  | insider
  | listener
  deriving DecidableEq, Fintype

/-- Execution states. Each records the path that reached it. In `failed`,
`reviewed`, `quiet` and `judged`, the flag `sent` says whether an opening was
sent late and dropped. -/
inductive State
  | start
  | early (kind : Kind)
  | late (kind : Kind)
  | opened (kind : Kind) (timely : Bool)
  | settled (kind : Kind) (timely guess : Bool)
  | failed (kind : Kind) (sent : Bool)
  | quiet (kind : Kind) (sent : Bool)
  | reviewed (kind : Kind) (sent : Bool)
  | judged (kind : Kind) (sent punish : Bool)
  deriving DecidableEq, Fintype

/-- The player who moves. -/
def State.actor : State → Option Role
  | .early _ | .late _ => some .sender
  | .opened _ _ | .reviewed _ _ => some .listener
  | .failed _ _ => some .insider
  | _ => none

/-- Play has stopped. -/
def State.done : State → Bool
  | .settled _ _ _ | .quiet _ _ | .judged _ _ _ => true
  | _ => false

/-- Every move is a Boolean: open, send, guess, ask for a review, punish. Only
the second turn restricts it, to silence in the smaller game. -/
def State.offers (late : Bool) : State → Bool → Bool
  | .late _, move => late || !move
  | _, _ => true

@[simp] theorem State.offers_false (late : Bool) (state : State) :
    state.offers late false = true := by
  cases state <;> simp [State.offers]

/-- The representative of the types with the same committed bit. -/
def Kind.committed : Kind → Kind
  | .loath => .loath
  | _ => .low

/-- What a player sees. An information state is represented by one of its
states, and by `start` when the player has no move. -/
def view : Role → State → State
  | .sender, state => state
  | .insider, .failed kind _ => .failed kind.committed false
  | .listener, .opened kind timely => .opened kind.committed timely
  | .listener, .reviewed _ _ => .reviewed .low false
  | _, _ => .start

theorem actor_view (who : Role) (state : State) :
    (view who state).actor = some who ↔ state.actor = some who := by
  cases who <;> cases state <;> simp [view, State.actor]

theorem offers_view (late : Bool) (who : Role) (state : State) (acts : state.actor = some who)
    (move : Bool) : (view who state).offers late move = state.offers late move := by
  cases who <;> cases state <;> simp_all [view, State.actor, State.offers]

/-- The options at an information state. -/
def menu (late : Bool) (who : Role) (info : State) : Set (Option Bool) :=
  {choice | match choice with
    | some move => info.actor = some who ∧ info.offers late move = true
    | none => info.actor ≠ some who}

/-- Whose choice a transition reads. -/
def State.mover (state : State) : Role := state.actor.getD .sender

variable (G : LateDrop)

/-- The successor law of a state under the mover's choice. -/
def advance : State → Bool → PMF State
  | .start, _ => G.prior.map .early
  | .early kind, true => PMF.pure (.opened kind true)
  | .early kind, false => PMF.pure (.late kind)
  | .late kind, true => G.inclusion.map fun included =>
      if included then .opened kind false else .failed kind true
  | .late kind, false => PMF.pure (.failed kind false)
  | .opened kind timely, guess => PMF.pure (.settled kind timely guess)
  | .failed kind sent, true => PMF.pure (.reviewed kind sent)
  | .failed kind sent, false => PMF.pure (.quiet kind sent)
  | .reviewed kind sent, punish => PMF.pure (.judged kind sent punish)
  | state, _ => PMF.pure state

/-- The execution protocol. -/
@[reducible] def arena (late : Bool) : ExecutionProtocol Role where
  State := State
  Action _ := Bool
  init := .start
  active state who := state.actor = some who
  available state _ := {move | state.offers late move = true}
  terminal state := state.done = true
  step state joint := G.advance state ((joint.1 state.mover).getD false)
  progress state _ := by
    refine ⟨fun who => if state.actor = some who then some false else none, fun who => ?_⟩
    by_cases acts : state.actor = some who <;> simp [acts]

/-- Views are emitted as private signals and replace the information state. -/
@[reducible] def signals (late : Bool) : InfoSignals (G.arena late) where
  PublicSignal := Unit
  PrivateSignal _ := State
  initialPublic := ()
  initialPrivate _ := .start
  publicSignal _ := ()
  privateSignal who event := view who event.target
  InfoState _ := State
  initInfo _ signal _ := signal
  pushInfo _ _ _ signal _ := signal

theorem infoOf_eq (late : Bool) (who : Role) : ∀ {state : State}
    (trace : (G.arena late).Trace state), (G.signals late).infoOf who trace = view who state
  | _, .start => by cases who <;> rfl
  | _, .extend _ _ _ _ => rfl

/-- The information model. -/
@[reducible] def model (late : Bool) : InformationModel (G.arena late) where
  toInfoSignals := G.signals late
  menu who info := menu late who info
  menu_adequate who state trace choice := by
    rw [infoOf_eq]
    cases choice with
    | none => simp [menu, LegalOption, actor_view]
    | some move =>
        simp only [menu, Set.mem_ofPred_eq, LegalOption, actor_view]
        exact and_congr_right fun acts => by rw [offers_view late who state acts]

/-! ## The tree of play -/

variable {G} {late : Bool}

/-- The state a state is entered from. -/
def State.parent : State → State
  | .late kind | .opened kind true => .early kind
  | .opened kind false | .failed kind _ => .late kind
  | .settled kind timely _ => .opened kind timely
  | .quiet kind sent | .reviewed kind sent => .failed kind sent
  | .judged kind sent _ => .reviewed kind sent
  | _ => .start

/-- The choice that led into a state. -/
def State.arrow : State → Bool
  | .opened _ _ | .reviewed _ _ => true
  | .failed _ sent => sent
  | .settled _ _ guess => guess
  | .judged _ _ punish => punish
  | _ => false

/-- The number of transitions before a state. -/
def State.depth : State → ℕ
  | .start => 0
  | .early _ => 1
  | .late _ | .opened _ true => 2
  | .opened _ false | .failed _ _ | .settled _ true _ => 3
  | .settled _ false _ | .quiet _ _ | .reviewed _ _ => 4
  | .judged _ _ _ => 5

theorem advance_parent {source target : State} {move : Bool} (running : source.done = false)
    (reached : target ∈ (G.advance source move).support) :
    source = target.parent ∧ (source.actor ≠ none → move = target.arrow) ∧
      target.depth = source.depth + 1 := by
  cases source <;> cases move <;>
    simp only [advance, PMF.mem_support_pure_iff, PMF.mem_support_map_iff, State.done,
      Bool.true_eq_false] at reached running
  all_goals first
    | (subst reached
       simp only [State.parent, State.arrow, State.actor, State.depth, ne_eq, not_false_eq_true,
         forall_true_left, reduceCtorEq, and_self, true_and])
    | (obtain ⟨included, _, rfl⟩ := reached
       cases included <;> simp [State.parent, State.arrow, State.actor, State.depth])
  all_goals rename_i timely; cases timely <;> rfl

private theorem joint_shape {source : State} {joint : Role → Option Bool}
    (legal : (G.arena late).Legal source joint) :
    joint = fun who => if source.actor = some who then
      some ((joint source.mover).getD false) else none := by
  funext who
  have option := (G.arena late).legalOption_of_legal legal who
  by_cases acts : source.actor = some who
  · obtain ⟨move, chosen⟩ := LegalOption.exists_eq_some_of_active
      (E := G.arena late) (joint who) option acts
    simp [acts, State.mover, chosen]
  · simpa [acts] using
      LegalOption.eq_none_of_inactive (E := G.arena late) (joint who) option acts

theorem step_parent {source target : State} {joint : Role → Option Bool}
    (legal : (G.arena late).Legal source joint)
    (reached : target ∈ ((G.arena late).step source ⟨joint, legal⟩).support) :
    source = target.parent ∧
      (joint = fun who => if target.parent.actor = some who then some target.arrow else none) ∧
      target.depth = source.depth + 1 := by
  have running : source.done = false := by simpa using legal.1
  obtain ⟨parent, arrow, depth⟩ := advance_parent running reached
  refine ⟨parent, ?_, depth⟩
  rw [joint_shape legal]
  funext who
  rw [← parent]
  by_cases acts : source.actor = some who
  · rw [arrow (by simp [acts])]
  · simp [acts]

theorem treeShaped (G : LateDrop) (late : Bool) : (G.arena late).IsTreeShaped :=
  ExecutionProtocol.isTreeShaped_of_predecessor_unique
    (fun _ _ legal reached => by simpa [State.depth] using (step_parent legal reached).2.2)
    (fun firstLegal secondLegal firstReached secondReached => by
      obtain ⟨p, j, -⟩ := step_parent firstLegal firstReached
      obtain ⟨p', j', -⟩ := step_parent secondLegal secondReached
      exact ⟨p.trans p'.symm, j.trans j'.symm⟩)

theorem state_injective (G : LateDrop) (late : Bool) :
    Function.Injective fun history : (G.arena late).History => history.state := by
  rintro ⟨state, first⟩ ⟨other, second⟩ same
  change state = other at same
  subst same
  rw [(treeShaped G late state).allEq first second]

instance : Finite (G.arena late).History := Finite.of_injective _ (state_injective G late)

theorem trace_length : ∀ {state : State} (trace : (G.arena late).Trace state),
    trace.length = state.depth
  | _, .start => rfl
  | _, .extend prior _ legal reached => by
      rw [ExecutionProtocol.Trace.length, trace_length prior, (step_parent legal reached).2.2]

theorem bounded (G : LateDrop) (late : Bool) : (G.arena late).BoundedHorizon 5 := by
  intro state trace enough
  rw [trace_length] at enough
  cases state with
  | judged | settled | quiet => rfl
  | opened _ timely => cases timely <;> simp [State.depth] at enough
  | _ => simp [State.depth] at enough

/-- Every play stops. -/
theorem terminates (G : LateDrop) (late : Bool) : (G.arena late).WellFoundedHistories :=
  (bounded G late).wellFoundedHistories

theorem view_of_member {who : Role} {info : State}
    (history : (G.model late).InformationHistory who info) : view who history.1.state = info :=
  (infoOf_eq G late who history.1.trace).symm.trans history.2

theorem antichain (G : LateDrop) (late : Bool) : (G.model late).DecisionInformationAntichain := by
  intro who site first second joint legal target reached fuel path
  have depth (history : (G.model late).InformationHistory who site.1) :
      history.1.trace.length = site.1.depth := by
    have acts : history.1.state.actor = some who := site.active (G.model late) history
    have seen := view_of_member history
    rw [trace_length]
    generalize history.1.state = state at acts seen
    generalize site.1 = info at seen
    subst seen
    cases who <;> cases state <;> first
      | rfl
      | (rename_i flag; cases flag <;> rfl)
      | exact absurd acts (by simp [State.actor])
  have longer := path.trace_length_le
  change first.1.trace.length + 1 ≤ second.1.trace.length at longer
  rw [depth, depth] at longer
  omega

/-! ## Policies -/

/-- A behavioral profile. -/
abbrev Profiles (G : LateDrop) (late : Bool) := (who : Role) → (G.model late).BehavioralPolicy who

/-- The choice closest to a wish: silence where the wish is not offered. -/
def choose (G : LateDrop) (late : Bool) (who : Role) (info : State) (wish : Bool) :
    (G.model late).Choice who info :=
  if acts : info.actor = some who then
    ⟨some (if info.offers late wish then wish else false), acts, by
      by_cases offered : info.offers late wish = true <;> simp [offered]⟩
  else ⟨none, acts⟩

theorem choose_surjective (who : Role) (info : State) :
    Function.Surjective (choose G late who info) := by
  rintro ⟨choice, legal⟩
  cases choice with
  | none => exact ⟨false, by simp [choose, show ¬ info.actor = some who from legal]⟩
  | some move => exact ⟨move, by simp [choose, legal.1, legal.2]⟩

/-- The profile in which each information state plays its own law over moves.
Distinct players move at distinct information states, so one table serves all. -/
def play (G : LateDrop) (late : Bool) (table : State → PMF Bool) : Profiles G late :=
  fun who info => (table info).map (choose G late who info)

/-- The probability that a policy chooses `true` at an information state. -/
def heads {who : Role} (policy : (G.model late).BehavioralPolicy who) (info : State) : ℝ :=
  (((policy info).map fun choice => choice.1.getD false) true).toReal

theorem heads_nonneg {who : Role} (policy : (G.model late).BehavioralPolicy who) (info : State) :
    0 ≤ heads policy info := ENNReal.toReal_nonneg

theorem heads_le_one {who : Role} (policy : (G.model late).BehavioralPolicy who) (info : State) :
    heads policy info ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)

theorem heads_play {who : Role} (table : State → PMF Bool) {info : State}
    (acts : info.actor = some who) (offered : info.offers late true = true) :
    heads (play G late table who) info = (table info true).toReal := by
  have identity : (fun choice : (G.model late).Choice who info => choice.1.getD false) ∘
      choose G late who info = id := by
    funext wish
    cases wish <;> simp [choose, acts, offered]
  rw [heads, play, PMF.map_comp, identity, PMF.map_id]

/-- In the smaller game nobody sends at the second turn. -/
theorem heads_late (policy : (G.model false).BehavioralPolicy .sender) (kind : Kind) :
    heads policy (.late kind) = 0 := by
  rw [heads, ENNReal.toReal_eq_zero_iff]
  refine .inl ((PMF.apply_eq_zero_iff _ _).mpr fun supported => ?_)
  obtain ⟨⟨choice, legal⟩, _, chosen⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  cases choice with
  | none => simp at chosen
  | some move =>
      obtain rfl : move = true := chosen
      exact Bool.false_ne_true legal.2

/-! ## Values -/

/-- The inclusion probability of a late opening. -/
def q (G : LateDrop) : ℝ := (G.inclusion true).toReal

/-- The prior probability of a type. -/
def mass (G : LateDrop) (kind : Kind) : ℝ := (G.prior kind).toReal

theorem expect_bool (law : PMF Bool) (f : Bool → ℝ) :
    expect law f = (law true).toReal * f true + (1 - (law true).toReal) * f false := by
  have total : (law true).toReal + (law false).toReal = 1 := by
    have sum := expect_constant law (1 : ℝ)
    rw [expect_eq_sum, Fintype.sum_bool] at sum
    simpa using sum
  rw [expect_eq_sum, Fintype.sum_bool, ← total]
  ring

/-- The expected value of `f` one step after a state. -/
def flow (profile : Profiles G late) (f : State → ℝ) : State → ℝ
  | .start => G.mass .low * f (.early .low) + G.mass .high * f (.early .high) +
      G.mass .loath * f (.early .loath)
  | .early kind =>
      heads (profile .sender) (.early kind) * f (.opened kind true) +
        (1 - heads (profile .sender) (.early kind)) * f (.late kind)
  | .late kind =>
      heads (profile .sender) (.late kind) *
          (G.q * f (.opened kind false) + (1 - G.q) * f (.failed kind true)) +
        (1 - heads (profile .sender) (.late kind)) * f (.failed kind false)
  | .opened kind timely =>
      heads (profile .listener) (.opened kind.committed timely) * f (.settled kind timely true) +
        (1 - heads (profile .listener) (.opened kind.committed timely)) *
          f (.settled kind timely false)
  | .failed kind sent =>
      heads (profile .insider) (.failed kind.committed false) * f (.reviewed kind sent) +
        (1 - heads (profile .insider) (.failed kind.committed false)) * f (.quiet kind sent)
  | .reviewed kind sent =>
      heads (profile .listener) (.reviewed .low false) * f (.judged kind sent true) +
        (1 - heads (profile .listener) (.reviewed .low false)) * f (.judged kind sent false)
  | state => f state

/-- One step of play from a state. -/
def kernel (profile : Profiles G late) (state : State) : PMF State :=
  ((profile state.mover (view state.mover state)).map fun choice => choice.1.getD false).bind
    (G.advance state)

theorem expect_kernel (profile : Profiles G late) (f : State → ℝ) (state : State) :
    expect (kernel profile state) f = flow profile f state := by
  rw [kernel, expect_bind_of_finite, expect_bool]
  change heads (profile state.mover) (view state.mover state) * _ +
    (1 - heads (profile state.mover) (view state.mover state)) * _ = _
  cases state with
  | start =>
      simp only [advance, flow, expect_map]
      rw [← add_mul, add_sub_cancel, one_mul, expect_eq_sum]
      have univ : (Finset.univ : Finset Kind) = {.low, .high, .loath} := rfl
      rw [univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton, ← add_assoc]
      rfl
  | late kind =>
      simp only [advance, flow, expect_map, expect_pure, expect_bool]
      rfl
  | settled | quiet | judged =>
      simp only [advance, flow, expect_pure]
      ring
  | _ => simp only [advance, flow, expect_pure]; rfl

theorem run_map_state (profile : Profiles G late) (fuel : ℕ) (history : (G.arena late).History) :
    ((G.model late).runBehavioralFrom profile fuel history).map
        ExecutionProtocol.History.state =
      (fun law => law.bind (kernel profile))^[fuel] (PMF.pure history.state) := by
  refine ExecutionProtocol.runRandomizedFor_map_state
    ((G.model late).randomizedChooser profile) (kernel profile) ?_ ?_ fuel history
  · intro state stopped
    cases state <;> simp only [State.done, Bool.false_eq_true] at stopped <;>
      exact PMF.bind_const _ _
  · intro history running
    change ((G.model late).behavioralJoint profile history.trace running).bind _ = _
    rw [(G.model late).behavioralJoint_eq_map_of_at_most_one_active profile history.trace running
      history.state.mover (fun who acts => by
        change history.state.actor = some who at acts
        simp [State.mover, acts]), PMF.bind_map, kernel, PMF.bind_map]
    calc _ = (profile history.state.mover
          ((G.model late).infoOf history.state.mover history.trace)).bind
          (fun choice => G.advance history.state (choice.1.getD false)) := by
          congr 1
          funext choice
          change G.advance history.state
            (((G.arena late).singletonJoint history.state.mover choice.1 history.state.mover).getD
              false) = _
          rw [ExecutionProtocol.singletonJoint_self]
      _ = _ := by
          rw [show (G.model late).infoOf history.state.mover history.trace =
            view history.state.mover history.state from infoOf_eq G late _ history.trace]
          rfl

/-- The expected final payoff of play from a state. -/
def value (profile : Profiles G late) (payoff : State → ℝ) : State → ℝ :=
  (flow profile)^[5] payoff

theorem expect_iterate (profile : Profiles G late) (payoff : State → ℝ) (fuel : ℕ)
    (law : PMF State) :
    expect ((fun law => law.bind (kernel profile))^[fuel] law) payoff =
      expect law ((flow profile)^[fuel] payoff) := by
  induction fuel generalizing law with
  | zero => rfl
  | succ fuel ih =>
      rw [Function.iterate_succ_apply, ih, expect_bind_of_finite, Function.iterate_succ_apply']
      simp only [expect_kernel]

theorem expect_terminal (profile : Profiles G late) (payoff : State → ℝ)
    (history : (G.arena late).History) :
    expect ((G.model late).runBehavioralTerminalFrom (terminates G late) profile history)
      (fun final => payoff final.state) = value profile payoff history.state := by
  rw [(G.model late).runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ (bounded G late)]
  have moved := expect_map ExecutionProtocol.History.state
    ((G.model late).runBehavioralFrom profile 5 history) payoff
  rw [run_map_state, expect_iterate, expect_pure] at moved
  exact moved.symm

/-! ## Payoffs and beliefs -/

/-- The payoffs of a state. Only final states pay. -/
def pay : Role → State → ℝ
  | .sender, .settled .loath _ _ => -1
  | .sender, .settled _ _ guess => if guess then 3 else 1
  | .insider, .quiet kind _ => if kind = .loath then 1 else 0
  | .insider, .judged kind _ punish => if kind = .loath then (if punish then 0 else 2) else 1
  | .listener, .settled kind _ guess =>
      if guess then (if kind = .high then 1 else 0) else 2 / 3
  | .listener, .judged kind _ punish =>
      if punish then (if kind = .high then 1 else 0) else 3 / 4
  | _, _ => 0

/-- Sequential equilibrium of either game. -/
def IsEquilibrium (assessment : (G.model late).BehavioralAssessment) : Prop :=
  assessment.IsSequentialEquilibrium (antichain G late) (terminates G late)
    fun who history => pay who history.state

/-- The belief at an information set, as a law over states. -/
def posterior (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who) : PMF State :=
  (assessment.belief who site).map fun history => history.1.state

/-- The probability a belief gives to a state. -/
def weight (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who) (state : State) : ℝ :=
  (posterior assessment site state).toReal

theorem weight_nonneg (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who) (state : State) :
    0 ≤ weight assessment site state := ENNReal.toReal_nonneg

theorem weight_history (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who)
    (history : (G.model late).InformationHistory who site.1) :
    weight assessment site history.1.state = (assessment.belief who site history).toReal := by
  have injective : Function.Injective
      fun history : (G.model late).InformationHistory who site.1 => history.1.state :=
    fun _ _ same => Subtype.ext (state_injective G late same)
  exact congrArg ENNReal.toReal (pmf_map_apply_of_injective _ injective history)

theorem posterior_support (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who) {state : State}
    (supported : state ∈ (posterior assessment site).support) :
    ∃ history : (G.arena late).History, history.state = state ∧ view who state = site.1 := by
  obtain ⟨history, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact ⟨history.1, rfl, view_of_member history⟩

/-- Rationality at an information set compares belief averages of values. -/
theorem rational_iff (assessment : (G.model late).BehavioralAssessment) {who : Role}
    (site : (G.model late).InformationSite who) :
    assessment.IsSequentiallyRationalAt site (assessment.continuationContext (terminates G late)
        site fun history => pay who history.state) ↔
      ∀ alternative : (G.model late).BehavioralPolicy who,
        expect (posterior assessment site) (value (Profile.update
            (sig := (G.model late).behavioralSignature) assessment.strategy who alternative)
              (pay who)) ≤
          expect (posterior assessment site) (value assessment.strategy (pay who)) := by
  have values (alternative : (G.model late).BehavioralPolicy who) :
      (assessment.continuationContext (terminates G late) site
          fun history => pay who history.state).value alternative =
        expect (posterior assessment site) (value (Profile.update
          (sig := (G.model late).behavioralSignature) assessment.strategy who alternative)
            (pay who)) := by
    rw [InformationModel.BehavioralAssessment.continuationContext_value, expect_bind_of_finite,
      posterior, expect_map]
    congr 1
    funext history
    exact expect_terminal _ _ _
  refine (Context.isLocallyOptimal_iff_of_integrable (payoffIntegrable_of_finite _ _)
    fun _ _ => payoffIntegrable_of_finite _ _).trans ?_
  simp only [values, Profile.update_eq_self, Set.mem_univ, forall_true_left]

/-! ## Reach probabilities -/

/-- The probability of the path to a success. -/
def pathOpened (profile : Profiles G late) (kind : Kind) (timely : Bool) : ℝ :=
  if timely then G.mass kind * heads (profile .sender) (.early kind)
  else G.mass kind * (1 - heads (profile .sender) (.early kind)) *
    (heads (profile .sender) (.late kind) * G.q)

/-- The probability of the path to a failure. -/
def pathFailed (profile : Profiles G late) (kind : Kind) (sent : Bool) : ℝ :=
  G.mass kind * (1 - heads (profile .sender) (.early kind)) *
    (if sent then heads (profile .sender) (.late kind) * (1 - G.q)
      else 1 - heads (profile .sender) (.late kind))

/-- The probability of the path to a state. -/
def path (profile : Profiles G late) : State → ℝ
  | .start => 1
  | .early kind => G.mass kind
  | .late kind => G.mass kind * (1 - heads (profile .sender) (.early kind))
  | .opened kind timely => pathOpened profile kind timely
  | .failed kind sent => pathFailed profile kind sent
  | .settled kind timely guess => pathOpened profile kind timely *
      (if guess then heads (profile .listener) (.opened kind.committed timely)
        else 1 - heads (profile .listener) (.opened kind.committed timely))
  | .quiet kind sent => pathFailed profile kind sent *
      (1 - heads (profile .insider) (.failed kind.committed false))
  | .reviewed kind sent => pathFailed profile kind sent *
      heads (profile .insider) (.failed kind.committed false)
  | .judged kind sent punish => pathFailed profile kind sent *
      heads (profile .insider) (.failed kind.committed false) *
      (if punish then heads (profile .listener) (.reviewed .low false)
        else 1 - heads (profile .listener) (.reviewed .low false))

theorem kernel_parent (profile : Profiles G late) (target : State) (entered : target ≠ .start) :
    path profile target.parent * (kernel profile target.parent target).toReal =
      path profile target := by
  have mass := expect_ite_eq (kernel profile target.parent) target 1
  rw [mul_one, expect_kernel] at mass
  rw [← mass]
  cases target with
  | start => exact (entered rfl).elim
  | early kind => cases kind <;> simp [State.parent, flow, path]
  | opened kind timely => cases timely <;> simp [State.parent, flow, path, pathOpened]
  | failed kind sent => cases sent <;> simp [State.parent, flow, path, pathFailed]
  | settled kind timely guess => cases guess <;> simp [State.parent, flow, path]
  | judged kind sent punish => cases punish <;> simp [State.parent, flow, path]
  | _ => simp [State.parent, flow, path]

theorem reachWeight (profile : Profiles G late) : ∀ {state : State}
    (trace : (G.arena late).Trace state),
    ((G.model late).historyReachWeight profile ⟨state, trace⟩).toReal = path profile state
  | _, .start => by
      have one := (G.model late).historyReachWeight_initHistory profile
      change (G.model late).historyReachWeight profile ⟨_, .start⟩ = 1 at one
      rw [one]
      simp [path]
  | target, .extend (source := source) prior joint legal reached => by
      have earlier := reachWeight profile prior
      obtain ⟨parent, -, depth⟩ := step_parent legal reached
      have positive : 0 < (⟨target, prior.extend joint legal reached⟩ :
          (G.arena late).History).trace.length := Nat.succ_pos _
      rw [(G.model late).historyReachWeight_eq_prior_mul profile _ positive, ENNReal.toReal_mul]
      change ((G.model late).historyReachWeight profile ⟨source, prior⟩).toReal *
        ((G.model late).runBehavioralFrom profile 1 ⟨source, prior⟩ _).toReal = _
      rw [earlier, ← pmf_map_apply_of_injective _ (state_injective G late)]
      change path profile source * ((PMF.map ExecutionProtocol.History.state
        ((G.model late).runBehavioralFrom profile 1 ⟨source, prior⟩)) target).toReal = _
      rw [run_map_state, Function.iterate_one, PMF.pure_bind]
      change path profile source * (kernel profile source target).toReal = _
      rw [parent]
      exact kernel_parent profile target (by rintro rfl; simp [State.depth] at depth)

/-- Bayes' rule in cross-multiplied form. -/
theorem bayes_cross (assessment : (G.model late).BehavioralAssessment)
    (mixed : assessment.IsFullyMixed)
    (bayes : InformationModel.BehavioralAssessment.IsBayesConsistent _ assessment
      (antichain G late))
    {who : Role} (site : (G.model late).InformationSite who)
    (first second : (G.model late).InformationHistory who site.1) :
    weight assessment site first.1.state * path assessment.strategy second.1.state =
      weight assessment site second.1.state * path assessment.strategy first.1.state := by
  have positive := (G.model late).informationMass_pos_of_fullSupport assessment.strategy mixed
    who site
  rw [weight_history, weight_history, bayes who site positive, bayes who site positive,
    ← reachWeight assessment.strategy first.1.trace,
    ← reachWeight assessment.strategy second.1.trace, ENNReal.toReal_div, ENNReal.toReal_div]
  ring

/-! ## Reachable states -/

/-- Some history of the game ends in this state. -/
def Reached (G : LateDrop) (late : Bool) (state : State) : Prop :=
  ∃ history : (G.arena late).History, history.state = state

theorem Reached.step {source target : State} (reached : Reached G late source) (move : Bool)
    (running : source.done = false) (offered : source.offers late move = true)
    (possible : target ∈ (G.advance source (if source.actor = none then false else move)).support) :
    Reached G late target := by
  obtain ⟨history, rfl⟩ := reached
  let joint : Role → Option Bool := fun who =>
    if history.state.actor = some who then some move else none
  have legal : (G.arena late).Legal history.state joint := by
    refine ⟨by simp [running], fun who => ?_⟩
    by_cases acts : history.state.actor = some who <;> simp [joint, acts, offered]
  refine ⟨history.extend legal (target := target) ?_, rfl⟩
  change target ∈ (G.advance history.state ((joint history.state.mover).getD false)).support
  convert possible using 3
  cases acts : history.state.actor <;> simp [joint, State.mover, acts]

/-- The information set of a reached decision state. -/
def siteAt {who : Role} {state : State} (reached : Reached G late state)
    (acts : state.actor = some who) : (G.model late).InformationSite who :=
  ⟨view who state, by
    obtain ⟨history, same⟩ := reached
    refine ⟨⟨history, by rw [infoOf_eq, same]⟩, ?_, false, ?_⟩
    · rw [same]
      cases state <;> simp_all [State.actor, State.done]
    · exact ⟨(actor_view who state).mpr acts, State.offers_false _ _⟩⟩

theorem exists_member {who : Role} (site : (G.model late).InformationSite who) {state : State}
    (reached : Reached G late state) (seen : view who state = site.1) :
    ∃ history : (G.model late).InformationHistory who site.1, history.1.state = state := by
  obtain ⟨history, rfl⟩ := reached
  exact ⟨⟨history, by rw [infoOf_eq, seen]⟩, rfl⟩

end LateDrop

end Vegas
