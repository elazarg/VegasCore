module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.RecordForm.Game
public import Vegas.Game.RecordGame.Equilibrium
public import GameTheoryExtensions.Analysis.Protocol.Padding

@[expose] public section

/-! # A protocol in record form and its record game have the same results

Each play of the protocol is one state of the record game. The two games differ in the moves
of the additional player, which are forced. So they have the same laws of final states in
sequential equilibrium (`Vegas.RecordForm.results_eq`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

namespace RecordForm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : ExecutionProtocol ι} [Finite E.History]
  {M : InformationModel E} (R : RecordForm M)

/-! ## Plays as states of the record game -/

/-- The state of the record game after a play. -/
def state (h : E.History) : R.game.State := (R.node h, R.note h)

theorem state_injective : Function.Injective R.state := fun first second same =>
  R.unique first.trace second.trace (R.node_eq.mp (congrArg Prod.fst same)) fun i =>
    R.note_eq.mp (congrFun (congrArg Prod.snd same) (some i))

variable {R}

theorem leaf_iff {h : E.History} : R.game.Leaf (R.node h) ↔ E.terminal h.state :=
  not_iff_not.mp (RecordGame.running_iff.trans has_child_iff)

theorem menu_eq (h : E.History) :
    R.game.menu (R.node h) (R.note h (R.mover (R.node h))) = R.offers h (R.mover (R.node h)) :=
  (offers_same (node_pick _ _).symm kept_pick).symm

theorem move_eq {h : E.History} (running : ¬ E.terminal h.state) {choice : R.Move}
    (offered : choice ∈ R.offers h (R.mover (R.node h))) :
    R.game.move (R.node h) (R.note h (R.mover (R.node h))) choice =
      R.result h (R.mover (R.node h)) choice :=
  (result_same running (node_pick _ _).symm kept_pick offered).symm

/-- A move of the record game gives the state after the longer play. -/
theorem next_eq {h later : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) (member : later ∈ (h.follow joint).support) :
    R.game.next (R.state h) (R.node later, R.note later (R.mover (R.node h))) = R.state later := by
  obtain ⟨target, reached, rfl⟩ := (History.mem_follow_support legal).mp member
  refine Prod.ext rfl (funext fun who => ?_)
  by_cases acts : who = R.mover (R.node h)
  · subst acts
    exact Function.update_self ..
  · refine (Function.update_of_ne acts _ _).trans ?_
    cases who with
    | none => rfl
    | some i =>
        exact R.note_eq.mpr (R.other legal reached fun moves =>
          acts (R.mover_eq_some.mpr moves).symm).symm

theorem offered_of_legal {h : E.History} {joint : Option ι → Option R.Move}
    (legal : R.game.arena.Legal (R.state h) joint) :
    (joint (R.mover (R.node h))).getD default ∈ R.offers h (R.mover (R.node h)) := by
  have option := R.game.arena.legalOption_of_legal legal (R.mover (R.node h))
  obtain ⟨choice, chosen⟩ := option.exists_eq_some_of_active _ ⟨legal.1, rfl⟩
  rw [chosen] at option ⊢
  exact menu_eq h ▸ option.2

/-- The joint action of the protocol in a step of the record game. -/
theorem legal_of_legal {h : E.History} {joint : Option ι → Option R.Move}
    (legal : R.game.arena.Legal (R.state h) joint) :
    E.Legal h.state
      (R.plan h (R.mover (R.node h)) ((joint (R.mover (R.node h))).getD default)) :=
  legal_plan (mt leaf_iff.mpr legal.1) (offered_of_legal legal)

/-- A step of the record game is a step of the protocol. -/
theorem step_eq {h : E.History} {joint : Option ι → Option R.Move}
    (legal : R.game.arena.Legal (R.state h) joint) :
    R.game.arena.step (R.state h) ⟨joint, legal⟩ = (h.follow
      (R.plan h (R.mover (R.node h)) ((joint (R.mover (R.node h))).getD default))).map R.state := by
  refine (congrArg (PMF.map _)
    (move_eq (mt leaf_iff.mpr legal.1) (offered_of_legal legal))).trans ?_
  rw [result, PMF.map_comp]
  exact map_congr_on_support _ fun later member => next_eq (legal_of_legal legal) member

/-- Every state of the record game comes from a play. -/
theorem exists_play : ∀ {state : R.game.State} (_ : R.game.arena.Trace state),
    ∃ h, R.state h = state
  | _, .start => ⟨E.initHistory, rfl⟩
  | _, .extend prior _ legal reached => by
      obtain ⟨h, rfl⟩ := exists_play prior
      rw [step_eq legal] at reached
      obtain ⟨later, -, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      exact ⟨later, same⟩

variable (R) in
open Classical in
/-- The state of the protocol at a state of the record game. -/
def read (state : R.game.State) : E.State :=
  if found : ∃ h, R.state h = state then found.choose.state else E.init

theorem read_state (h : E.History) : R.read (R.state h) = h.state := by
  have found : ∃ h', R.state h' = R.state h := ⟨h, rfl⟩
  exact (dite_eq_left found).trans (congrArg _ (R.state_injective found.choose_spec))

/-! ## The two games -/

variable (R) in
/-- The record game read as the protocol. -/
@[reducible] def reading : M.Reading R.game.model where
  seat := some
  read := R.read
  translate := R.move
  origin := E.initHistory

theorem acts_iff {h : E.History} {i : ι} :
    R.game.Acts (some i) (R.node h) ↔ E.active h.state i :=
  ⟨fun acts => R.mover_eq_some.mp acts.2, fun acts =>
    ⟨mt leaf_iff.mp (R.active_running h acts), R.mover_eq_some.mpr acts⟩⟩

theorem matches_ {h : E.History} (running : ¬ E.terminal h.state) :
    R.reading.Matches (R.state h) where
  running := by
    change ¬ E.terminal (R.read (R.state h))
    rwa [read_state]
  decides i acts := by
    change E.active (R.read (R.state h)) i at acts
    change _ ∧ Set.BijOn (R.move i) (E.available (R.read (R.state h)) i)
      (R.game.menu (R.node h) (R.note h (some i)))
    rw [read_state] at acts ⊢
    have menu := menu_eq (R := R) h
    rw [R.mover_eq_some.mpr acts] at menu
    exact ⟨acts_iff.mpr acts, menu ▸ (R.move_injOn h acts).bijOn_image⟩
  forced j acts := by
    cases j with
    | some i =>
        refine .inl ⟨i, rfl, ?_⟩
        change E.active (R.read (R.state h)) i
        rw [read_state]
        exact acts_iff.mp acts
    | none =>
        refine .inr ?_
        have menu := menu_eq (R := R) h
        rw [show R.mover (R.node h) = none from acts.2] at menu
        change (R.game.menu (R.node h) (R.note h none)).Subsingleton
        rw [menu]
        exact Set.subsingleton_singleton
  step joint joint' corresponds := by
    have same (state : E.State) (here : h.state = state)
        (joint : {joint : ∀ i, Option (E.Action i) // E.Legal state joint})
        (corresponds : ∀ i action, joint.1 i = some action →
          joint'.1 (some i) = some (R.move i action)) :
        (R.game.arena.step (R.state h) joint').map R.read = E.step state joint := by
      subst here
      rw [step_eq joint'.2, plan_corresponds joint.2 corresponds, PMF.map_comp,
        ← h.follow_map_state joint.2]
      exact congrArg (PMF.map · _) (funext read_state)
    exact same _ (read_state h).symm joint corresponds
  faithful joint' := by
    rw [step_eq joint'.2]
    intro first reached second reached' same
    obtain ⟨later, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    obtain ⟨later', -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
    change R.read (R.state later) = R.read (R.state later') at same
    rw [read_state, read_state] at same
    exact congrArg R.state (R.tree same)

theorem pads [E.FiniteMovers] : R.reading.Pads where
  seat_injective := Option.some_injective _
  tree := R.tree
  tree' := R.game.state_injective
  alone history _ _ := R.alone history
  alone' _ _ _ first second := first.2.symm.trans second.2
  active_running history _ := R.active_running history
  active_running' _ _ acts := acts.1
  origin_state := (read_state E.initHistory).symm
  origin_certain profile := M.historyReachWeight_initHistory profile
  origin_first history _ _ := ⟨_, E.reachesWithin_from_init history⟩
  terminal history stopped := by
    obtain ⟨h, same⟩ := exists_play history.trace
    change R.game.Leaf history.state.1 at stopped
    change E.terminal (R.read history.state)
    rw [← same] at stopped ⊢
    exact (read_state h).symm ▸ leaf_iff.mp stopped
  cases history running := by
    obtain ⟨h, same⟩ := exists_play history.trace
    change ¬ R.game.Leaf history.state.1 at running
    rw [← same] at running ⊢
    exact .inr (matches_ (mt leaf_iff.mpr running))
  same_info i first second k k' decides here there := by
    obtain ⟨h, same⟩ := exists_play first.trace
    obtain ⟨h', same'⟩ := exists_play second.trace
    change k.state = R.read first.state at here
    change k'.state = R.read second.state at there
    have acts : E.active (R.read first.state) i := decides.2
    rw [← same, read_state] at here acts
    rw [← same', read_state] at there
    obtain rfl := R.tree here
    obtain rfl := R.tree there
    change (R.game.model.infoOf (some i) second.trace =
      R.game.model.infoOf (some i) first.trace) ↔ _
    rw [show R.game.model.infoOf (some i) second.trace = _ from R.game.infoOf_eq _ second.trace,
      show R.game.model.infoOf (some i) first.trace = _ from R.game.infoOf_eq _ first.trace,
      ← same, ← same', R.info_iff]
    refine Prod.ext_iff.trans ((and_congr R.node_eq R.note_eq).trans ?_)
    refine ⟨fun seen => ⟨?_, seen⟩, And.right⟩
    have acts' := R.active_shown seen.1.symm acts
    refine ⟨matches_ (R.active_running k' acts'), ?_⟩
    change E.active (R.read (R.state k')) i
    rwa [read_state]

variable (R) in
/-- **A protocol in record form and its record game have the same results,** if they pay the
same. The states of the record game are read as states of the protocol. -/
theorem results_eq [E.FiniteMovers] [Nonempty ((i : ι) → M.BehavioralPolicy i)]
    (certificate : E.WellFoundedHistories) (recalls : M.DecisionRecall)
    {payoff : ι → E.State → ℝ} {payoff' : Option ι → R.game.State → ℝ}
    (pays : ∀ (h : E.History) i, E.terminal h.state →
      payoff' (some i) (R.state h) = payoff i h.state) :
    PMF.map R.read '' R.game.Results payoff' =
      {law | ∃ assessment : M.BehavioralAssessment, assessment.IsSequentialEquilibrium
        recalls.decisionInformationAntichain certificate
        (fun who history => payoff who history.state) ∧
          (M.runBehavioralTerminalFrom certificate assessment.strategy E.initHistory).map
            History.state = law} := by
  have : Finite R.game.arena.History := Finite.of_injective _ R.game.state_injective
  have : Nonempty R.game.Profiles := by
    obtain ⟨_, assessment, _⟩ := R.game.results_nonempty payoff'
    exact ⟨assessment.strategy⟩
  refine Eq.trans ?_ (pads.results_eq (R := R.reading)
    (payoff := fun who history => payoff who history.state)
    (payoff' := fun who history => payoff' who history.state)
    R.game.terminates certificate recalls R.game.decisionRecall
    fun who history k stopped here => ?_)
  · ext law
    constructor
    · rintro ⟨_, ⟨assessment, equilibrium, rfl⟩, rfl⟩
      exact ⟨assessment, equilibrium, (PMF.map_comp _ _ _).symm⟩
    · rintro ⟨assessment, equilibrium, rfl⟩
      exact ⟨_, ⟨assessment, equilibrium, rfl⟩, PMF.map_comp _ _ _⟩
  · obtain ⟨h, same⟩ := exists_play history.trace
    change k.state = R.read history.state at here
    change R.game.Leaf history.state.1 at stopped
    rw [← same] at here stopped ⊢
    rw [here, read_state]
    exact pays h who (leaf_iff.mp stopped)

end RecordForm

end Vegas
