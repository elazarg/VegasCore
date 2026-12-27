module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Trace.RoundReachability
public import Interaction.Equilibrium.Subgames
public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialSubgamePerfection
public import Vegas.Examples.WaitingGame.Deviations
public import Vegas.Examples.WaitingGame.Subgame

@[expose] public section

/-! # Every equilibrium of the ledger disqualifies a player

If the reward is larger than the loss, then in every subgame-perfect equilibrium of the ledger
nobody publishes before the last block, and so some player is disqualified, with probability one
(`Vegas.Examples.WaitingGame.perfect_disqualifies`). In particular this holds in every sequential
equilibrium (`Vegas.Examples.WaitingGame.equilibrium_disqualifies`), and there is one
(`Vegas.Examples.WaitingGame.equilibrium_exists`). The observation rule of the network and the
deposits do not matter.
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks} {loss reward : ℝ} {deposit : Player → ℝ}

variable (leaks) in
/-- The execution before the first command. -/
abbrev begin_ : (app leaks).Execution :=
  ReactiveApplication.Execution.initial (app leaks) opened

/-- A policy keeps to the menu of a player. -/
abbrev Admitted (who : Player) (policy : (app leaks).Policy) : Prop :=
  (menu leaks).Admissible (initial leaks) horizon (builder leaks) who policy

/-- No player can gain by a deviation after the given execution. -/
def Best (loss reward : ℝ) (deposit : Player → ℝ) (players : Player → (app leaks).Policy)
    (count : ℕ) (e : (app leaks).Execution) : Prop :=
  ∀ who policy, Admitted who policy →
    value loss reward deposit (Function.update players who policy) count e who ≤
      value loss reward deposit players count e who

theorem openFrom_admitted (who : Player) (t : ℕ) :
    Admitted who (openFrom (leaks := leaks) who t) := by
  intro control _ _ action supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  split
  · refine (ReactiveApplication.ResponseMenu.fromSubmissions_mem ..).mpr
      ((MessageBounds.submissions_mem ..).mpr ?_)
    have covered : (⟨.bool, true⟩ : Raw simpleExpr) ∈ bounds.values :=
      Finset.mem_image.mpr ⟨true, Finset.mem_univ _, rfl⟩
    exact ⟨⟨⟨trivial, covered⟩, trivial⟩, trivial, covered⟩
  · exact (ReactiveApplication.ResponseMenu.fromSubmissions_mem ..).mpr trivial

theorem answer_admitted {who : Player} (t : ℕ) {policy : (app leaks).Policy}
    (admitted : Admitted who policy) : Admitted who (answer who t policy) := by
  intro control trace acts action supported
  unfold answer at supported
  split at supported
  · exact openFrom_admitted who t control trace acts action supported
  · exact admitted control trace acts action supported

theorem update_admitted {players : Player → (app leaks).Policy}
    (admitted : ∀ who, Admitted who (players who)) {who : Player} {policy : (app leaks).Policy}
    (new : Admitted who policy) (p : Player) :
    Admitted p (Function.update players who policy p) := by
  by_cases same : p = who
  · subst same
    rwa [Function.update_self]
  · rw [Function.update_of_ne same]
    exact admitted p

/-- What the players can reach by admissible policies is a legal history. -/
theorem legal_of_run {players : Player → (app leaks).Policy}
    (admitted : ∀ who, Admitted who (players who)) {count : ℕ} {e : (app leaks).Execution}
    (trace : (tree leaks).Trace (some ⟨count, none, e⟩)) (f : (app leaks).Execution)
    (reached : f ∈ (run players count e).support) : Legal f :=
  ((menu leaks).trace_runRounds_of_admissible (initial leaks) horizon (builder leaks) players
    admitted 0 count e f (by rwa [Nat.zero_add]) reached).map fun trace =>
      (menu leaks).toRawTrace _ _ _ trace

/-- A player that has not sent anything can still play `openFrom`. -/
theorem clean_of_empty {remaining t : ℕ} {e : (app leaks).Execution} {who : Player}
    (schedule : OnSchedule ⟨remaining, none, e⟩) (recorded : e.InputRecall (app leaks))
    (empty : e.network.inputs = []) (short : (e.logs who).length ≤ t) :
    Clean who t ⟨remaining, none, e⟩ := by
  have untried : Untried e who := fun message member => by
    rw [empty] at member
    cases member
  refine ⟨schedule, recorded, fun message member => ?_, fun tried => (tried untried).elim,
    fun long => absurd short (not_le.mpr long), fun _ => untried⟩
  change message ∈ e.network.inputs at member
  rw [empty] at member
  cases member

theorem silence_schedule : OnSchedule ⟨10, none, silence leaks⟩ :=
  (history_facts (silentHistory leaks) rfl).1

theorem silence_recorded : (silence leaks).InputRecall (app leaks) :=
  (app leaks).history_inputRecall (initial leaks) horizon (builder leaks)
    ((menu leaks).toRawTrace _ _ _ (silentHistory leaks).trace)

theorem silence_quiet : Quiet alice ⟨10, none, silence leaks⟩ :=
  ⟨silence_schedule, le_refl 2, fun _ => ⟨rfl, fun _ member => by cases member⟩, fun _ => rfl⟩

theorem silence_late (who : Player) : Late who ⟨10, none, silence leaks⟩ :=
  ⟨clean_of_empty silence_schedule silence_recorded rfl (by
    cases who
    · exact le_refl 1
    · exact Nat.zero_le 1), fun _ => by
    cases who <;> rfl⟩

/-- Alice has no turn in the three rounds after its silence. -/
theorem run_silence (players : Player → (app leaks).Policy) (policy : (app leaks).Policy) :
    run (Function.update players alice policy) 3 (silence leaks) =
      run players 3 (silence leaks) := by
  conv_rhs => rw [← Function.update_eq_self alice players]
  refine run_update (quiet alice) players alice _ _ 7 3 _ silence_quiet
    fun left e enough holds => ?_
  exfalso
  have budget : left + e.environmentRecall.length = 11 := holds.schedule.budget
  rcases (show Acts alice e.environmentRecall.length from holds.schedule.acts alice rfl) with
    place | place
  · cases (holds.before (show e.environmentRecall.length < 2 by omega)).1
  · omega

/-- Bob has no turn in the first two rounds. -/
theorem run_begin (players : Player → (app leaks).Policy) (policy : (app leaks).Policy) :
    run (Function.update players bob policy) 2 (begin_ leaks) = run players 2 (begin_ leaks) := by
  conv_rhs => rw [← Function.update_eq_self bob players]
  refine run_update onSchedule players bob _ _ 9 2 _ onSchedule_start fun left e enough holds => ?_
  exfalso
  have budget : left + e.environmentRecall.length = 11 := holds.budget
  rcases (show Acts bob e.environmentRecall.length from holds.acts bob rfl) with place | place <;>
    omega

/-- A silent client of Alice leads to the execution after its silence. -/
theorem silent_first (players : Player → (app leaks).Policy) (policy : (app leaks).Policy)
    (silent : ∀ view, policy [] view = PMF.pure ⟨none⟩) (middle : (app leaks).Execution)
    (reached : middle ∈ (run (Function.update players alice policy) 1 (begin_ leaks)).support) :
    middle = silence leaks := by
  obtain ⟨_, moved, same⟩ := (PMF.mem_support_bind_iff ..).mp reached
  cases (PMF.mem_support_pure_iff _ _).mp same
  obtain ⟨cmd, chosen, dispatched⟩ := (PMF.mem_support_bind_iff ..).mp moved
  obtain ⟨next, stepped, resumed⟩ := (PMF.mem_support_bind_iff ..).mp dispatched
  obtain ⟨rfl, rfl⟩ := first_step chosen stepped
  obtain ⟨action, played, rfl⟩ := (PMF.mem_support_map_iff ..).mp resumed
  rw [Function.update_self] at played
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp
    ((silent ((asked leaks).observe (app leaks) alice)) ▸ played)
  rfl

section
variable {players : Player → (app leaks).Policy} (admitted : ∀ who, Admitted who (players who))
  (positive : 0 < loss) (ordered : loss < reward) (fair : ∀ who, 0 ≤ deposit who)

include admitted positive fair

/-- After its silence, Alice answers an early publication of Bob, so it brings Bob at most zero. -/
theorem alice_answers (best : Best loss reward deposit players 10 (silence leaks)) :
    ∀ middle ∈ (run players 3 (silence leaks)).support, Published middle bob →
      ∀ f ∈ (run players 7 middle).support,
        payoff leaks loss reward deposit ((app leaks).finished f) bob ≤ 0 := by
  have new := answer_admitted 1 (admitted alice)
  refine answer_forces (reward := reward) (who := alice) (t := 1) (before := 3) (after := 7)
    positive fair players le_rfl silence_schedule (run_silence players _) (fun middle reached => ?_)
    (fun middle reached nobody => ?_) (by decide)
    (legal_of_run (update_admitted admitted new) (silentHistory leaks).trace) (best alice _ new)
  · rw [← run_silence players (openFrom alice 1)] at reached
    exact (clean alice 1).runRounds _ (playsOpenFrom (Function.update_self ..)) 7 3 _ middle
      (silence_late alice).clean reached
  · have schedule : OnSchedule ⟨7, none, middle⟩ := support_position silence_schedule reached
    have budget : 7 + middle.environmentRecall.length = 11 := schedule.budget
    exact quiet_of_unpublished schedule (show 4 ≤ _ by omega) (by omega) nobody

include ordered

/-- After Alice's silence nobody publishes before the last block. -/
theorem nobody_after_silence (best : Best loss reward deposit players 10 (silence leaks)) :
    ∀ middle ∈ (run players 3 (silence leaks)).support, ∀ p, Quiet p ⟨7, none, middle⟩ := by
  have new := openFrom_admitted (leaks := leaks) bob 1
  refine waiting_forces (deposit := deposit) ordered players (who := bob) (before := 3)
    (after := 7) (by decide) silence_schedule positive fair ?_ fun middle reached somebody => ?_
  · refine (value_late (count := 6) (Function.update_self ..) (silence_late bob) silence_quiet
      (legal_of_run (update_admitted admitted new) (silentHistory leaks).trace)).ge.trans
        (best bob _ new)
  · obtain ⟨_ | _, published⟩ := somebody
    · have still := (quiet alice).runRounds players (fun _ _ _ _ => trivial) 7 3 _ middle
        silence_quiet reached
      have budget : 7 + middle.environmentRecall.length = 11 := still.schedule.budget
      obtain ⟨_, known⟩ := published
      cases (still.none (show middle.environmentRecall.length ≤ 7 by omega)).symm.trans known
    · exact alice_answers admitted positive fair best middle reached published

omit ordered

/-- Bob answers an early publication of Alice, so it brings Alice at most zero. -/
theorem bob_answers (best : Best loss reward deposit players 11 (begin_ leaks)) :
    ∀ middle ∈ (run players 2 (begin_ leaks)).support, Published middle alice →
      ∀ f ∈ (run players 9 middle).support,
        payoff leaks loss reward deposit ((app leaks).finished f) alice ≤ 0 := by
  have new := answer_admitted 0 (admitted bob)
  refine answer_forces (reward := reward) (who := bob) (t := 0) (before := 2) (after := 9)
    positive fair players (by decide) onSchedule_start (run_begin players _)
    (fun middle reached => ?_) (fun middle reached nobody => ?_) (by decide)
    (legal_of_run (update_admitted admitted new) (drawnHistory leaks).trace) (best bob _ new)
  · rw [← run_begin players (openFrom bob 0)] at reached
    exact (clean bob 0).runRounds _ (playsOpenFrom (Function.update_self ..)) 9 2 _ middle
      (clean_of_empty onSchedule_start ((app leaks).initial_inputRecall _) rfl le_rfl) reached
  · have schedule : OnSchedule ⟨9, none, middle⟩ := support_position onSchedule_start reached
    have budget : 9 + middle.environmentRecall.length = 11 := schedule.budget
    exact quiet_of_unpublished schedule (show 2 ≤ _ by omega) (by omega) nobody

include ordered

/-- **Nobody publishes before the last block.** -/
theorem nobody_early (best : Best loss reward deposit players 11 (begin_ leaks))
    (later : Best loss reward deposit players 10 (silence leaks)) :
    ∀ middle ∈ (run players 4 (begin_ leaks)).support, ∀ p, Quiet p ⟨7, none, middle⟩ := by
  have new := openFrom_admitted (leaks := leaks) alice 1
  let waits := Function.update players alice (openFrom alice 1)
  have allowed := update_admitted admitted new
  have gain : value loss reward deposit waits (1 + (3 + 7)) (begin_ leaks) alice =
      lateValue loss reward := by
    rw [value_add]
    refine (expect_congr_on_support (g := fun _ => lateValue loss reward)
      fun middle reached => ?_).trans (expect_constant _ _)
    rw [silent_first players _ (fun _ => congrArg PMF.pure
      (ite_eq_right fun long => Nat.not_succ_le_zero 0 long.1)) middle reached, value_add]
    refine (expect_congr_on_support (g := fun _ => lateValue loss reward)
      fun middle reached => ?_).trans (expect_constant _ _)
    have own := (late alice).runRounds waits (playsOpenFrom (Function.update_self ..)) 7 3 _
      middle (silence_late alice) reached
    have other : middle ∈ (run players 3 (silence leaks)).support := by
      rwa [← run_silence players (openFrom alice 1)]
    refine value_late (count := 3) (Function.update_self ..) own
      (nobody_after_silence admitted positive ordered fair later middle other bob)
      fun f continued => legal_of_run (players := waits) (count := 3 + 7) allowed
        (silentHistory leaks).trace f ?_
    unfold run
    rw [ReactiveApplication.runRounds_add]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨middle, reached, continued⟩
  refine waiting_forces (deposit := deposit) ordered players (who := alice) (before := 4)
    (after := 7) (by decide) onSchedule_start positive fair (gain.ge.trans (best alice _ new))
    fun middle reached somebody f continued => ?_
  have schedule : OnSchedule ⟨7, none, middle⟩ := support_position onSchedule_start reached
  obtain ⟨_ | _, published⟩ := somebody
  · change middle ∈ ((app leaks).runRounds (builder leaks) players (2 + 2) _).support at reached
    rw [ReactiveApplication.runRounds_add] at reached
    obtain ⟨first_, moved, rest⟩ := (PMF.mem_support_bind_iff ..).mp reached
    have before : OnSchedule ⟨9, none, first_⟩ := support_position onSchedule_start moved
    have budget : 9 + first_.environmentRecall.length = 11 := before.budget
    by_cases early : Published first_ alice
    · refine bob_answers admitted positive fair best first_ moved early f ?_
      change f ∈ ((app leaks).runRounds (builder leaks) players (2 + 7) _).support
      rw [ReactiveApplication.runRounds_add]
      exact (PMF.mem_support_bind_iff ..).mpr ⟨middle, rest, continued⟩
    · have still := (quiet alice).runRounds players (fun _ _ _ _ => trivial) 7 2 _ middle
        (quiet_of_unpublished before (show 2 ≤ _ by omega) (by omega) early) rest
      have budget : 7 + middle.environmentRecall.length = 11 := schedule.budget
      obtain ⟨_, known⟩ := published
      cases (still.none (show middle.environmentRecall.length ≤ 7 by omega)).symm.trans known
  · exact (payoff_nonpos (reward := reward) (who := alice) positive fair
      (support_position (remaining := 0) schedule continued)
      (published.run (remaining := 0) schedule continued)).1

/-- **Some player gets a failure, with probability one.** -/
theorem somebody_fails (best : Best loss reward deposit players 11 (begin_ leaks))
    (later : Best loss reward deposit players 10 (silence leaks)) :
    ∀ f ∈ (run players 11 (begin_ leaks)).support,
      ∃ who, result f.application.config who = some .failure := by
  intro f reached
  change f ∈ ((app leaks).runRounds (builder leaks) players (4 + (3 + 4)) _).support at reached
  rw [ReactiveApplication.runRounds_add] at reached
  obtain ⟨early, moved, rest⟩ := (PMF.mem_support_bind_iff ..).mp reached
  rw [ReactiveApplication.runRounds_add] at rest
  obtain ⟨last, moved', rest⟩ := (PMF.mem_support_bind_iff ..).mp rest
  have still (p : Player) := (quiet p).runRounds players (fun _ _ _ _ => trivial) 4 3 _ last
    (nobody_early admitted positive ordered fair best later early moved p) moved'
  have budget : 4 + last.environmentRecall.length = 11 := (still alice).schedule.budget
  have undecided : Undecided last := ⟨(still alice).schedule, fun p =>
    (still p).none (show last.environmentRecall.length ≤ 7 by omega)⟩
  change f ∈ (run players 4 last).support at rest
  rw [undecided.run_eq players] at rest
  rcases support_mix_subset _ _ _ _ _ rest with mine | theirs
  · exact ⟨_, (lastFor_other undecided alice mine).2⟩
  · exact ⟨_, (lastFor_other undecided bob theirs).2⟩

end

/-! ## Equilibria -/

theorem initial_eq : initial leaks = PMF.pure opened :=
  (congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _)

theorem roundsFrom_begin (players : Player → (app leaks).Policy) :
    (app leaks).roundsFrom (initial leaks) (builder leaks) players horizon =
      run players horizon (begin_ leaks) := by
  unfold ReactiveApplication.roundsFrom
  rw [initial_eq, PMF.pure_bind]

theorem finish_begin (players : Player → (app leaks).Policy) :
    (app leaks).finish (initial leaks) horizon (builder leaks) players none =
      (run players horizon (begin_ leaks)).map (app leaks).finished := by
  change (initial leaks).bind _ = _
  rw [initial_eq, PMF.pure_bind]

theorem finish_silence (players : Player → (app leaks).Policy) :
    (app leaks).finish (initial leaks) horizon (builder leaks) players
        (some ⟨10, none, silence leaks⟩) =
      (run players 10 (silence leaks)).map (app leaks).finished := by
  change ((PMF.pure (silence leaks)).bind _).map _ = _
  rw [PMF.pure_bind]

/-- The execution that a profile of the ledger produces. -/
def execution (profile : ∀ who, ((menu leaks).information (initial leaks) horizon
    (builder leaks)).BehavioralPolicy who) : PMF (app leaks).Execution :=
  (app leaks).roundsFrom (initial leaks) (builder leaks)
    ((menu leaks).decodeProfile (initial leaks) horizon (builder leaks) profile) horizon

/-- The profiles of the ledger that are subgame-perfect equilibria. -/
abbrev IsPerfect (leaks : Leaks) [leaks.FiniteSupport] (loss reward : ℝ) (deposit : Player → ℝ)
    (profile : ∀ who, ((menu leaks).information (initial leaks) horizon
      (builder leaks)).BehavioralPolicy who) : Prop :=
  ((menu leaks).information (initial leaks) horizon (builder leaks)).IsBehavioralSubgamePerfect
    ((menu leaks).bounded (initial leaks) horizon (builder leaks)) profile
    fun h who => payoff leaks loss reward deposit h.state who

/-- The strategies of a sequential equilibrium are a subgame-perfect equilibrium. -/
theorem IsEquilibrium.perfect [leaks.FiniteSupport]
    {assessment : ((menu leaks).information (initial leaks) horizon
      (builder leaks)).BehavioralAssessment}
    (equilibrium : IsEquilibrium leaks loss reward deposit assessment) :
    IsPerfect leaks loss reward deposit assessment.strategy :=
  assessment.isBehavioralSubgamePerfect
    ((menu leaks).decisionRecall (initial leaks) horizon (builder leaks))
    ((menu leaks).bounded (initial leaks) horizon (builder leaks)) _ equilibrium
    ((menu leaks).informationSite_allNonterminal (initial leaks) horizon (builder leaks))

section
variable [leaks.FiniteSupport] {profile : ∀ who, ((menu leaks).information (initial leaks) horizon
    (builder leaks)).BehavioralPolicy who}

/-- No player gains by a deviation from the start on. -/
theorem IsPerfect.best (perfect : IsPerfect leaks loss reward deposit profile) :
    Best loss reward deposit ((menu leaks).decodeProfile (initial leaks) horizon
      (builder leaks) profile) 11 (begin_ leaks) := fun who policy new => by
  have here := (menu leaks).finish_le_of_subgamePerfect (initial leaks) horizon
    (builder leaks) profile (payoff leaks loss reward deposit) perfect _
    (InformationModel.initHistory_isSubgameRoot _) who policy new
  change expect ((app leaks).finish _ _ _ _ none) _ ≤
    expect ((app leaks).finish _ _ _ _ none) _ at here
  rw [finish_begin, finish_begin, expect_map, expect_map] at here
  exact here

/-- **In every subgame-perfect equilibrium the contract disqualifies a player, with probability
one.** -/
theorem perfect_disqualifies (positive : 0 < loss) (ordered : loss < reward)
    (fair : ∀ who, 0 ≤ deposit who) (perfect : IsPerfect leaks loss reward deposit profile) :
    ∀ e ∈ (execution profile).support, e.application.config.disqualified.Nonempty := by
  have admitted := (menu leaks).decodeProfile_admissible (initial leaks) horizon
    (builder leaks) profile
  have later : Best loss reward deposit ((menu leaks).decodeProfile (initial leaks) horizon
      (builder leaks) profile) 10 (silence leaks) := fun who policy new => by
    have here := (menu leaks).finish_le_of_subgamePerfect (initial leaks) horizon
      (builder leaks) profile (payoff leaks loss reward deposit) perfect _ silence_subgame who
      policy new
    change expect ((app leaks).finish _ _ _ _ (some ⟨10, none, silence leaks⟩)) _ ≤
      expect ((app leaks).finish _ _ _ _ (some ⟨10, none, silence leaks⟩)) _ at here
    rw [finish_silence, finish_silence, expect_map, expect_map] at here
    exact here
  intro e reached
  rw [execution, roundsFrom_begin] at reached
  obtain ⟨who, failed⟩ := somebody_fails admitted positive ordered fair perfect.best later e reached
  have schedule : OnSchedule ⟨0, none, e⟩ := support_position onSchedule_start reached
  exact ⟨who, (schedule.kept.disqualified who).mpr failed⟩

end

/-- **In every sequential equilibrium the contract disqualifies a player, with probability one.** -/
theorem equilibrium_disqualifies [leaks.FiniteSupport] (positive : 0 < loss)
    (ordered : loss < reward) (fair : ∀ who, 0 ≤ deposit who)
    {assessment : ((menu leaks).information (initial leaks) horizon
      (builder leaks)).BehavioralAssessment}
    (equilibrium : IsEquilibrium leaks loss reward deposit assessment) :
    ∀ e ∈ (execution assessment.strategy).support, e.application.config.disqualified.Nonempty :=
  perfect_disqualifies positive ordered fair equilibrium.perfect

end Vegas.Examples.WaitingGame
