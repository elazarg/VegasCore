module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.GraphCharge
public import Vegas.Game.IntendedNash

@[expose] public section

/-! # Unprofitable failures

Failed reveals are unprofitable when a player that failed one receives at most
its payoff in every completed play from the same initial state in which no reveal
failed. A value fixed by the initial state then separates the two kinds of
payoff. Subtracting it gives a payoff that charges failures with exit value zero.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {Parameter : Type}
  (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)

/-- A player that failed a reveal receives at most its payoff in every completed play from
the same initial state in which no reveal failed. -/
def FailuresUnprofitable : Prop :=
  ∀ failing completing : Config Player L setup.program.terminalCtx,
    initialState setup.program failing.state = initialState setup.program completing.state →
    ∀ who, 1 ≤ failedReveals setup.program who (publicOutcome setup.program failing) →
      (∀ other, failedReveals setup.program other
        (publicOutcome setup.program completing) = 0) →
      utility (setup.parameterOutcome parameter failing) who ≤
        utility (setup.parameterOutcome parameter completing) who

variable {parameter utility} in
/-- Unprofitable failures make defaults unprofitable in every play. -/
theorem FailuresUnprofitable.defaultsUnprofitable
    (unprofitable : setup.FailuresUnprofitable parameter utility) (wellFormed : setup.WellFormed)
    (admission : CommitmentInterface setup.program) :
    setup.DefaultsUnprofitable admission parameter utility :=
  fun _ completing failed completed _ readCompleted start who _ count =>
    unprofitable failed completed start who count
      (setup.intended_no_failed_reveals wellFormed completing readCompleted)

/-- A fixed payoff for every player with a failed reveal, no larger than any payoff without
one, makes failures unprofitable. -/
theorem failuresUnprofitable_of_exit (exit : Player → ℝ)
    (below : ∀ outcome, (∀ other, failedReveals setup.program other outcome.2 = 0) →
      ∀ who, exit who ≤ utility outcome who) :
    setup.FailuresUnprofitable parameter (fun outcome who =>
      if failedReveals setup.program who outcome.2 = 0 then utility outcome who else exit who) := by
  intro failing completing _ who failed clean
  have positive : failedReveals setup.program who
      (setup.parameterOutcome parameter failing).2 ≠ 0 := Nat.one_le_iff_ne_zero.mp failed
  have zero : failedReveals setup.program who
      (setup.parameterOutcome parameter completing).2 = 0 := clean who
  change (if _ then _ else _) ≤ (if _ then _ else _)
  rw [ite_eq_right positive, ite_eq_left zero]
  exact below _ clean who

/-- The utility less a value fixed by the initial state, which is kept in the outcome. -/
def netUtility (value : State L setup.context → Player → ℝ)
    (outcome : State L setup.context × PublicOutcome setup.program) (who : Player) : ℝ :=
  utility (parameter outcome.1, outcome.2) who - value outcome.1 who

variable {parameter utility}

/-- Bounded payoffs with unprofitable failures charge failures, with exit value zero, once a
bounded value fixed by the initial state is subtracted. -/
theorem FailuresUnprofitable.exists_charge
    (unprofitable : setup.FailuresUnprofitable parameter utility)
    (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound) :
    ∃ value : State L setup.context → Player → ℝ,
      (∀ who, ∃ bound, ∀ initial, |value initial who| ≤ bound) ∧
      setup.ChargesFailures id (setup.netUtility parameter utility value)
        (fun outcome who => max (setup.netUtility parameter utility value outcome who) 0)
        (fun _ => 0) := by
  classical
  choose bound inside using bounded
  have separated : ∀ initial who, ∃ value : ℝ, |value| ≤ max (bound who) 0 ∧
      (∀ failing : Config Player L setup.program.terminalCtx,
        initialState setup.program failing.state = initial →
        1 ≤ failedReveals setup.program who (publicOutcome setup.program failing) →
        utility (setup.parameterOutcome parameter failing) who ≤ value) ∧
      ∀ completing : Config Player L setup.program.terminalCtx,
        initialState setup.program completing.state = initial →
        (∀ other, failedReveals setup.program other
          (publicOutcome setup.program completing) = 0) →
        value ≤ utility (setup.parameterOutcome parameter completing) who := by
    intro initial who
    let lower := {payoff | ∃ failing : Config Player L setup.program.terminalCtx,
      initialState setup.program failing.state = initial ∧
      1 ≤ failedReveals setup.program who (publicOutcome setup.program failing) ∧
      utility (setup.parameterOutcome parameter failing) who = payoff}
    have range (payoff : ℝ) (member : payoff ∈ lower) : |payoff| ≤ max (bound who) 0 := by
      obtain ⟨failing, _, _, rfl⟩ := member
      exact (inside who _).trans (le_max_left _ _)
    have above : BddAbove lower := ⟨max (bound who) 0, fun payoff member =>
      (le_abs_self payoff).trans (range payoff member)⟩
    by_cases nonempty : lower.Nonempty
    · refine ⟨sSup lower, abs_le.mpr ⟨?_, csSup_le nonempty fun payoff member =>
          (le_abs_self payoff).trans (range payoff member)⟩,
        fun failing start failed => le_csSup above ⟨failing, start, failed, rfl⟩,
        fun completing start clean => csSup_le nonempty ?_⟩
      · obtain ⟨payoff, member⟩ := nonempty
        exact (abs_le.mp (range payoff member)).1.trans (le_csSup above member)
      · rintro _ ⟨failing, failingStart, failed, rfl⟩
        exact unprofitable failing completing (failingStart.trans start.symm) who failed clean
    · refine ⟨-max (bound who) 0, (abs_neg _).trans_le
          (abs_of_nonneg (le_max_right _ _)).le,
        fun failing start failed => (nonempty ⟨_, failing, start, failed, rfl⟩).elim,
        fun completing _ _ => ?_⟩
      exact (neg_le_neg (le_max_left _ _)).trans (neg_le_of_abs_le (inside who _))
  choose value valueBound above below using separated
  refine ⟨value, fun who => ⟨max (bound who) 0, fun initial => valueBound initial who⟩,
    ⟨fun _ _ => le_max_right _ _, fun _ _ => le_max_left _ _, ?_, ?_, ?_⟩⟩
  · intro terminal who failed
    exact sub_nonpos.mpr (above _ who terminal rfl failed)
  · intro terminal clean who
    exact (max_eq_left (sub_nonneg.mpr (below _ who terminal rfl clean))).symm
  · intro who
    let total := max (bound who) 0 + max (bound who) 0
    have net (outcome : State L setup.context × PublicOutcome setup.program) :
        |setup.netUtility parameter utility value outcome who| ≤ total :=
      (abs_sub _ _).trans (add_le_add ((inside who _).trans (le_max_left _ _))
        (valueBound outcome.1 who))
    have nonnegative : 0 ≤ total := add_nonneg (le_max_right _ _) (le_max_right _ _)
    refine ⟨total, nonnegative, fun outcome => ⟨net outcome, ?_⟩⟩
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (net outcome)) nonnegative

end Vegas.SourceProgram.Setup
