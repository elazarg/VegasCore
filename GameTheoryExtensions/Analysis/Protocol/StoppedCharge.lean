module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound
public import GameTheory.Protocol.History

@[expose] public section

/-! # Automatic stopped potentials from bounded history-dependent charges

The charge is summed over actual prefix histories. Expected future cumulative
charge under the existing stopped runner is a nonnegative integrable potential
with exact one-step drift. A bounded horizon suffices; no finite nature or finite
history carrier is required. Current stopped/terminal histories pay no further charge.
-/

noncomputable section

namespace GameTheory.Protocol.ExecutionProtocol

open GameTheory.Math.Probability

variable {Player : Type*} {E : ExecutionProtocol Player}

/-- An additive fold over the actual prefix histories, not merely endpoint states. -/
def traceCharge (charge : E.History → ℝ) : ∀ {state}, E.Trace state → ℝ
  | _, .start => 0
  | _, .extend prior _ _ _ => traceCharge charge prior + charge ⟨_, prior⟩

/-- Total charge already paid along the strict prefixes of this actual history. -/
def cumulativeCharge (charge : E.History → ℝ) (history : E.History) : ℝ :=
  traceCharge charge history.trace

theorem trace_length_le {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (history : E.History) : history.trace.length ≤ horizon := by
  rcases history with ⟨state, trace⟩
  cases trace with
  | start => exact Nat.zero_le _
  | extend prior joint legal realized =>
      have shorter : prior.length < horizon := by
        by_contra long
        exact legal.1 (bounded _ prior (by omega))
      change prior.length + 1 ≤ horizon
      omega

/-- Absolute prefix charges remain integrable even when their increments change sign. -/
theorem cumulative_abs_le (charge : E.History → ℝ) {bound : ℝ}
    (atMost : ∀ history, |charge history| ≤ bound) (history : E.History) :
    |cumulativeCharge charge history| ≤ bound * history.trace.length := by
  rcases history with ⟨state, trace⟩
  induction trace with
  | start => simp [cumulativeCharge, traceCharge, Trace.length]
  | @extend source target prior joint legal realized ih =>
      change |traceCharge charge prior + charge ⟨source, prior⟩| ≤ _
      calc
        _ ≤ |traceCharge charge prior| + |charge ⟨source, prior⟩| := abs_add_le _ _
        _ ≤ bound * prior.length + bound := add_le_add ih (atMost _)
        _ = _ := by simp only [Trace.length, Nat.cast_add, Nat.cast_one]; ring

theorem cumulative_integrable_of_abs_le {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (charge : E.History → ℝ) {bound : ℝ}
    (atMost : ∀ history, |charge history| ≤ bound) (law : PMF E.History) :
    PayoffIntegrable law (cumulativeCharge charge) := by
  have boundNonnegative : 0 ≤ bound := (abs_nonneg _).trans (atMost E.initHistory)
  apply payoffIntegrable_of_bounded law _ (C := bound * horizon)
  intro history
  exact (cumulative_abs_le charge atMost history).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast trace_length_le bounded history)
      boundNonnegative)

end GameTheory.Protocol.ExecutionProtocol

namespace GameTheory.Protocol.InformationModel

open GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type*} [Fintype Player] {E : ExecutionProtocol Player}
  (M : InformationModel E)

/-- Honest future charge until the existing stopping rule or terminal boundary.
The current prefix contributes only if execution actually continues from it. -/
def expectedCharge (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) (stopped : E.History → Prop)
    (charge : E.History → ℝ) (history : E.History) : ℝ :=
  expect (M.runBehavioralUntil certificate profile stopped history) (cumulativeCharge charge) -
    cumulativeCharge charge history

theorem expectedCharge_abs_le {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (certificate : E.WellFoundedHistories) (profile : ∀ who, M.BehavioralPolicy who)
    (stopped : E.History → Prop) (charge : E.History → ℝ) {bound : ℝ}
    (atMost : ∀ history, |charge history| ≤ bound) (history : E.History) :
    |M.expectedCharge certificate profile stopped charge history| ≤ 2 * (bound * horizon) := by
  have boundNonnegative : 0 ≤ bound := (abs_nonneg _).trans (atMost E.initHistory)
  have totalBounded : ∀ current, |cumulativeCharge charge current| ≤ bound * horizon :=
    fun current => (cumulative_abs_le charge atMost current).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast trace_length_le bounded current)
        boundNonnegative)
  have subBound := abs_sub_le
    (expect (M.runBehavioralUntil certificate profile stopped history) (cumulativeCharge charge))
    0 (cumulativeCharge charge history)
  simp only [sub_zero, zero_sub, abs_neg] at subBound
  exact subBound.trans ((add_le_add
    (expect_abs_le_of_bounded (mul_nonneg boundNonnegative (Nat.cast_nonneg _)) totalBounded)
    (totalBounded history)).trans (by ring_nf; exact le_rfl))

theorem expectedCharge_integrable_of_abs_le {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (certificate : E.WellFoundedHistories) (profile : ∀ who, M.BehavioralPolicy who)
    (stopped : E.History → Prop) (charge : E.History → ℝ) {bound : ℝ}
    (atMost : ∀ history, |charge history| ≤ bound) (law : PMF E.History) :
    PayoffIntegrable law (M.expectedCharge certificate profile stopped charge) :=
  payoffIntegrable_of_bounded law _ (M.expectedCharge_abs_le bounded certificate profile stopped
    charge atMost)

theorem expectedCharge_drift_of_abs_le {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (certificate : E.WellFoundedHistories) (profile : ∀ who, M.BehavioralPolicy who)
    (stopped : E.History → Prop) (charge : E.History → ℝ) {bound : ℝ}
    (atMost : ∀ history, |charge history| ≤ bound) (history : E.History)
    (going : ¬ stopped history) (running : ¬ E.terminal history.state) :
    charge history + expect (M.runBehavioralFrom profile 1 history)
      (expectedCharge M certificate profile stopped charge) =
        expectedCharge M certificate profile stopped charge history := by
  classical
  let total := cumulativeCharge charge
  let law := M.runBehavioralFrom profile 1 history
  let value := fun current => expect
    (M.runBehavioralUntil certificate profile stopped current) total
  have totalIntegrable := cumulative_integrable_of_abs_le bounded charge atMost
  have valueIntegrable (distribution : PMF E.History) : PayoffIntegrable distribution value := by
    apply payoffIntegrable_of_bounded distribution _ (C := bound * horizon)
    intro current
    apply expect_abs_le_of_bounded (mul_nonneg
      ((abs_nonneg _).trans (atMost E.initHistory)) (Nat.cast_nonneg _))
    intro final
    exact (cumulative_abs_le charge atMost final).trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast trace_length_le bounded final)
      ((abs_nonneg _).trans (atMost E.initHistory)))
  have tower : value history = expect law value := by
    dsimp only [value]
    rw [M.runBehavioralUntil_of_running certificate profile going running]
    exact expect_bind_tower _ _ _ (totalIntegrable _)
  have increment : ∀ next ∈ law.support, total next = total history + charge history := by
    intro next member
    dsimp only [law] at member
    rw [InformationModel.runBehavioralFrom_succ_of_not_terminal M profile 0 running,
      PMF.mem_support_bind_iff] at member
    obtain ⟨draw, _, realized⟩ := member
    rw [PMF.mem_support_bindOnSupport_iff] at realized
    obtain ⟨target, supported, final⟩ := realized
    change next ∈ (PMF.pure (history.extend draw.2 supported)).support at final
    rw [PMF.mem_support_pure_iff] at final
    subst next
    rfl
  have stepTotal : expect law total = total history + charge history :=
    (expect_congr_on_support increment).trans (expect_constant law _)
  change charge history + expect law (fun next => value next - total next) =
    value history - total history
  rw [expect_sub (valueIntegrable _) (totalIntegrable _), ← tower, stepTotal]
  ring

/-- Nonnegative bounded charges are a specialization of signed exact drift. -/
theorem expectedCharge_drift {horizon : Nat} (bounded : E.BoundedHorizon horizon)
    (certificate : E.WellFoundedHistories) (profile : ∀ who, M.BehavioralPolicy who)
    (stopped : E.History → Prop) (charge : E.History → ℝ) {bound : ℝ}
    (nonnegative : ∀ history, 0 ≤ charge history)
    (atMost : ∀ history, charge history ≤ bound) (history : E.History)
    (going : ¬ stopped history) (running : ¬ E.terminal history.state) :
    charge history + expect (M.runBehavioralFrom profile 1 history)
      (expectedCharge M certificate profile stopped charge) =
        expectedCharge M certificate profile stopped charge history :=
  M.expectedCharge_drift_of_abs_le bounded certificate profile stopped charge (bound := bound)
    (fun current => by simpa only [abs_of_nonneg (nonnegative current)] using atMost current)
    history going running

end GameTheory.Protocol.InformationModel
