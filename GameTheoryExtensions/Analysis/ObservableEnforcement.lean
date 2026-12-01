module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Enforcement
public import GameTheory.Analysis.IncentiveCone

@[expose] public section

/-! # When observable violations admit a sound deterrent

The admitted observations may contain the supports of every permitted source
strategy. A randomized alarm must be silent on all of them. For a particular
profitable deviation, a finite sound sanction exists exactly when its
observation law assigns positive mass outside that set.

This is a conditional incentive comparison, not a sequential-equilibrium or
report-delivery theorem. The charge is collected whenever the alarm fires.
Its amount is utility, and may depend on the compared laws and base utility.
-/

noncomputable section

namespace GameTheory.Enforcement

open Math.Probability

variable {Outcome Observation Index : Type*}

/-- Expected utility after a terminal randomized alarm and automatic collection.
The monitor only sees the projection `observe` of the underlying outcome. -/
def monitoredUtility (base : Outcome → ℝ) (observe : Outcome → Observation)
    (alarm : Observation → PMF Bool) (penalty : ℝ) (outcome : Outcome) : ℝ :=
  expect ((alarm (observe outcome)).map (fun charged =>
    base outcome - if charged then penalty else 0)) id

/-- Collection subtracts the penalty times the probability that the alarm
fires at the observed outcome. -/
theorem monitoredUtility_eq (base : Outcome → ℝ) (observe : Outcome → Observation)
    (alarm : Observation → PMF Bool) (penalty : ℝ) :
    monitoredUtility base observe alarm penalty =
      fun outcome => base outcome - ((alarm (observe outcome)) true).toReal * penalty := by
  funext outcome
  unfold monitoredUtility
  rw [expect_map, expect_eq_sum]
  simp only [Fintype.sum_bool, Function.comp_apply, id_eq, ↓reduceIte, Bool.false_eq_true,
    sub_zero]
  have total := pmf_sum_toReal_eq_one (alarm (observe outcome))
  simp only [Fintype.sum_bool] at total
  linear_combination (base outcome) * total

private theorem alarm_charge_integrable (law : PMF Outcome)
    (observe : Outcome → Observation) (alarm : Observation → PMF Bool) (penalty : ℝ) :
    PayoffIntegrable law (fun outcome => ((alarm (observe outcome)) true).toReal * penalty) :=
  payoffIntegrable_of_bounded _ _ (C := |penalty|) fun outcome => by
    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) (pmf_toReal_apply_le_one _ _)

/-- A finite automatically collected sanction preserves integrability of the
base utility, for arbitrary outcome and observation carriers. -/
theorem payoffIntegrable_monitoredUtility (law : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (alarm : Observation → PMF Bool) (penalty : ℝ)
    (integrable : PayoffIntegrable law base) :
    PayoffIntegrable law (monitoredUtility base observe alarm penalty) := by
  rw [monitoredUtility_eq]
  exact payoffIntegrable_sub integrable (alarm_charge_integrable law observe alarm penalty)

theorem expect_monitoredUtility (law : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (alarm : Observation → PMF Bool) (penalty : ℝ)
    (integrable : PayoffIntegrable law base) :
    expect law (monitoredUtility base observe alarm penalty) =
      expect law base - (((law.map observe).bind alarm) true).toReal * penalty := by
  rw [monitoredUtility_eq,
    expect_sub integrable (alarm_charge_integrable law observe alarm penalty)]
  simp_rw [mul_comm _ penalty]
  rw [expect_const_mul, toReal_bind_apply, expect_map]
  rfl

/-- The actual guarded incentive comparison after collection is the base
comparison adjusted by each law's own detection probability. -/
theorem holds_monitoredUtility_iff (prescribed deviating : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (alarm : Observation → PMF Bool) (penalty : ℝ)
    (prescribedIntegrable : PayoffIntegrable prescribed base)
    (deviatingIntegrable : PayoffIntegrable deviating base) :
    (IncentiveComparison.mk prescribed deviating).Holds
        (monitoredUtility base observe alarm penalty) ↔
      expect deviating base - (((deviating.map observe).bind alarm) true).toReal * penalty ≤
        expect prescribed base - (((prescribed.map observe).bind alarm) true).toReal * penalty := by
  rw [IncentiveComparison.holds_iff_of_integrable
    (IncentiveComparison.mk prescribed deviating) (monitoredUtility base observe alarm penalty)
    (payoffIntegrable_monitoredUtility prescribed base observe alarm penalty prescribedIntegrable)
    (payoffIntegrable_monitoredUtility deviating base observe alarm penalty deviatingIntegrable)]
  change expect deviating _ ≤ expect prescribed _ ↔ _
  rw [expect_monitoredUtility deviating base observe alarm penalty deviatingIntegrable,
    expect_monitoredUtility prescribed base observe alarm penalty prescribedIntegrable]

/-- For one common deposit and an arbitrary family with the same admitted
observations, the optimal sound alarm works exactly when each gain is covered
by its own observable mass times that deposit. -/
theorem uniform_sound_alarm_iff {Index : Type*}
    (prescribed deviating : Index → PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (admitted : Set Observation)
    (lawful : ∀ i, ∀ x ∈ (prescribed i).support, observe x ∈ admitted)
    (prescribedIntegrable : ∀ i, PayoffIntegrable (prescribed i) base)
    (deviatingIntegrable : ∀ i, PayoffIntegrable (deviating i) base)
    (deposit : ℝ) (nonneg : 0 ≤ deposit) :
    (∃ alarm : Observation → PMF Bool,
      (∀ x ∈ admitted, ((alarm x) true).toReal = 0) ∧
      ∀ i, (IncentiveComparison.mk (prescribed i) (deviating i)).Holds
        (monitoredUtility base observe alarm deposit)) ↔
    ∀ i, expect (deviating i) base - expect (prescribed i) base ≤
      (((deviating i).map observe).toOuterMeasure admittedᶜ).toReal * deposit := by
  have silent (i : Index) (alarm : Observation → PMF Bool)
      (sound : ∀ x ∈ admitted, ((alarm x) true).toReal = 0) :
      ((((prescribed i).map observe).bind alarm) true).toReal = 0 := by
    apply (alarm_zero_iff _ _).mpr
    intro observation supported
    obtain ⟨x, hx, rfl⟩ := PMF.support_map observe (prescribed i) ▸ supported
    exact sound _ (lawful i x hx)
  constructor
  · rintro ⟨alarm, sound, deters⟩ i
    have h := (holds_monitoredUtility_iff _ _ base observe alarm deposit
      (prescribedIntegrable i) (deviatingIntegrable i)).mp (deters i)
    rw [silent i alarm sound, zero_mul, sub_zero] at h
    have bound := mul_le_mul_of_nonneg_right
      (alarm_detection_le_outside_mass ((deviating i).map observe) admitted alarm sound) nonneg
    linarith
  · intro bounds
    have sound : ∀ x ∈ admitted, ((outsideAlarm admitted x) true).toReal = 0 := by
      intro x hx
      simp [hx]
    refine ⟨outsideAlarm admitted, sound, fun i => ?_⟩
    apply (holds_monitoredUtility_iff _ _ base observe _ deposit
      (prescribedIntegrable i) (deviatingIntegrable i)).mpr
    rw [silent i _ sound, zero_mul, sub_zero, outsideAlarm_detection]
    linarith [bounds i]

/-- For one strictly profitable comparison, a sound alarm and nonnegative
finite sanction deter the deviation exactly when its observable law has
positive mass outside the admitted set. The prescribed observable support
must lie in that set. This does not give one uniform penalty for a family of
deviations. -/
theorem exists_sound_sanction_iff (prescribed deviating : PMF Outcome) (base : Outcome → ℝ)
    (observe : Outcome → Observation) (admitted : Set Observation)
    (prescribedAdmitted : ∀ outcome ∈ prescribed.support, observe outcome ∈ admitted)
    (prescribedIntegrable : PayoffIntegrable prescribed base)
    (deviatingIntegrable : PayoffIntegrable deviating base)
    (profitable : expect prescribed base < expect deviating base) :
    (∃ (alarm : Observation → PMF Bool) (penalty : ℝ), 0 ≤ penalty ∧
      (∀ observation ∈ admitted, ((alarm observation) true).toReal = 0) ∧
      (IncentiveComparison.mk prescribed deviating).Holds
        (monitoredUtility base observe alarm penalty)) ↔
      0 < ((deviating.map observe).toOuterMeasure admittedᶜ).toReal := by
  let detection := ((deviating.map observe).toOuterMeasure admittedᶜ).toReal
  let gain := expect deviating base - expect prescribed base
  have criterion (penalty : ℝ) (nonnegative : 0 ≤ penalty) :=
    uniform_sound_alarm_iff (fun _ : Unit => prescribed) (fun _ => deviating) base observe
      admitted (fun _ => prescribedAdmitted) (fun _ => prescribedIntegrable)
      (fun _ => deviatingIntegrable) penalty nonnegative
  constructor
  · rintro ⟨alarm, penalty, nonnegative, sound, respected⟩
    have covered := (criterion penalty nonnegative).mp ⟨alarm, sound, fun _ => respected⟩ ()
    by_contra! zero
    have eqZero := le_antisymm zero ENNReal.toReal_nonneg
    rw [eqZero, zero_mul] at covered
    linarith
  · intro positive
    have nonnegative : 0 ≤ gain / detection := div_nonneg (sub_nonneg.mpr profitable.le) positive.le
    obtain ⟨alarm, sound, respected⟩ := (criterion _ nonnegative).mpr (fun _ => by
      change gain ≤ detection * (gain / detection)
      rw [mul_div_cancel₀ _ positive.ne'])
    exact ⟨alarm, _, nonnegative, sound, respected ()⟩

end GameTheory.Enforcement
