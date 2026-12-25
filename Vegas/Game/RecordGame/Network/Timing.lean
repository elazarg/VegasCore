module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Network.Basic
public import Vegas.Game.RecordGame.Equilibrium
public import GameTheoryExtensions.Math.Probability.Mixture

@[expose] public section

/-! # When to send

A player that did not send at the first chance waits for the best later chance
(`Vegas.RecordGame.Network.Ripe`). In a tremble every action is delayed with the same
small probability, so sending late says nothing about the action or the record
(`Vegas.RecordGame.Network.lag`). In the limit a player sends at the first chance, and
nobody that meant to fail sends later (`Vegas.RecordGame.Network.settle`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

namespace Network

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {D : G.Deadlines payoff}

/-! ## Arrival -/

section Timing

variable (N : Network D) (node : G.Node) (before : N.Trail)

/-- The probability that a pending message is included at one of the last `left` chances. -/
def odds (sent : ℕ) : ℕ → ℝ
  | 0 => 0
  | left + 1 => N.chance node before sent (N.patience - left) +
      (1 - N.chance node before sent (N.patience - left)) * odds sent left

/-- The probability that a message sent at a chance arrives. -/
def arrival (sent : ℕ) : ℝ := N.odds node before sent (N.patience + 1 - sent)

/-- No later chance to send is better. -/
def Ripe (tick : ℕ) : Prop :=
  ∀ later, tick < later → later ≤ N.patience → N.arrival node before later ≤
    N.arrival node before tick

open Classical in
/-- The probability that a message arrives if a player with `left` more chances sends it at
the best of them. -/
def prospect : ℕ → ℝ
  | 0 => 0
  | left + 1 => if N.Ripe node before (N.patience - left) then
      N.arrival node before (N.patience - left) else prospect left

open Classical in
/-- The probability that a player with a message sends it now, if it did not do so before. -/
def pace (rate : ℝ) (tick : ℕ) : ℝ :=
  if tick = N.patience then 1 else if N.Ripe node before tick then 1 - rate else rate

/-- The probability that a player with a message has not sent it before a chance. -/
def unsent (rate : ℝ) : ℕ → ℝ
  | 0 => 1
  | tick + 1 => unsent rate tick * (1 - N.pace node before rate tick)

/-- The probability that a player with a message sends it at a chance. -/
def share (rate : ℝ) (tick : ℕ) : ℝ := N.pace node before rate tick * N.unsent node before rate tick

/-- The probability that nothing was sent, if a share `rest` of the messages is unsent and
the player means to fail with probability `pass`. -/
def reserve (rest pass : ℝ) : ℝ := rest + (1 - rest) * pass

/-- The probability of a decision about sending now, if nothing was sent before. -/
def quota (rate pass : ℝ) (tick : ℕ) : ℝ :=
  N.share node before rate tick / reserve (N.unsent node before rate tick) pass

variable {N node before}

theorem odds_mem (sent left : ℕ) :
    0 ≤ N.odds node before sent left ∧ N.odds node before sent left ≤ 1 := by
  induction left with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ left ih =>
      have nonneg := N.chance_nonneg node before sent (N.patience - left)
      have small := N.chance_le_one node before sent (N.patience - left)
      constructor <;> simp only [odds] <;> nlinarith

theorem odds_eq_one {sent left : ℕ} {tick : ℕ} (inside : tick ≤ N.patience)
    (ahead : N.patience < tick + left) (sure : N.chance node before sent tick = 1) :
    N.odds node before sent left = 1 := by
  induction left with
  | zero => omega
  | succ left ih =>
      by_cases here : N.patience - left = tick
      · rw [odds, here, sure]
        ring
      · rw [odds, ih (by omega)]
        ring

theorem arrival_zero : N.arrival node before 0 = 1 := by
  obtain ⟨tick, inside, sure⟩ := N.prompt node before
  exact odds_eq_one inside (by omega) sure

theorem ripe_zero : N.Ripe node before 0 := fun _ _ _ =>
  (odds_mem _ _).2.trans_eq arrival_zero.symm

theorem ripe_last {tick : ℕ} (last : N.patience ≤ tick) : N.Ripe node before tick :=
  fun _ after inside => absurd (last.trans_lt after) (not_lt.mpr inside)

theorem prospect_mem (left : ℕ) :
    0 ≤ N.prospect node before left ∧ N.prospect node before left ≤ 1 := by
  induction left with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ left ih =>
      rw [prospect]
      split_ifs
      · exact odds_mem _ _
      · exact ih

theorem prospect_ge {left tick : ℕ} (early : tick ≤ N.patience) (late : N.patience < tick + left) :
    N.arrival node before tick ≤ N.prospect node before left := by
  induction left generalizing tick with
  | zero => omega
  | succ left ih =>
      rw [prospect]
      by_cases here : tick = N.patience - left
      · subst here
        split_ifs with ripe
        · exact le_rfl
        · simp only [Ripe, not_forall, not_le] at ripe
          obtain ⟨later, after, inside, better⟩ := ripe
          exact better.le.trans (ih inside (by omega))
      · split_ifs with ripe
        · exact ripe tick (by omega) early
        · exact ih early (by omega)

theorem prospect_le {left tick : ℕ} (ripe : N.Ripe node before tick)
    (early : tick + left ≤ N.patience) :
    N.prospect node before left ≤ N.arrival node before tick := by
  induction left with
  | zero => exact (odds_mem _ _).1
  | succ left ih =>
      rw [prospect]
      split_ifs
      · exact ripe _ (by omega) (by omega)
      · exact ih (by omega)

section Rate

variable {rate : ℝ} (positive : 0 < rate) (small : rate < 1)

include positive small

theorem pace_mem (tick : ℕ) :
    0 < N.pace node before rate tick ∧ N.pace node before rate tick ≤ 1 := by
  unfold pace
  split_ifs <;> constructor <;> linarith

theorem pace_lt {tick : ℕ} (early : tick < N.patience) :
    rate * (1 - rate) ≤ 1 - N.pace node before rate tick := by
  unfold pace
  rw [ite_eq_right early.ne]
  split_ifs <;> nlinarith

theorem unsent_mem (tick : ℕ) :
    0 ≤ N.unsent node before rate tick ∧ N.unsent node before rate tick ≤ 1 := by
  induction tick with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ tick ih =>
      have := pace_mem (N := N) (node := node) (before := before) positive small tick
      constructor <;> simp only [unsent] <;> nlinarith

theorem unsent_ge {tick : ℕ} (early : tick ≤ N.patience) :
    (rate * (1 - rate)) ^ tick ≤ N.unsent node before rate tick := by
  induction tick with
  | zero => exact (pow_zero _).le
  | succ tick ih =>
      rw [pow_succ]
      exact mul_le_mul (ih (by omega)) (pace_lt positive small early)
        (mul_nonneg positive.le (sub_nonneg.mpr small.le)) (unsent_mem positive small _).1

theorem unsent_pos {tick : ℕ} (early : tick ≤ N.patience) : 0 < N.unsent node before rate tick :=
  (pow_pos (mul_pos positive (sub_pos.mpr small)) _).trans_le (unsent_ge positive small early)

theorem unsent_le (tick : ℕ) : N.unsent node before rate (tick + 1) ≤ rate := by
  induction tick with
  | zero =>
      simp only [unsent, one_mul, pace]
      rw [ite_eq_left ripe_zero]
      split_ifs <;> linarith
  | succ tick ih =>
      have := pace_mem (N := N) (node := node) (before := before) positive small (tick + 1)
      rw [unsent]
      nlinarith [(unsent_mem (N := N) (node := node) (before := before) positive small
        (tick + 1)).1]

theorem share_nonneg (tick : ℕ) : 0 ≤ N.share node before rate tick :=
  mul_nonneg (pace_mem positive small tick).1.le (unsent_mem positive small tick).1

theorem reserve_pos {tick : ℕ} (early : tick ≤ N.patience) {pass : ℝ} (nonneg : 0 ≤ pass) :
    0 < reserve (N.unsent node before rate tick) pass := by
  have := unsent_pos (N := N) (node := node) (before := before) positive small early
  have := mul_nonneg (sub_nonneg.mpr (unsent_mem (N := N) (node := node) (before := before)
    positive small tick).2) nonneg
  unfold reserve
  linarith

theorem quota_mem (tick : ℕ) {pass : ℝ} (nonneg : 0 ≤ pass) :
    0 ≤ N.quota node before rate pass tick ∧ N.quota node before rate pass tick ≤ 1 := by
  have rest := unsent_mem (N := N) (node := node) (before := before) positive small tick
  have current := pace_mem (N := N) (node := node) (before := before) positive small tick
  have kept := mul_nonneg (sub_nonneg.mpr rest.2) nonneg
  have total : 0 ≤ reserve (N.unsent node before rate tick) pass := by
    unfold reserve
    linarith
  refine ⟨div_nonneg (share_nonneg positive small tick) total, div_le_one_of_le₀ ?_ total⟩
  unfold share reserve
  nlinarith

theorem quota_pos {tick : ℕ} (early : tick ≤ N.patience) {pass : ℝ} (nonneg : 0 ≤ pass) :
    0 < N.quota node before rate pass tick :=
  div_pos (mul_pos (pace_mem positive small tick).1 (unsent_pos positive small early))
    (reserve_pos positive small early nonneg)

/-- What remains after one more chance. -/
theorem reserve_step {tick : ℕ} (early : tick ≤ N.patience) {pass : ℝ} (nonneg : 0 ≤ pass) :
    reserve (N.unsent node before rate tick) pass *
        (N.quota node before rate pass tick * pass + (1 - N.quota node before rate pass tick)) =
      reserve (N.unsent node before rate (tick + 1)) pass := by
  have positive := (reserve_pos (N := N) (node := node) (before := before) positive small early
    nonneg).ne'
  unfold quota share
  field_simp
  simp only [reserve, unsent]
  ring

theorem reserve_share {tick : ℕ} (early : tick ≤ N.patience) {pass : ℝ} (nonneg : 0 ≤ pass) :
    reserve (N.unsent node before rate tick) pass * N.quota node before rate pass tick =
      N.share node before rate tick :=
  mul_div_cancel₀ _ (reserve_pos positive small early nonneg).ne'

end Rate

theorem unsent_end (rate : ℝ) : N.unsent node before rate (N.patience + 1) = 0 := by
  rw [unsent, pace, ite_eq_left rfl, sub_self, mul_zero]

theorem share_eq (rate : ℝ) (tick : ℕ) : N.share node before rate tick =
    N.unsent node before rate tick - N.unsent node before rate (tick + 1) := by
  simp only [share, unsent]
  ring

/-! ## Limits -/

section Limits

variable {rate pass : ℕ → ℝ} {limit : ℝ} (positive : ∀ n, 0 < rate n) (small : ∀ n, rate n < 1)
  (vanishes : Tendsto rate atTop (nhds 0))

include vanishes in
open Classical in
theorem pace_tendsto (tick : ℕ) : Tendsto (fun n => N.pace node before (rate n) tick) atTop
    (nhds (if N.Ripe node before tick then 1 else 0)) := by
  unfold pace
  by_cases last : tick = N.patience
  · simp only [last, ite_true, ripe_last le_rfl]
    exact tendsto_const_nhds
  · simp only [last, ite_false]
    split_ifs
    · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub vanishes
    · exact vanishes

include vanishes in
theorem quota_first :
    Tendsto (fun n => N.quota node before (rate n) (pass n) 0) atTop (nhds 1) := by
  have along := pace_tendsto (N := N) (node := node) (before := before) vanishes 0
  rw [ite_eq_left ripe_zero] at along
  refine along.congr fun n => ?_
  simp [quota, share, reserve, unsent]

include positive small vanishes

/-- A player that means to fail with positive probability does not send later. -/
theorem quota_zero {tick : ℕ} (after : 0 < tick) (nonneg : ∀ n, 0 ≤ pass n)
    (proper : ∀ n, pass n ≤ 1) (likely : 0 < limit) (converges : Tendsto pass atTop (nhds limit)) :
    Tendsto (fun n => N.quota node before (rate n) (pass n) tick) atTop (nhds 0) := by
  have bound := vanishes.div converges likely.ne'
  rw [zero_div] at bound
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (quota_mem (positive n) (small n) tick (nonneg n)).1) ?_ bound
  filter_upwards [converges.eventually (lt_mem_nhds likely)] with n reached
  obtain ⟨earlier, rfl⟩ := Nat.exists_eq_succ_of_ne_zero after.ne'
  have rest := unsent_mem (N := N) (node := node) (before := before) (positive n) (small n)
    (earlier + 1)
  have current := pace_mem (N := N) (node := node) (before := before) (positive n) (small n)
    (earlier + 1)
  refine div_le_div₀ (positive n).le ?_ reached ?_
  · exact (mul_le_of_le_one_left rest.1 current.2).trans (unsent_le (positive n) (small n) _)
  · unfold reserve
    nlinarith [proper n]

open Classical in
/-- Otherwise it sends at the best of the remaining chances. -/
theorem quota_ripe {tick : ℕ} (early : tick ≤ N.patience) (nonneg : ∀ n, 0 ≤ pass n)
    (faster : Tendsto (fun n => pass n / (rate n * (1 - rate n)) ^ N.patience) atTop (nhds 0)) :
    Tendsto (fun n => N.quota node before (rate n) (pass n) tick) atTop
      (nhds (if N.Ripe node before tick then 1 else 0)) := by
  have rest (n : ℕ) := unsent_mem (N := N) (node := node) (before := before) (positive n) (small n)
    tick
  have started (n : ℕ) := unsent_pos (N := N) (node := node) (before := before) (positive n)
    (small n) early
  have ratio : Tendsto (fun n => (1 - N.unsent node before (rate n) tick) *
      (pass n / N.unsent node before (rate n) tick)) atTop (nhds 0) := by
    refine squeeze_zero (fun n => mul_nonneg (sub_nonneg.mpr (rest n).2)
      (div_nonneg (nonneg n) (rest n).1)) (fun n => ?_) faster
    refine (mul_le_of_le_one_left (div_nonneg (nonneg n) (rest n).1)
      (by linarith [(rest n).1])).trans (div_le_div_of_nonneg_left (nonneg n) ?_ ?_)
    · exact pow_pos (mul_pos (positive n) (sub_pos.mpr (small n))) _
    · refine le_trans (pow_le_pow_of_le_one ?_ ?_ early) (unsent_ge (positive n) (small n) early)
      · exact mul_nonneg (positive n).le (sub_nonneg.mpr (small n).le)
      · nlinarith [positive n, small n]
  have quotient := (pace_tendsto (N := N) (node := node) (before := before) vanishes tick).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add ratio) (by norm_num)
  rw [add_zero, div_one] at quotient
  refine quotient.congr fun n => ?_
  have nonzero := (started n).ne'
  simp only [Pi.div_apply, quota, share, reserve]
  field_simp

end Limits

/-- A rate that vanishes more slowly than finitely many sequences, even as a power. -/
theorem exists_slow_rate {α : Type*} [Finite α] (power : ℕ) {errors : α → ℕ → ℝ}
    (nonneg : ∀ index n, 0 ≤ errors index n)
    (vanish : ∀ index, Tendsto (errors index) atTop (nhds 0)) :
    ∃ rate : ℕ → ℝ, (∀ n, 0 < rate n) ∧ (∀ n, rate n < 1) ∧ Tendsto rate atTop (nhds 0) ∧
      ∀ index, Tendsto (fun n => errors index n / (rate n * (1 - rate n)) ^ power) atTop
        (nhds 0) := by
  have := Fintype.ofFinite α
  let total (n : ℕ) : ℝ := ∑ index, errors index n + 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < total n :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun index _ => nonneg index n) (by positivity)
  have totalVanishes : Tendsto total atTop (nhds 0) := by
    have sum := (tendsto_finsetSum Finset.univ fun index _ => vanish index).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Finset.sum_const_zero, add_zero] at sum
    exact sum
  let root (n : ℕ) : ℝ := total n ^ ((2 * (power + 1) : ℕ) : ℝ)⁻¹
  have rootPositive (n : ℕ) : 0 < root n := Real.rpow_pos_of_pos (positive n) _
  have rootPower (n : ℕ) : root n ^ (2 * (power + 1)) = total n :=
    Real.rpow_inv_natCast_pow (positive n).le (by omega)
  have rootVanishes : Tendsto root atTop (nhds 0) := by
    have along := totalVanishes.rpow_const (p := ((2 * (power + 1) : ℕ) : ℝ)⁻¹)
      (.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at along
  have above (n : ℕ) : 0 < 1 + root n := by linarith [rootPositive n]
  refine ⟨fun n => root n / (1 + root n), fun n => div_pos (rootPositive n) (above n),
    fun n => (div_lt_one (above n)).mpr (by linarith), ?_, fun index => ?_⟩
  · have quotient := rootVanishes.div ((tendsto_const_nhds (x := (1 : ℝ))).add rootVanishes)
      (by norm_num)
    rw [zero_div] at quotient
    exact quotient
  · have bound : Tendsto (fun n => root n ^ (power + 2) * (1 + root n) ^ (2 * power)) atTop
        (nhds 0) := by
      simpa using (rootVanishes.pow (power + 2)).mul
        (((tendsto_const_nhds (x := (1 : ℝ))).add rootVanishes).pow (2 * power))
    refine squeeze_zero (fun n => div_nonneg (nonneg index n) (pow_nonneg (mul_nonneg
      (div_nonneg (rootPositive n).le (above n).le) (sub_nonneg.mpr
        ((div_le_one (above n)).mpr (by linarith)))) _)) (fun n => ?_) bound
    have small : errors index n ≤ root n ^ (2 * (power + 1)) := by
      rw [rootPower]
      have := Finset.single_le_sum (f := fun index => errors index n)
        (fun other _ => nonneg other n) (Finset.mem_univ index)
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp only [total]
      linarith
    have product : root n / (1 + root n) * (1 - root n / (1 + root n)) =
        root n / (1 + root n) ^ 2 := by
      have := (above n).ne'
      field_simp
      ring
    rw [product, div_pow, div_div_eq_mul_div, div_le_iff₀ (pow_pos (rootPositive n) _), ← pow_mul]
    refine (mul_le_mul_of_nonneg_right small (pow_pos (above n) _).le).trans_eq ?_
    ring

end Timing

/-! ## Delayed strategies -/

section Tables

variable (N : Network D)

theorem quotaProper {rate : ℝ} (positive : 0 < rate) (small : rate < 1) (table : G.Table)
    (place : N.Node) (record : G.Record) :
    0 ≤ N.quota place.1.1 (opening place.1.2) rate (table place.1.1 record D.pass).toReal
        (clock place.1.2) ∧
      N.quota place.1.1 (opening place.1.2) rate (table place.1.1 record D.pass).toReal
        (clock place.1.2) ≤ 1 :=
  quota_mem positive small _ ENNReal.toReal_nonneg

open Classical in
/-- Players that play a table and delay the same small share of every action. -/
def lag (table : G.Table) (rate : ℝ) (positive : 0 < rate) (small : rate < 1) : N.game.Table :=
  fun place record =>
    match carried place.1.1 record with
    | some _ => PMF.pure none
    | none =>
        if place.1.1 ∈ D.timed then
          mix (N.quota place.1.1 (opening place.1.2) rate
              (table place.1.1 record.own D.pass).toReal (clock place.1.2))
            (N.quotaProper positive small table place record.own).1
            (N.quotaProper positive small table place record.own).2
            ((table place.1.1 record.own).map D.hold) (PMF.pure none)
        else (table place.1.1 record.own).map some

open Classical in
/-- The limit: a player sends at the first chance. Later it sends nothing if it could have
meant to fail, and otherwise it sends at the best remaining chance. -/
def settle (table : G.Table) : N.game.Table := fun place record =>
  match carried place.1.1 record with
  | some _ => PMF.pure none
  | none =>
      if place.1.1 ∈ D.timed then
        if clock place.1.2 = 0 ∨ (D.pass ∉ (table place.1.1 record.own).support ∧
            N.Ripe place.1.1 (opening place.1.2) (clock place.1.2)) then
          (table place.1.1 record.own).map D.hold
        else PMF.pure none
      else (table place.1.1 record.own).map some

variable {N}

theorem lag_full {table : G.Table} (full : G.Full table) {rate : ℝ} (positive : 0 < rate)
    (small : rate < 1) : N.game.Full (N.lag table rate positive small) := by
  intro place record choice
  change _ ↔ choice ∈ options place record
  unfold lag
  cases sent : carried place.1.1 record with
  | some message => simp [options_carried sent]
  | none =>
      simp only
      split_ifs with timed
      · have passes : D.pass ∈ (table place.1.1 record.own).support :=
          (full _ _ _).mpr (D.pass_offered timed _)
        have starts := quota_pos (N := N) (node := place.1.1) (before := opening place.1.2)
          positive small (clock_le place.2)
          (ENNReal.toReal_nonneg (a := table place.1.1 record.own D.pass))
        rw [mem_support_mix, PMF.mem_support_map_iff]
        cases choice with
        | none =>
            exact iff_of_true (.inl ⟨starts, D.pass, passes, Deadlines.hold_eq_none.mpr rfl⟩)
              ((options_none sent).mpr timed)
        | some action =>
            rw [options_some sent, PMF.mem_support_pure_iff]
            simp only [reduceCtorEq, and_false, or_false, starts, true_and, Deadlines.hold_eq_some]
            constructor
            · rintro ⟨_, used, rfl, acts⟩
              exact ⟨(full _ _ _).mp used, fun _ => acts⟩
            · exact fun sends => ⟨action, (full _ _ _).mpr sends.1, rfl, sends.2 timed⟩
      · rw [PMF.mem_support_map_iff]
        cases choice with
        | none => simp [options_none sent, timed]
        | some action =>
            rw [options_some sent]
            simp only [Option.some.injEq, exists_eq_right]
            exact ⟨fun used => ⟨(full _ _ _).mp used, fun inside => absurd inside timed⟩,
              fun sends => (full _ _ _).mpr sends.1⟩

theorem lag_converges {tables : ℕ → G.Table} {table : G.Table}
    (converges : ∀ node record,
      PMFConvergesPointwise (fun n => tables n node record) (table node record))
    {rate : ℕ → ℝ} (positive : ∀ n, 0 < rate n) (small : ∀ n, rate n < 1)
    (vanishes : Tendsto rate atTop (nhds 0))
    (slower : ∀ node record, D.pass ∉ (table node record).support →
      Tendsto (fun n => (tables n node record D.pass).toReal /
        (rate n * (1 - rate n)) ^ N.patience) atTop (nhds 0))
    (place : N.Node) (record : N.Record) :
    PMFConvergesPointwise (fun n => N.lag (tables n) (rate n) (positive n) (small n) place record)
      (N.settle table place record) := by
  unfold lag settle
  cases sent : carried place.1.1 record with
  | some message => exact pmfConvergesPointwise_const _
  | none =>
      simp only
      split_ifs with timed sends
      · have along := (converges place.1.1 record.own).map D.hold
        have one : Tendsto (fun n => N.quota place.1.1 (opening place.1.2) (rate n)
            (tables n place.1.1 record.own D.pass).toReal (clock place.1.2)) atTop (nhds 1) := by
          rcases sends with first | ⟨surely, ripe⟩
          · rw [first]
            exact quota_first vanishes
          · have := quota_ripe (N := N) (node := place.1.1) (before := opening place.1.2)
              positive small vanishes (clock_le place.2) (fun _ => ENNReal.toReal_nonneg)
              (slower _ _ surely)
            rwa [ite_eq_left ripe] at this
        have mixed := PMFConvergesPointwise.mix (nonneg := fun n =>
          (N.quotaProper (positive n) (small n) (tables n) place record.own).1)
          (small := fun n => (N.quotaProper (positive n) (small n) (tables n) place record.own).2)
          (second := PMF.pure none) along zero_le_one le_rfl one
        rwa [mix_one] at mixed
      · have along := (converges place.1.1 record.own).map D.hold
        simp only [not_or, not_and] at sends
        have zero : Tendsto (fun n => N.quota place.1.1 (opening place.1.2) (rate n)
            (tables n place.1.1 record.own D.pass).toReal (clock place.1.2)) atTop (nhds 0) := by
          by_cases passes : D.pass ∈ (table place.1.1 record.own).support
          · exact quota_zero positive small vanishes (Nat.pos_of_ne_zero sends.1)
              (fun _ => ENNReal.toReal_nonneg) (fun _ => pmf_toReal_apply_le_one _ _)
              (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp passes) (PMF.apply_ne_top _ _))
              ((converges _ _).toReal _)
          · have := quota_ripe (N := N) (node := place.1.1) (before := opening place.1.2)
              positive small vanishes (clock_le place.2) (fun _ => ENNReal.toReal_nonneg)
              (slower _ _ passes)
            rwa [ite_eq_right (sends.2 passes)] at this
        have mixed := PMFConvergesPointwise.mix (nonneg := fun n =>
          (N.quotaProper (positive n) (small n) (tables n) place record.own).1)
          (small := fun n => (N.quotaProper (positive n) (small n) (tables n) place record.own).2)
          (second := PMF.pure none) along le_rfl zero_le_one zero
        rwa [mix_zero] at mixed
      · exact (converges place.1.1 record.own).map some

end Tables

end Network

end RecordGame

end Vegas
