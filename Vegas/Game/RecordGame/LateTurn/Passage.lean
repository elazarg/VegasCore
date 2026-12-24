module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Rates

@[expose] public section

/-! # Beliefs and scores in the limit of delayed play

A passage consists of tables of the smaller game, delayed tables of the larger
one, and the limits of both. At every node before a failure, the limit beliefs
and the scores of the actions are those of the smaller game at the timely node.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

section Means

variable {G : RecordGame}

/-- The value at a node, averaged over the others' records, is the expected
score of the mover's action. -/
theorem mean_value {table : G.Table} (legal : G.Legal table) (belief : G.Law) (f : G.State → ℝ)
    {node : G.Node} (running : ¬ G.Leaf node) (record : G.Record) :
    mean (focus belief (G.mover node) record) (fun records => G.value table f (node, records)) =
      expect (table node record) (G.score table belief f node record) := by
  change _ = expect (table node record) fun action => mean (focus belief (G.mover node) record) _
  rw [← mean_expect]
  refine mean_congr fun records positive => ?_
  rw [value_step legal f (state := (node, records)) running]
  simp only [focus_self positive]

theorem expect_affine {α : Type*} [Finite α] (law : PMF α) (f : α → ℝ) (scale shift : ℝ) :
    expect law (fun a => scale * f a + shift) = scale * expect law f + shift := by
  have := Fintype.ofFinite α
  have total := expect_constant law shift
  rw [expect_eq_sum] at total
  simp only [expect_eq_sum, mul_add, Finset.sum_add_distrib, total, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- If no action beats the average, every action in use attains it. -/
theorem eq_expect_of_le {α : Type*} [Finite α] {law : PMF α} {f : α → ℝ}
    (best : ∀ a ∈ law.support, f a ≤ expect law f) {a : α} (used : a ∈ law.support) :
    f a = expect law f := by
  have := Fintype.ofFinite α
  have zero : ∑ b, (law b).toReal * (expect law f - f b) = 0 := by
    have total := expect_constant law (expect law f)
    rw [expect_eq_sum] at total
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [total, ← expect_eq_sum, sub_self]
  have each := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => by
    by_cases member : b ∈ law.support
    · exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr (best b member))
    · rw [(PMF.apply_eq_zero_iff _ _).mpr member, ENNReal.toReal_zero, zero_mul]).mp zero a
        (Finset.mem_univ a)
  have positive := ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used) (PMF.apply_ne_top _ _)
  linarith [(mul_eq_zero.mp each).resolve_left positive.ne']

end Means

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

private theorem share_of_scaled {table : G.Table} {who : G.Player} {node : G.Node} {scale : ℝ}
    {parts : G.Record → ℝ} (scaled : ∀ record, G.weight table who node record =
      scale * parts record) (empty : scale = 0 → ∀ record, parts record = 0)
    (record : G.Record) :
    G.share table who node record = parts record / ∑ other, parts other := by
  simp only [share, mass, scaled, ← Finset.mul_sum]
  by_cases zero : scale = 0
  · simp [zero, empty zero]
  · exact mul_div_mul_left _ _ zero

variable (L) in
/-- Tables of the smaller game with their delayed versions, and the limits. -/
structure Passage (early late : ℕ → G.Table) (table limit : G.Table)
    (belief belief' : G.Node → G.Law) (rates : ℕ → ℝ) : Prop where
  full : ∀ n, L.timely.Full (early n)
  before : G.Approach early table belief
  after : G.Limit late limit belief'
  delays : ∀ n, L.Delays (early n) (late n) (rates n)
  vanishes : Tendsto rates atTop (nhds 0)
  settles : L.Settles table limit

/-- Everybody plays as in the smaller game after a silence. -/
def SilentSame (L : G.LateTurn payoff) (early late : ℕ → G.Table) : Prop :=
  ∀ n node, L.place node = .silent → late n node = early n node

variable (L) in
/-- An owner that others may expect at the first turn sometimes passes. -/
def Expected (table : G.Table) (belief : G.Node → G.Law) : Prop :=
  ∃ record, 0 < belief L.turn L.owner record ∧ L.pass ∈ (table L.turn record).support

namespace Passage

variable {early late : ℕ → G.Table} {table limit : G.Table} {belief belief' : G.Node → G.Law}
  {rates : ℕ → ℝ} (passage : L.Passage early late table limit belief belief' rates)

include passage

/-! ## Beliefs -/

theorem belief_alive {node : G.Node} (alive : ¬ L.Failed node) {who : G.Player}
    (allowed : node = L.wait → who ≠ L.owner) : belief' node who = belief (L.base node) who := by
  funext record
  refine tendsto_nhds_unique (passage.after.shares node who record) ?_
  refine (passage.before.shares (L.base node) who record).congr fun n => ?_
  exact (congrFun (weight_base (passage.delays n) who node alive allowed).share record).symm

theorem belief_before {node : G.Node} (alive : ¬ L.Failed node) (other : node ≠ L.wait) :
    belief' node = belief (L.base node) :=
  funext fun _ => passage.belief_alive alive fun same => absurd same other

theorem belief_turn : belief' L.turn = belief L.turn := by
  rw [passage.belief_before not_failed_turn turn_ne_wait, base_turn]

/-- At the second turn the others' records have the weights of the first. -/
theorem focus_wait (record : G.Record) :
    focus (belief' L.wait) L.owner record = focus (belief L.turn) L.owner record := by
  funext who
  by_cases own : who = L.owner
  · subst own
    simp only [focus, Function.update_self]
  · rw [focus_of_ne own, focus_of_ne own,
      passage.belief_alive not_failed_wait fun _ => own, base_wait]
    rw [passage.before.belief_other (who := who) L.wait_ne_root, L.parent_wait]
    rw [L.parent_wait]
    exact Ne.symm own

/-- If silence is expected, lost actions do not change the belief it carries. -/
theorem belief_silence (expected : L.Expected table belief) :
    belief' L.silence L.owner = belief L.silence L.owner := by
  let scale (n : ℕ) : ℝ := G.mass (early n) L.owner L.turn
  let part (n : ℕ) (record : G.Record) : ℝ := ∑ prior, if L.quiet prior = record then
    G.share (early n) L.owner L.turn prior * (early n L.turn prior L.pass).toReal else 0
  let target (record : G.Record) : ℝ := ∑ prior, if L.quiet prior = record then
    belief L.turn L.owner prior * (table L.turn prior L.pass).toReal else 0
  have scaledTurn (n : ℕ) (record : G.Record) :
      G.weight (early n) L.owner L.turn record =
        scale n * G.share (early n) L.owner L.turn record := by
    simp only [scale, share]
    by_cases zero : G.mass (early n) L.owner L.turn = 0
    · rw [zero, zero_mul]
      exact le_antisymm ((weight_le_mass _ _ _ _).trans_eq zero) (weight_nonneg _ _ _ _)
    · rw [mul_div_cancel₀ _ zero]
  have empty (n : ℕ) (zero : scale n = 0) (record : G.Record) : part n record = 0 := by
    simp only [part, share]
    rw [show G.mass (early n) L.owner L.turn = 0 from zero]
    simp
  have scaledEarly (n : ℕ) (record : G.Record) :
      G.weight (early n) L.owner L.silence record = scale n * part n record := by
    rw [weight_silence_early (passage.delays n), Finset.mul_sum]
    refine Finset.sum_congr rfl fun prior _ => ?_
    split_ifs
    · rw [scaledTurn, mul_assoc]
    · rw [mul_zero]
  choose extra extraNonneg extraLe extraSum using fun n =>
    weight_silence_late (passage.delays n)
  have scaledLate (n : ℕ) (record : G.Record) : G.weight (late n) L.owner L.silence record =
      scale n * (part n record + extra n record / scale n) := by
    rw [extraSum, scaledEarly, mul_add]
    congr 1
    by_cases zero : scale n = 0
    · have none := extraLe n record
      rw [show G.mass (early n) L.owner L.turn = 0 from zero, mul_zero] at none
      rw [zero, zero_mul]
      exact le_antisymm none (extraNonneg n record)
    · rw [mul_div_cancel₀ _ zero]
  have ratioNonneg (n : ℕ) (record : G.Record) : 0 ≤ extra n record / scale n :=
    div_nonneg (extraNonneg n record) (mass_nonneg _ _ _)
  have ratioLe (n : ℕ) (record : G.Record) : extra n record / scale n ≤ rates n := by
    rcases (mass_nonneg (early n) L.owner L.turn).eq_or_lt with zero | positive
    · rw [show scale n = 0 from zero.symm, div_zero]
      exact (passage.delays n).positive.le
    · exact (div_le_iff₀ positive).mpr (extraLe n record)
  have emptyLate (n : ℕ) (zero : scale n = 0) (record : G.Record) :
      part n record + extra n record / scale n = 0 := by
    rw [empty n zero, zero, div_zero, add_zero]
  have partLimit (record : G.Record) :
      Tendsto (fun n => part n record) atTop (nhds (target record)) := by
    refine tendsto_finsetSum _ fun prior _ => ?_
    split_ifs
    · exact (passage.before.shares L.turn L.owner prior).mul
        ((passage.before.converges L.turn prior).toReal L.pass)
    · exact tendsto_const_nhds
  have lateLimit (record : G.Record) : Tendsto (fun n => part n record + extra n record / scale n)
      atTop (nhds (target record)) := by
    simpa using (partLimit record).add
      (squeeze_zero (ratioNonneg · record) (ratioLe · record) passage.vanishes)
  have termNonneg (record prior : G.Record) : 0 ≤ if L.quiet prior = record then
      belief L.turn L.owner prior * (table L.turn prior L.pass).toReal else 0 := by
    split_ifs
    · exact mul_nonneg (passage.before.belief_nonneg _ _ _) ENNReal.toReal_nonneg
    · exact le_rfl
  have targetNonneg (record : G.Record) : 0 ≤ target record :=
    Finset.sum_nonneg fun prior _ => termNonneg record prior
  have totalPositive : ∑ record, target record ≠ 0 := by
    obtain ⟨record, likely, used⟩ := expected
    refine (Finset.sum_pos' (fun other _ => targetNonneg other)
      ⟨L.quiet record, Finset.mem_univ _, ?_⟩).ne'
    refine Finset.sum_pos' (fun prior _ => termNonneg _ prior) ⟨record, Finset.mem_univ _, ?_⟩
    rw [ite_eq_left rfl]
    exact mul_pos likely
      (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used) (PMF.apply_ne_top _ _))
  funext record
  have first : Tendsto (fun n => G.share (late n) L.owner L.silence record) atTop
      (nhds (target record / ∑ other, target other)) := by
    simp only [fun n => share_of_scaled (scaledLate n) (emptyLate n) record]
    exact (lateLimit record).div (tendsto_finsetSum _ fun other _ => lateLimit other)
      totalPositive
  have second : Tendsto (fun n => G.share (early n) L.owner L.silence record) atTop
      (nhds (target record / ∑ other, target other)) := by
    simp only [fun n => share_of_scaled (scaledEarly n) (empty n) record]
    exact (partLimit record).div (tendsto_finsetSum _ fun other _ => partLimit other)
      totalPositive
  exact (tendsto_nhds_unique (passage.after.shares _ _ _) first).trans
    (tendsto_nhds_unique (passage.before.shares _ _ _) second).symm

theorem belief_silent (same : L.SilentSame early late) (expected : L.Expected table belief)
    {node : G.Node} (silent : L.place node = .silent) : belief' node = belief node := by
  funext who
  by_cases own : who = L.owner
  · subst own
    have after : belief' node L.owner = belief' L.silence L.owner := by
      funext record
      refine tendsto_nhds_unique (passage.after.shares _ _ _)
        ((passage.after.shares L.silence _ record).congr fun n => ?_)
      simp only [share, mass, weight_after_silence _ node silent]
    have before : belief node L.owner = belief L.silence L.owner := by
      funext record
      refine tendsto_nhds_unique (passage.before.shares _ _ _)
        ((passage.before.shares L.silence _ record).congr fun n => ?_)
      simp only [share, mass, weight_after_silence _ node silent]
    rw [after, before, passage.belief_silence expected]
  · funext record
    refine tendsto_nhds_unique (passage.after.shares _ _ _)
      ((passage.before.shares node who record).congr fun n => ?_)
    exact (congrFun (weight_silent (passage.delays n) (same n) own node silent).share record).symm

/-! ## Values -/

theorem limit_silent (same : L.SilentSame early late) (node : G.Node)
    (silent : L.place node = .silent) : limit node = table node := by
  funext record
  have along := passage.after.converges node record
  simp only [same _ node silent] at along
  exact along.unique (passage.before.converges node record)

/-- The value of a state before a failure is the one of the timely state, when
changed play after silence does not matter or cannot be reached. -/
theorem value_alive {f : G.State → ℝ}
    (forgets : ∀ node, L.place node = .late → G.Leaf node → ∀ records,
      f (L.base node, records) = f (node, records))
    {node : G.Node} (alive : ¬ L.Failed node) (other : node ≠ L.wait)
    (records : G.Player → G.Record)
    (reason : (∀ records, G.value limit f (L.silence, records) =
        G.value table f (L.silence, records)) ∨
      (¬ L.Expected table belief ∧ 0 < belief (L.base node) L.owner (records L.owner))) :
    G.value limit f (node, records) = G.value table f (L.base node, records) := by
  rcases plain_or_late alive with plain | late
  · rw [L.base_eq (by simp [plain])] at reason ⊢
    rcases reason with silence | ⟨surprise, likely⟩
    · exact value_plain passage.settles f (fun _ _ => True) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ records => silence records) node plain
        other records trivial
    · refine value_plain passage.settles f (fun node record => 0 < belief node L.owner record)
        (fun child entered apart record likely => ?_)
        (fun node record action child running acts used reached likely => ?_)
        (fun record likely used => absurd ⟨record, likely, used⟩ surprise) node plain other
        records likely
      · rwa [passage.before.belief_other entered apart]
      · rw [← acts] at likely ⊢
        exact passage.before.belief_own running likely used reached
  · exact value_late passage.settles forgets node late records

/-- Away from the two turns, an action scores the same as at the timely node. -/
theorem score_alive {f : G.State → ℝ}
    (forgets : ∀ node, L.place node = .late → G.Leaf node → ∀ records,
      f (L.base node, records) = f (node, records))
    {node : G.Node} (alive : ¬ L.Failed node) (running : ¬ G.Leaf node) (notWait : node ≠ L.wait)
    (reason : (∀ records, G.value limit f (L.silence, records) =
      G.value table f (L.silence, records)) ∨
        (¬ L.Expected table belief ∧ G.mover node ≠ L.owner))
    {record : G.Record} {action : G.Action} (offered : action ∈ G.menu node record)
    (elsewhere : node = L.turn → action ≠ L.pass) :
    G.score limit (belief' node) f node record action =
      G.score table (belief (L.base node)) f (L.base node) record action := by
  unfold score
  rw [passage.belief_before alive notWait, mover_base_of_alive alive]
  refine mean_congr fun records positive => ?_
  rw [← move_base_of_alive alive running notWait offered, expect_map]
  refine expect_congr_on_support fun child reached => ?_
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  have alive' : ¬ L.Failed child.1 := by
    unfold Failed at alive ⊢
    rwa [place_step entered parent notWait]
  have other : child.1 ≠ L.wait := fun second => by
    have first : node = L.turn := by rw [← parent, second, L.parent_wait]
    subst first
    exact elsewhere rfl (pass_of_wait offered (next := child.2) (by
      rwa [show (L.wait, child.2) = child from Prod.ext second.symm rfl])).2
  have same := passage.value_alive forgets alive' other (G.next (node, records) child).2
    (reason.imp_right fun ⟨surprise, apart⟩ => ⟨surprise, by
      obtain ⟨inside, above⟩ := base_step entered alive' (by rwa [parent])
      rw [parent] at above
      have apart' : G.mover (G.parent (L.base child.1)) ≠ L.owner := by
        rwa [above, mover_base_of_alive alive]
      rw [passage.before.belief_other inside apart', above]
      simp only [next, Function.update_of_ne (Ne.symm apart)]
      have weight := positive L.owner
      rw [focus_of_ne (Ne.symm apart)] at weight
      exact lt_of_le_of_ne (passage.before.belief_nonneg _ _ _) weight.symm⟩)
  refine same.trans ?_
  simp only [next, Function.comp_apply, Prod.map, id, mover_base_of_alive alive]

end Passage

end LateTurn

end RecordGame

end Vegas
