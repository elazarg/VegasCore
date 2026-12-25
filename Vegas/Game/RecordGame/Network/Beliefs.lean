module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Network.Weights
public import Vegas.Game.RecordGame.Restriction

@[expose] public section

/-! # Beliefs over a network

The delays of `Vegas.RecordGame.Network.lag` do not depend on the record or on the action.
So an included message tells the others what the action tells them in the original game.

A failure can mean that the player was silent or that its message was lost. If the others
expect a failure, then the second case has probability 0 in the limit, and the failure
tells them what it tells them in the original game. If they do not expect it, or if they
saw a message, then the failure can carry another belief. Play after it has to be chosen
again (`Vegas.RecordGame.Network.Stray`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

variable {G : RecordGame}

variable {payoff : G.Player → G.State → ℝ} {D : G.Deadlines payoff}

variable (D) in
/-- A player that the others may expect at a turn sometimes fails there. -/
def Deadlines.Expected (table : G.Table) (belief : G.Node → G.Law) (node : G.Node) : Prop :=
  ∃ record, 0 < belief node (G.mover node) record ∧ D.pass ∈ (table node record).support

namespace Network

variable {N : Network D}

variable (N) in
/-- Somebody failed although nobody expected it, or after its message was seen. -/
def Stray (table : G.Table) (belief : G.Node → G.Law) : G.Node → N.Trail → Prop
  | _, [] => False
  | node, .wait _ :: trail => Stray table belief node trail
  | node, .done seen :: trail => Stray table belief (G.parent node) trail ∨
      (G.parent node ∈ D.timed ∧ node = D.fail (G.parent node) ∧
        (seen ≠ none ∨ ¬ D.Expected table belief (G.parent node)))

theorem clock_untimed {node : G.Node} {trail : N.Trail} (valid : N.Valid node trail)
    (untimed : node ∉ D.timed) : clock trail = 0 := by
  match trail, valid with
  | [], _ => rfl
  | .wait _ :: _, valid => exact absurd valid.2.1 untimed
  | .done _ :: _, _ => rfl

/-- At the first chance the mover has no pending message. -/
theorem carried_first {place : N.Node} {who : G.Player} {record : N.Record}
    (first : clock place.1.2 = 0) (holds : record ∈ possible place who) :
    carried place.1.1 record = none := by
  rw [carried_of_possible holds]
  cases sent : record.pending with
  | none => rfl
  | some message => exact absurd (holds.2.2 message sent).2.2.2 (by omega)

theorem hushed_first {trail : N.Trail} (first : clock trail = 0) : hushed trail = 1 := by
  match trail, first with
  | [], _ => rfl
  | .done _ :: _, _ => rfl

/-- Before the first chance nothing was sent. -/
theorem carriedWeight_first {table : G.Table} {rate : ℝ} {node : G.Node} {trail : N.Trail}
    (first : clock trail = 0) (record : G.Record) (f : Option N.Message → ℝ) :
    carriedWeight node trail table rate record f = f none := by
  have none (shown : Option N.Trace) (sent : ℕ) : afloat node shown sent trail = 0 :=
    afloat_early (by omega)
  simp only [carriedWeight, spread, none, hushed_first first, first, unsent, reserve, mul_zero,
    zero_mul, Finset.sum_const_zero, ite_self, expect_constant]
  ring

theorem tracked_first {table : G.Table} {rate : ℝ} {play : N.game.Table} {place : N.Node}
    {scale : ℝ} (legal : N.game.Legal play) (first : clock place.1.2 = 0)
    (scaled : ∀ g : G.Record → ℝ, N.game.tally play (G.mover place.1.1) place
      (fun record => g record.own) = scale * G.tally table (G.mover place.1.1) place.1.1 g) :
    Tracked table rate play scale place := by
  intro f
  refine (tally_congr legal fun record holds => ?_).trans
    ((scaled fun record => f record none).trans ?_)
  · rw [carried_first first holds]
  · simp only [carriedWeight_first first]

section Follow

variable {table : G.Table} {belief : G.Node → G.Law} {rate : ℝ} {positive : 0 < rate}
  {small : rate < 1} {play : N.game.Table}

/-- The weights at the end of a turn that is not a failure. -/
theorem scaled_step (legal : N.game.Legal play) (legal' : G.Legal table) {trail : N.Trail}
    {seen : Option N.Trace} {child : G.Node} (valid : N.Valid child (.done seen :: trail))
    (plays : play ⟨(G.parent child, trail), valid.2⟩ =
      N.lag table rate positive small ⟨(G.parent child, trail), valid.2⟩)
    (known : ∃ scale, 0 ≤ scale ∧
      Tracked table rate play scale ⟨(G.parent child, trail), valid.2⟩)
    (alive : G.parent child ∈ D.timed → child ≠ D.fail (G.parent child)) :
    Scaled table play (G.mover (G.parent child)) ⟨(child, .done seen :: trail), valid⟩ := by
  obtain ⟨scale, nonneg, tracked⟩ := known
  by_cases timed : G.parent child ∈ D.timed
  · exact scaled_sent positive small legal legal' nonneg valid timed (alive timed) plays tracked
  · have first := clock_untimed valid.2 timed
    refine scaled_plain legal' valid timed (fun record => ?_) ⟨scale, nonneg, fun g => ?_⟩
    · have idle : carried (G.parent child) record = none := by
        cases sent : carried (G.parent child) record with
        | none => rfl
        | some message => exact absurd (carried_eq_some.mp sent).2.1 timed
      rw [plays]
      simp only [lag, idle, timed, ite_false]
    · simpa only [carriedWeight_first first] using tracked fun record _ => g record

/-- Before a player has failed, its weights are those of the original game, up to a
scale. -/
theorem follows (legal : N.game.Legal play) (legal' : G.Legal table) {final : G.Table}
    (plays : ∀ place : N.Node, ¬ N.Stray final belief place.1.1 place.1.2 →
      play place = N.lag table rate positive small place) (trail : N.Trail) :
    ∀ (node : G.Node) (valid : N.Valid node trail), ¬ N.Stray final belief node trail →
      ∀ who ∉ D.gone node,
        ((who = G.mover node → clock trail = 0) →
          Scaled table play who ⟨(node, trail), valid⟩) ∧
        (who = G.mover node → ∃ scale, 0 ≤ scale ∧
          Tracked table rate play scale ⟨(node, trail), valid⟩) := by
  have start {node : G.Node} {trail : N.Trail} (valid : N.Valid node trail)
      (first : clock trail = 0) (scaled : Scaled table play (G.mover node) ⟨(node, trail), valid⟩) :
      ∃ scale, 0 ≤ scale ∧ Tracked table rate play scale ⟨(node, trail), valid⟩ := by
    obtain ⟨scale, nonneg, scaled⟩ := scaled
    exact ⟨scale, nonneg, tracked_first legal first scaled⟩
  induction trail with
  | nil =>
      intro node valid _ who _
      have scaled : Scaled table play who ⟨(node, []), valid⟩ := by
        obtain rfl : node = G.root := valid
        exact ⟨1, zero_le_one, fun g => (tally_root (G := N.game) play who _).trans
          ((tally_root table who g).symm.trans (one_mul _).symm)⟩
      exact ⟨fun _ => scaled, fun acts => start valid rfl (acts ▸ scaled)⟩
  | cons step trail ih =>
      intro node valid path who here
      match step, valid with
      | .wait seen, valid =>
          obtain ⟨others, own⟩ := ih node valid.1 path who here
          refine ⟨fun first => ?_, fun acts => ?_⟩
          · have other : who ≠ G.mover node := fun acts => absurd (first acts) (Nat.succ_ne_zero _)
            obtain ⟨scale, nonneg, scaled⟩ := others fun acts => absurd acts other
            exact ⟨scale, nonneg, fun g => (tally_other (G := N.game) play
              (node := (⟨(node, .wait seen :: trail), valid⟩ : N.Node))
              (fun same => by simp at same) (Ne.symm other) _).trans (scaled g)⟩
          · obtain ⟨scale, nonneg, tracked⟩ := own acts
            exact ⟨scale, nonneg, tally_wait positive small legal valid
              (plays ⟨(node, trail), valid.1⟩ path) tracked⟩
      | .done seen, valid =>
          have before : ¬ N.Stray final belief (G.parent node) trail := fun stray =>
            path (.inl stray)
          obtain ⟨others, own⟩ := ih (G.parent node) valid.2 before who fun gone =>
            here (D.gone_child valid.1 gone)
          have scaled : Scaled table play who ⟨(node, .done seen :: trail), valid⟩ := by
            by_cases acts : who = G.mover (G.parent node)
            · subst acts
              refine scaled_step (positive := positive) (small := small) legal legal' valid
                (plays ⟨(G.parent node, trail), valid.2⟩ before) (own rfl) fun timed failed => ?_
              have gone := D.gone_fail timed
              rw [← failed] at gone
              exact here gone
            · obtain ⟨scale, nonneg, scaled⟩ := others fun same => absurd same acts
              refine ⟨scale, nonneg, fun g => ?_⟩
              rw [tally_other table valid.1 (Ne.symm acts)]
              exact (tally_other (G := N.game) play
                (node := (⟨(node, .done seen :: trail), valid⟩ : N.Node))
                (fun same => by simp at same) (Ne.symm acts) _).trans (scaled g)
          exact ⟨fun _ => scaled, fun acts => start valid rfl (acts ▸ scaled)⟩

end Follow

/-! ## Limits -/

variable (N) in
/-- Tables of the original game with their delayed versions, and the limits. -/
structure Passage (early : ℕ → G.Table) (late : ℕ → N.game.Table) (table : G.Table)
    (limit : N.game.Table) (belief : G.Node → G.Law) (belief' : N.Node → N.game.Law)
    (rates : ℕ → ℝ) : Prop where
  before : G.Limit early table belief
  after : N.game.Limit late limit belief'
  positive : ∀ n, 0 < rates n
  small : ∀ n, rates n < 1
  vanishes : Tendsto rates atTop (nhds 0)
  lags : ∀ n (place : N.Node), ¬ N.Stray table belief place.1.1 place.1.2 →
    late n place = N.lag (early n) (rates n) (positive n) (small n) place
  settles : ∀ place : N.Node, ¬ N.Stray table belief place.1.1 place.1.2 →
    limit place = N.settle table place

/-- What the others learn from a failure, if a small share of lost messages looks the same. -/
theorem tendsto_failed {early : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}
    (limit : G.Limit early table belief) {node : G.Node}
    (expected : D.Expected table belief node) {rates : ℕ → ℝ}
    (vanishes : Tendsto rates atTop (nhds 0)) {extra : ℕ → G.Record → ℝ}
    (nonneg : ∀ n record, 0 ≤ extra n record) (small : ∀ n record, extra n record ≤ rates n)
    {total : ℕ → (G.Record → ℝ) → ℝ} {scale : ℕ → ℝ} (nonzero : ∀ n, scale n ≠ 0)
    (mass : ∀ n, G.mass (early n) (G.mover node) node ≠ 0)
    (formula : ∀ n g, total n g = scale n * G.tally (early n) (G.mover node) node fun record =>
      ((early n node record D.pass).toReal + extra n record) * g (D.quiet node record))
    (g : G.Record → ℝ) :
    Tendsto (fun n => total n g / total n fun _ => 1) atTop (nhds
      ((∑ record, belief node (G.mover node) record *
          ((table node record D.pass).toReal * g (D.quiet node record))) /
        ∑ record, belief node (G.mover node) record * (table node record D.pass).toReal)) := by
  let part (g : G.Record → ℝ) (n : ℕ) : ℝ := ∑ record,
    G.share (early n) (G.mover node) node record *
      (((early n node record D.pass).toReal + extra n record) * g (D.quiet node record))
  have converges (g : G.Record → ℝ) : Tendsto (part g) atTop (nhds
      (∑ record, belief node (G.mover node) record *
        ((table node record D.pass).toReal * g (D.quiet node record)))) := by
    refine tendsto_finsetSum _ fun record _ => (limit.shares _ _ _).mul (Tendsto.mul_const _ ?_)
    simpa using ((limit.converges node record).toReal D.pass).add
      (squeeze_zero (nonneg · record) (small · record) vanishes)
  have positive : 0 < ∑ record, belief node (G.mover node) record *
      (table node record D.pass).toReal := by
    obtain ⟨record, likely, used⟩ := expected
    exact Finset.sum_pos' (fun other _ => mul_nonneg (limit.approach.belief_nonneg _ _ _)
      ENNReal.toReal_nonneg) ⟨record, Finset.mem_univ _, mul_pos likely
        (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used) (PMF.apply_ne_top _ _))⟩
  have whole := converges fun _ => 1
  simp only [mul_one] at whole
  refine ((converges g).div whole positive.ne').congr fun n => ?_
  have scaled (g : G.Record → ℝ) :
      total n g = scale n * G.mass (early n) (G.mover node) node * part g n := by
    rw [formula, mul_assoc]
    congr 1
    simp only [part, tally, RecordGame.share, Finset.mul_sum]
    refine Finset.sum_congr rfl fun record _ => ?_
    have := mass n
    field_simp
  rw [scaled, scaled, mul_div_mul_left _ _ (mul_ne_zero (nonzero n) (mass n))]
  rfl

namespace Passage

variable {early : ℕ → G.Table} {late : ℕ → N.game.Table} {table : G.Table} {limit : N.game.Table}
  {belief : G.Node → G.Law} {belief' : N.Node → N.game.Law} {rates : ℕ → ℝ}
  (passage : N.Passage early late table limit belief belief' rates)

include passage

theorem follows (n : ℕ) {place : N.Node} (path : ¬ N.Stray table belief place.1.1 place.1.2)
    {who : G.Player} (here : who ∉ D.gone place.1.1) :
    ((who = G.mover place.1.1 → clock place.1.2 = 0) → Scaled (early n) (late n) who place) ∧
      (who = G.mover place.1.1 → ∃ scale, 0 ≤ scale ∧
        Tracked (early n) (rates n) (late n) scale place) :=
  Network.follows (passage.after.full n).legal (passage.before.full n).legal (passage.lags n)
    place.1.2 place.1.1 place.2 path who here

/-- Weights with the same proportions give the same belief about the record in the game. -/
theorem belief_of_scaled {place : N.Node} {who : G.Player}
    (scaled : ∀ n, Scaled (early n) (late n) who place)
    (positive : ∀ n, 0 < N.game.mass (late n) who place) (g : G.Record → ℝ) :
    ∑ record, belief' place who record * g record.own =
      ∑ record, belief place.1.1 who record * g record := by
  refine tendsto_nhds_unique (passage.after.average who place fun record => g record.own)
    ((passage.before.average who place.1.1 g).congr fun n => ?_)
  obtain ⟨scale, _, same⟩ := scaled n
  have total : N.game.mass (late n) who place = scale * G.mass (early n) who place.1.1 :=
    (tally_one (G := N.game) (late n) who place).symm.trans
      ((same fun _ => 1).trans (congrArg (scale * ·) (tally_one _ _ _)))
  have nonzero : scale ≠ 0 := fun zero => by
    have := positive n
    rw [total, zero, zero_mul] at this
    exact lt_irrefl _ this
  rw [same, total, mul_div_mul_left _ _ nonzero]

/-- **Beliefs about the record in the game are those of the original game.** For the mover this
holds before it could send a message at the current turn. -/
theorem belief_own (trail : N.Trail) : ∀ (node : G.Node) (valid : N.Valid node trail),
    ¬ N.Stray table belief node trail → ∀ who, (who = G.mover node → clock trail = 0) →
      (∀ n, 0 < N.game.mass (late n) who ⟨(node, trail), valid⟩) → ∀ g : G.Record → ℝ,
        ∑ record, belief' ⟨(node, trail), valid⟩ who record * g record.own =
          ∑ record, belief node who record * g record := by
  induction trail with
  | nil =>
      intro node valid _ who _ positive g
      obtain rfl : node = G.root := valid
      exact passage.belief_of_scaled (place := ⟨(G.root, []), rfl⟩)
        (fun n => ⟨1, zero_le_one, fun g => (tally_root (G := N.game) _ who _).trans
          ((tally_root (early n) who g).symm.trans (one_mul _).symm)⟩) positive g
  | cons step trail ih =>
      intro node valid path who first positive g
      match step, valid with
      | .wait seen, valid =>
          have other : who ≠ G.mover node := fun acts =>
            absurd (first acts) (Nat.succ_ne_zero _)
          have entered : (⟨(node, .wait seen :: trail), valid⟩ : N.Node) ≠ N.game.root :=
            fun same => by simp at same
          have apart : N.game.mover (N.game.parent ⟨(node, .wait seen :: trail), valid⟩) ≠ who :=
            Ne.symm other
          have before (n : ℕ) : 0 < N.game.mass (late n) who ⟨(node, trail), valid.1⟩ :=
            (positive n).trans_eq (mass_other (G := N.game) _ entered apart)
          rw [passage.after.approach.belief_other entered apart]
          exact ih node valid.1 path who (fun acts => absurd acts other) before g
      | .done seen, valid =>
          have entered : (⟨(node, .done seen :: trail), valid⟩ : N.Node) ≠ N.game.root :=
            fun same => by simp at same
          have before : ¬ N.Stray table belief (G.parent node) trail := fun stray =>
            path (.inl stray)
          by_cases acts : who = G.mover (G.parent node)
          swap
          · have earlier (n : ℕ) :
                0 < N.game.mass (late n) who ⟨(G.parent node, trail), valid.2⟩ :=
              (positive n).trans_eq (mass_other (G := N.game) _ entered (Ne.symm acts))
            rw [passage.after.approach.belief_other entered (Ne.symm acts),
              passage.before.approach.belief_other valid.1 (Ne.symm acts)]
            exact ih (G.parent node) valid.2 before who (fun same => absurd same acts) earlier g
          subst acts
          have tracked (n : ℕ) := (passage.follows n (place := ⟨(G.parent node, trail), valid.2⟩)
            before (D.gone_mover (running_iff.mpr ⟨node, valid.1, rfl⟩))).2 rfl
          have full (n : ℕ) := passage.before.full n
          by_cases failed : G.parent node ∈ D.timed ∧ node = D.fail (G.parent node)
          swap
          · exact passage.belief_of_scaled (place := ⟨(node, .done seen :: trail), valid⟩)
              (fun n => scaled_step (passage.after.full n).legal (full n).legal valid
                (passage.lags n _ before) (tracked n) fun timed same => failed ⟨timed, same⟩)
              positive g
          obtain ⟨timed, fails⟩ := failed
          simp only [Stray, not_or, not_and, not_not] at path
          obtain ⟨unseen, expected⟩ := path.2 timed fails
          subst unseen
          choose scale nonneg track using tracked
          choose factor _ extra extraNonneg extraSmall late' using fun n =>
            exists_scale_failed (passage.positive n) (passage.small n)
              (passage.after.full n).legal (nonneg n) valid timed fails (full n).legal
              (passage.lags n _ before) (track n)
          have formula (n : ℕ) (g : G.Record → ℝ) : G.tally (early n) (G.mover (G.parent node))
              node g = 1 * G.tally (early n) (G.mover (G.parent node)) (G.parent node)
                fun record => ((early n (G.parent node) record D.pass).toReal + 0) *
                  g (D.quiet (G.parent node) record) := by
            classical
            rw [tally_own _ valid.1, one_mul]
            refine congrArg (G.tally _ _ _) (funext fun record => ?_)
            rw [add_zero, ← expect_ite_eq]
            refine expect_congr_on_support fun action used => ?_
            by_cases passes : D.pass = action
            · rw [ite_eq_left passes, ← passes, D.move_pass timed, expect_pure,
                ite_eq_left fails.symm]
            · rw [ite_eq_right passes]
              exact (expect_congr_on_support fun next reached => ite_eq_right fun same =>
                D.act_ne_fail timed ((full n).legal _ _ _ used) (Ne.symm passes) reached
                  (same.trans fails)).trans (expect_constant _ 0)
          have reached (n : ℕ) : G.mass (early n) (G.mover (G.parent node)) (G.parent node) ≠ 0 ∧
              factor n ≠ 0 := by
            have whole := (tally_one (G := N.game) _ _ _).symm.trans (late' n fun _ => 1)
            refine ⟨fun empty => (positive n).ne' (whole.trans ?_), fun zero =>
              (positive n).ne' (whole.trans ?_)⟩
            · rw [tally_eq_zero empty, mul_zero]
            · rw [zero, zero_mul]
          have first := tendsto_failed passage.before expected passage.vanishes
            (total := fun n g => N.game.tally (late n) (G.mover (G.parent node))
              ⟨(node, .done none :: trail), valid⟩ fun record => g record.own)
            extraNonneg extraSmall (fun n => (reached n).2) (fun n => (reached n).1) late' g
          have second := tendsto_failed passage.before expected passage.vanishes
            (total := fun n g => G.tally (early n) (G.mover (G.parent node)) node g)
            (extra := fun _ _ => 0) (fun _ _ => le_rfl) (fun n _ => (passage.positive n).le)
            (fun _ => one_ne_zero) (fun n => (reached n).1) formula g
          refine (tendsto_nhds_unique (passage.after.average _ _ fun record => g record.own)
            (first.congr fun n => ?_)).trans
              (tendsto_nhds_unique (passage.before.average _ _ g) (second.congr fun n => ?_)).symm
          · exact congrArg (_ / ·) (tally_one (G := N.game) _ _ _)
          · exact congrArg (_ / ·) (tally_one _ _ _)

/-! ## Reached information sets -/

theorem weight_read (n : ℕ) {who : G.Player} (trail : N.Trail) : ∀ (node : G.Node)
    (valid : N.Valid node trail) (record : N.Record),
      0 < N.game.weight (late n) who ⟨(node, trail), valid⟩ record →
        0 < G.weight (early n) who node record.own := by
  induction trail with
  | nil =>
      intro node valid record positive
      obtain rfl : node = G.root := valid
      have start := weight_root (G := N.game) (late n) who record
      rw [weight_root]
      split_ifs with same
      · exact one_pos
      · refine absurd (positive.trans_eq start) ?_
        rw [ite_eq_right fun equal => same (congrArg Record.own equal)]
        exact lt_irrefl _
  | cons step trail ih =>
      intro node valid record positive
      have entered : (⟨(node, step :: trail), valid⟩ : N.Node) ≠ N.game.root :=
        fun same => by simp at same
      by_cases acts : N.game.mover (N.game.parent ⟨(node, step :: trail), valid⟩) = who
      · subst acts
        obtain ⟨prior, choice, earlier, chosen, reached⟩ := exists_prior entered positive
        have offered := (passage.after.full n).legal _ _ _ chosen
        have running := running_of_child ⟨(⟨(node, step :: trail), valid⟩ : N.Node), entered, rfl⟩
        have earlier' : 0 < G.weight (early n)
            (G.mover (Network.before ⟨(node, step :: trail), valid⟩).1.1)
            (Network.before ⟨(node, step :: trail), valid⟩).1.1 prior.own := by
          match step, valid with
          | .wait _, valid => exact ih _ valid.1 _ earlier
          | .done _, valid => exact ih _ valid.2 _ earlier
        rcases move_cases running offered reached with
          ⟨message, next, _, sends, possible, _, same⟩ |
          ⟨timed, message, _, ⟨_, same⟩ | ⟨_, same⟩⟩
        · obtain ⟨here, rfl⟩ := Prod.mk.inj same
          obtain rfl : node = next.1 := congrArg (fun place : N.Node => place.1.1) here
          exact weight_child_pos (passage.before.full n) running earlier' sends.1 possible
        · obtain ⟨here, rfl⟩ := Prod.mk.inj same
          exact earlier'.trans_eq (congrArg (fun place : N.Node =>
            G.weight (early n) _ place.1.1 prior.own) here).symm
        · obtain ⟨here, rfl⟩ := Prod.mk.inj same
          have positive := weight_child_pos (passage.before.full n) running earlier'
            (D.pass_offered timed _) (child := (D.fail _, D.quiet _ prior.own)) (by
              rw [D.move_pass timed, PMF.mem_support_pure_iff])
          exact positive.trans_eq (congrArg (fun place : N.Node =>
            G.weight (early n) _ place.1.1 (D.quiet _ prior.own)) here).symm
      · have earlier := positive.trans_eq
          (congrFun (weight_other (G := N.game) (late n) entered acts) record)
        match step, valid with
        | .wait _, valid => exact ih _ valid.1 _ earlier
        | .done _, valid =>
            rw [weight_other _ valid.1 acts]
            exact ih _ valid.2 _ earlier

theorem met_read (n : ℕ) {place : N.Node} {record : N.Record}
    (met : N.game.Met (late n) place record) : G.Met (early n) place.1.1 record.own := by
  refine ⟨passage.weight_read n place.1.2 place.1.1 place.2 record met.1, fun who => ?_⟩
  obtain ⟨other, likely⟩ := exists_weight (met.2 who)
  exact (passage.weight_read n place.1.2 place.1.1 place.2 other likely).trans_le
    (weight_le_mass _ _ _ _)

/-- Records that are possible in the limit are possible in the original game, and nobody but the
mover has a pending message. -/
theorem likely_read {place : N.Node} (path : ¬ N.Stray table belief place.1.1 place.1.2)
    {who : G.Player} (first : who = G.mover place.1.1 → clock place.1.2 = 0)
    (positive : ∀ n, 0 < N.game.mass (late n) who place) {record : N.Record}
    (likely : 0 < belief' place who record) :
    0 < belief place.1.1 who record.own ∧ record.pending = none := by
  have holds := passage.after.held likely
  constructor
  · have own := passage.belief_own place.1.2 place.1.1 place.2 path who first positive
      fun other => if other = record.own then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at own
    rw [← own]
    refine Finset.sum_pos' (fun other _ => ?_) ⟨record, Finset.mem_univ _, by simpa using likely⟩
    split_ifs
    · exact passage.after.approach.belief_nonneg _ _ _
    · exact le_rfl
  · cases sent : record.pending with
    | none => rfl
    | some message =>
        obtain ⟨acts, _, _, earlier⟩ := holds.2.2 message sent
        exact absurd earlier (by simp [first acts])

end Passage

end Network

end RecordGame

end Vegas
