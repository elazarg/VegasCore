module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Weights

@[expose] public section

/-! # Beliefs with a late turn

Along delayed tables whose delayed share vanishes, the limit beliefs at a node
before a failure are those of the smaller game at its timely node. After a
silence that the smaller game expects, the beliefs are also unchanged, because
lost actions become negligible next to silence.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

/-! ## Forbidden actions do not change the weights of a table -/

section Forbid

variable {G : RecordGame} {node : G.Node} {only : G.Action}
  (offered : ∀ record, only ∈ G.menu node record)

theorem forbid_weightAt (table : G.Table) (who : G.Player) (length : ℕ) :
    ∀ other record, (G.forbid node only offered).weightAt table who length other record =
      G.weightAt table who length other record := by
  induction length with
  | zero => exact fun _ _ => rfl
  | succ length ih =>
      intro other record
      simp only [weightAt, ih]

theorem forbid_weight (table : G.Table) (who : G.Player) (other : G.Node) :
    (G.forbid node only offered).weight table who other = G.weight table who other :=
  funext fun record => forbid_weightAt offered table who _ other record

theorem forbid_mass (table : G.Table) (who : G.Player) (other : G.Node) :
    (G.forbid node only offered).mass table who other = G.mass table who other := by
  unfold mass
  rw [forbid_weight]

theorem forbid_share (table : G.Table) (who : G.Player) (other : G.Node) :
    (G.forbid node only offered).share table who other = G.share table who other := by
  unfold share
  rw [forbid_weight, forbid_mass]

end Forbid

/-! ## Limit beliefs along the tree -/

section Limits

variable {G : RecordGame} {tables : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}

variable (G) in
/-- Tables with their limit and the limit of the record shares. Unlike in
`Limit`, some offered actions may be missing. -/
structure Approach (tables : ℕ → G.Table) (table : G.Table) (belief : G.Node → G.Law) :
    Prop where
  legal : ∀ n, G.Legal (tables n)
  converges : ∀ node record,
    PMFConvergesPointwise (fun n => tables n node record) (table node record)
  shares : ∀ node who record,
    Tendsto (fun n => G.share (tables n) who node record) atTop (nhds (belief node who record))

theorem Limit.approach (limit : G.Limit tables table belief) : G.Approach tables table belief :=
  ⟨fun n => (limit.full n).legal, limit.converges, limit.shares⟩

theorem Approach.legal_limit (limit : G.Approach tables table belief) : G.Legal table := by
  intro node record action chosen
  by_contra absent
  have zero (n : ℕ) : tables n node record action = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun used => absent (limit.legal n _ _ _ used)
  have converges := limit.converges node record action
  simp only [zero] at converges
  exact (PMF.mem_support_iff _ _).mp chosen (tendsto_nhds_unique converges tendsto_const_nhds)

theorem Approach.belief_nonneg (limit : G.Approach tables table belief) (node : G.Node)
    (who : G.Player) (record : G.Record) : 0 ≤ belief node who record :=
  ge_of_tendsto' (limit.shares node who record) fun _ => share_nonneg _ _ _ _

/-- Limit shares of a reachable node add up to one. -/
theorem Approach.total (limit : G.Approach tables table belief) {node : G.Node} {who : G.Player}
    (positive : ∀ n, 0 < G.mass (tables n) who node) : ∑ record, belief node who record = 1 :=
  tendsto_nhds_unique (tendsto_finsetSum _ fun record _ => limit.shares node who record)
    (tendsto_const_nhds.congr fun n => (sum_share _ (positive n)).symm)

theorem Approach.belief_root (limit : G.Approach tables table belief) (who : G.Player) :
    belief G.root who (G.start who) = 1 := by
  refine tendsto_nhds_unique (limit.shares G.root who (G.start who)) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  simp [share, mass, weight_root]

/-- A move of another player says nothing about a player's record. -/
theorem Approach.belief_other (limit : G.Approach tables table belief) {who : G.Player}
    {node : G.Node} (entered : node ≠ G.root)
    (other : G.mover (G.parent node) ≠ who) : belief node who = belief (G.parent node) who := by
  funext record
  refine tendsto_nhds_unique (limit.shares node who record) ?_
  refine (limit.shares (G.parent node) who record).congr fun n => ?_
  simp only [share, mass, weight_other _ entered other]

/-- A record that is not ruled out stays so after its own likely moves. -/
theorem Approach.belief_own (limit : G.Approach tables table belief) {node : G.Node}
    (running : ¬ G.Leaf node) {record : G.Record} {action : G.Action} {child : G.Node × G.Record}
    (likely : 0 < belief node (G.mover node) record) (used : action ∈ (table node record).support)
    (reached : child ∈ (G.move node record action).support) :
    0 < belief child.1 (G.mover node) child.2 := by
  have offered := limit.legal_limit _ _ _ used
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  have positive : 0 < belief node (G.mover node) record *
      ((table node record action).toReal * (G.move node record action child).toReal) :=
    mul_pos likely (mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used) (PMF.apply_ne_top _ _))
      (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp reached) (PMF.apply_ne_top _ _)))
  refine positive.trans_le (le_of_tendsto_of_tendsto
    ((limit.shares node _ record).mul (((limit.converges node record).toReal action).mul_const _))
    (limit.shares child.1 _ child.2) (Eventually.of_forall fun n => ?_))
  have grows := weight_child_ge (tables n) (record := record) (action := action) entered parent
  have shrinks := parent ▸ mass_child_le (tables n) (G.mover node) entered
  have nonneg := mul_nonneg (weight_nonneg (tables n) (G.mover node) node record)
    (mul_nonneg (ENNReal.toReal_nonneg (a := tables n node record action))
      (ENNReal.toReal_nonneg (a := G.move node record action child)))
  simp only [share]
  rw [div_mul_eq_mul_div]
  rcases (mass_nonneg (tables n) (G.mover node) child.1).eq_or_lt with zero | positive
  · have none := le_antisymm (grows.trans ((weight_le_mass (tables n) (G.mover node) child.1
      child.2).trans_eq zero.symm)) nonneg
    rw [none, zero_div]
    exact div_nonneg (weight_nonneg _ _ _ _) (mass_nonneg _ _ _)
  · exact div_le_div₀ (weight_nonneg _ _ _ _) grows positive shrinks

/-- A limit of the smaller game, seen in the larger one. -/
theorem Limit.of_forbid {node : G.Node} {only : G.Action}
    (offered : ∀ record, only ∈ G.menu node record)
    (limit : (G.forbid node only offered).Limit tables table belief)
    (legal : ∀ n, G.Legal (tables n)) : G.Approach tables table belief := by
  refine ⟨legal, limit.converges, fun other who record => ?_⟩
  refine (limit.shares other who record).congr fun n => ?_
  exact congrFun (forbid_share offered (tables n) who other) record

end Limits

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

theorem Proportional.share {table table' : G.Table} {who : G.Player} {node node' : G.Node}
    (same : Proportional (G.weight table who node) (G.weight table' who node')) :
    G.share table who node = G.share table' who node' := by
  obtain ⟨factor, positive, scaled⟩ := same
  funext record
  simp only [RecordGame.share, mass, scaled, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ positive.ne'

theorem Proportional.mass {table table' : G.Table} {who : G.Player} {node node' : G.Node}
    (same : Proportional (G.weight table who node) (G.weight table' who node')) :
    0 < G.mass table who node ↔ 0 < G.mass table' who node' := by
  obtain ⟨factor, positive, scaled⟩ := same
  simp only [RecordGame.mass, scaled, ← Finset.mul_sum]
  exact mul_pos_iff_of_pos_left positive

/-! ## Weights after a silence -/

/-- A silent node other than the first one lies below a silent node. -/
theorem silent_parent {node : G.Node} (silent : L.place node = .silent) (other : node ≠ L.silence) :
    node ≠ G.root ∧ G.parent node ≠ L.wait ∧ L.place (G.parent node) = .silent := by
  have entered : node ≠ G.root := fun same => by simp [same, L.place_root] at silent
  have after : G.parent node ≠ L.wait := fun same => by
    rcases L.place_after entered same other with late | lost <;> simp_all
  exact ⟨entered, after, by rw [← L.place_child entered after, silent]⟩

theorem silent_mover {node : G.Node} (entered : node ≠ G.root)
    (silent : L.place (G.parent node) = .silent) : G.mover (G.parent node) ≠ L.owner :=
  L.owner_out (.inl silent) (running_iff.mpr ⟨node, entered, rfl⟩)

/-- The owner's weights do not change after its silence. -/
theorem weight_after_silence (table : G.Table) (node : G.Node) :
    L.place node = .silent → G.weight table L.owner node = G.weight table L.owner L.silence := by
  refine parent_induction G (motive := fun node => L.place node = .silent →
    G.weight table L.owner node = G.weight table L.owner L.silence) (fun silent => ?_)
    (fun node entered ih silent => ?_) node
  · simp [L.place_root] at silent
  · by_cases first : node = L.silence
    · rw [first]
    · obtain ⟨-, -, before⟩ := silent_parent silent first
      rw [weight_other table entered (silent_mover entered before), ih before]

variable {early late : G.Table} {rate : ℝ}

/-- The others' weights do not change if they play the same after silence. -/
theorem weight_silent (delays : L.Delays early late rate)
    (same : ∀ node, L.place node = .silent → late node = early node) {who : G.Player}
    (other : who ≠ L.owner) (node : G.Node) :
    L.place node = .silent → Proportional (G.weight late who node) (G.weight early who node) := by
  refine parent_induction G (motive := fun node => L.place node = .silent →
    Proportional (G.weight late who node) (G.weight early who node)) (fun silent => ?_)
    (fun node entered ih silent => ?_) node
  · simp [L.place_root] at silent
  · by_cases first : node = L.silence
    · subst first
      have apart : G.mover (G.parent L.silence) ≠ who := by
        rw [L.parent_silence, L.mover_wait]
        exact other.symm
      rw [weight_other late entered apart, weight_other early entered apart, L.parent_silence]
      have before := weight_base delays who L.wait not_failed_wait fun _ => other
      rwa [base_wait] at before
    · obtain ⟨-, -, inside⟩ := silent_parent silent first
      obtain ⟨factor, positive, scaled⟩ := ih inside
      refine ⟨factor, positive, fun record => ?_⟩
      by_cases own : G.mover (G.parent node) = who
      · subst own
        rw [weight_own late entered, weight_own early entered, Finset.mul_sum, same _ inside]
        exact Finset.sum_congr rfl fun prior _ => by rw [scaled, mul_assoc]
      · rw [weight_other late entered own, weight_other early entered own, scaled]

/-- The probability that silence leads to a record. -/
private theorem silence_apply (prior record : G.Record) :
    (G.move L.wait prior L.pass (L.silence, record)).toReal =
      if L.quiet prior = record then 1 else 0 := by
  rw [L.move_silent, PMF.pure_apply]
  by_cases same : L.quiet prior = record
  · simp [same]
  · simp [same, Ne.symm same]

/-- In the smaller game the owner is silent when it passes. -/
theorem weight_silence_early (delays : L.Delays early late rate) (record : G.Record) :
    G.weight early L.owner L.silence record = ∑ prior, if L.quiet prior = record then
      G.weight early L.owner L.turn prior * (early L.turn prior L.pass).toReal else 0 := by
  have step := weight_own early L.silence_ne_root record
  rw [L.parent_silence, L.mover_wait] at step
  refine step.trans (Finset.sum_congr rfl fun prior _ => ?_)
  change G.weight early L.owner L.wait prior * _ = _
  rw [weight_passed delays.legal, delays.silent, expect_pure, silence_apply]
  split_ifs <;> simp

/-- Lost actions add at most the delayed share to the weight of silence. -/
theorem weight_silence_late (delays : L.Delays early late rate) (record : G.Record) :
    ∃ extra, 0 ≤ extra ∧ extra ≤ rate * G.mass early L.owner L.turn ∧
      G.weight late L.owner L.silence record =
        G.weight early L.owner L.silence record + extra := by
  classical
  have turnSame (prior : G.Record) : G.weight late L.owner L.turn prior =
      G.weight early L.owner L.turn prior := weight_turn_eq delays L.owner prior
  let lost (prior : G.Record) : ℝ := ∑ action, if action = L.pass then 0 else
    (early L.turn prior action).toReal * (G.move L.wait prior action (L.silence, record)).toReal
  have lostNonneg (prior : G.Record) : 0 ≤ lost prior := Finset.sum_nonneg fun action _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have lostLe (prior : G.Record) : lost prior ≤ 1 := by
    calc lost prior ≤ ∑ action, (early L.turn prior action).toReal * 1 := by
          refine Finset.sum_le_sum fun action _ => ?_
          split_ifs
          · exact mul_nonneg ENNReal.toReal_nonneg zero_le_one
          · exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal zero_le_one
              ((PMF.coe_le_one _ _).trans_eq ENNReal.ofReal_one.symm)) ENNReal.toReal_nonneg
      _ = 1 := by rw [← expect_eq_sum, expect_constant]
  refine ⟨rate * ∑ prior, G.weight early L.owner L.turn prior * lost prior,
    mul_nonneg delays.positive.le (Finset.sum_nonneg fun prior _ =>
      mul_nonneg (weight_nonneg _ _ _ _) (lostNonneg prior)),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun prior _ =>
      mul_le_of_le_one_right (weight_nonneg _ _ _ _) (lostLe prior)) delays.positive.le, ?_⟩
  have step := weight_own late L.silence_ne_root record
  rw [L.parent_silence, L.mover_wait] at step
  change G.weight late L.owner L.silence record = _ at step
  rw [step, weight_silence_early delays, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun prior _ => ?_
  change G.weight late L.owner L.wait prior * _ = _
  rw [weight_passed delays.legal_late, turnSame, mul_assoc, expect_eq_sum, Finset.mul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ L.pass), ← mul_assoc, delays.wait_pass,
    silence_apply]
  have rest : ∑ action ∈ Finset.univ.erase L.pass, (late L.turn prior L.pass).toReal *
      ((late L.wait prior action).toReal *
        (G.move L.wait prior action (L.silence, record)).toReal) = rate * lost prior := by
    simp only [lost]
    rw [← Finset.add_sum_erase Finset.univ (fun action => if action = L.pass then (0 : ℝ) else _)
      (Finset.mem_univ L.pass), ite_eq_left rfl, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun action member => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase member), ← mul_assoc,
      delays.wait_act prior action (Finset.ne_of_mem_erase member), mul_assoc]
  rw [rest]
  split_ifs <;> ring

end LateTurn

end RecordGame

end Vegas
