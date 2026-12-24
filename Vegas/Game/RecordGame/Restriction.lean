module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Equilibrium

@[expose] public section

/-! # The same game with a smaller menu

Removing entries from the menu leaves states, moves and information unchanged.
Values and reach weights of a table do not mention the menu, so they agree in
the two games. An equilibrium of the smaller game therefore gives tables and
limit beliefs that can be read in the larger one.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

/-- The game in which only some of the actions are offered. -/
@[reducible] def restrict (G : RecordGame) (fewer : G.Node → G.Record → Set G.Action)
    (sub : ∀ node record, fewer node record ⊆ G.menu node record)
    (nonempty : ∀ node record, (fewer node record).Nonempty) : RecordGame :=
  { G with
    menu := fewer
    menu_nonempty := nonempty
    enters := fun running offered reached => G.enters running (sub _ _ offered) reached
    held_own := fun running holds offered reached =>
      G.held_own running holds (sub _ _ offered) reached
    remembers := fun running holds holds' offered offered' reached reached' =>
      G.remembers running holds holds' (sub _ _ offered) (sub _ _ offered') reached reached' }

section Restrict

variable {G : RecordGame} {fewer : G.Node → G.Record → Set G.Action}
  {sub : ∀ node record, fewer node record ⊆ G.menu node record}
  {nonempty : ∀ node record, (fewer node record).Nonempty}

theorem legal_of_restrict {table : G.Table} (legal : (G.restrict fewer sub nonempty).Legal table) :
    G.Legal table :=
  fun node record action used => sub node record (legal node record action used)

theorem restrict_weightAt (table : G.Table) (who : G.Player) (length : ℕ) :
    ∀ node record, (G.restrict fewer sub nonempty).weightAt table who length node record =
      G.weightAt table who length node record := by
  induction length with
  | zero => exact fun _ _ => rfl
  | succ length ih =>
      intro node record
      simp only [weightAt, ih]

theorem restrict_weight (table : G.Table) (who : G.Player) (node : G.Node) :
    (G.restrict fewer sub nonempty).weight table who node = G.weight table who node :=
  funext fun record =>
    restrict_weightAt (fewer := fewer) (sub := sub) (nonempty := nonempty) table who _ node record

theorem restrict_mass (table : G.Table) (who : G.Player) (node : G.Node) :
    (G.restrict fewer sub nonempty).mass table who node = G.mass table who node := by
  unfold mass
  rw [restrict_weight]

theorem restrict_share (table : G.Table) (who : G.Player) (node : G.Node) :
    (G.restrict fewer sub nonempty).share table who node = G.share table who node := by
  unfold share
  rw [restrict_weight, restrict_mass]

theorem restrict_met {table : G.Table} {node : G.Node} {record : G.Record} :
    (G.restrict fewer sub nonempty).Met table node record ↔ G.Met table node record := by
  unfold Met
  simp only [restrict_weight, restrict_mass]

end Restrict

/-! ## Weights up to scale -/

section Scale

variable {G : RecordGame}

/-- A positive multiple. -/
def Proportional (first second : G.Record → ℝ) : Prop :=
  ∃ factor : ℝ, 0 < factor ∧ ∀ record, first record = factor * second record

theorem Proportional.refl (weights : G.Record → ℝ) : Proportional weights weights :=
  ⟨1, one_pos, fun _ => (one_mul _).symm⟩

theorem Proportional.positive {first second : G.Record → ℝ} (same : Proportional first second)
    (record : G.Record) : 0 < first record ↔ 0 < second record := by
  obtain ⟨factor, positive, scaled⟩ := same
  rw [scaled]
  exact mul_pos_iff_of_pos_left positive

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

end Scale

/-! ## Limit beliefs along the tree -/

section Limits

variable {G : RecordGame} {fewer : G.Node → G.Record → Set G.Action}
  {sub : ∀ node record, fewer node record ⊆ G.menu node record}
  {nonempty : ∀ node record, (fewer node record).Nonempty} {tables : ℕ → G.Table}
  {table : G.Table} {belief : G.Node → G.Law}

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
theorem Limit.of_restrict (limit : (G.restrict fewer sub nonempty).Limit tables table belief) :
    G.Approach tables table belief := by
  refine ⟨fun n => legal_of_restrict (limit.full n).legal, limit.converges,
    fun other who record => ?_⟩
  refine (limit.shares other who record).congr fun n => ?_
  exact congrFun (restrict_share (fewer := fewer) (sub := sub) (nonempty := nonempty)
    (tables n) who other) record

end Limits

end RecordGame

end Vegas
