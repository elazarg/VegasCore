module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.StateKernel
public import GameTheoryExtensions.Analysis.Protocol.ConsistencyCompletion
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Games with a public history and private records

A play of a record game moves through a finite tree of public nodes. Beside the
node, which everyone sees, each player keeps a private record. At a node one
player moves. The move may change the node and the mover's own record, with
probabilities that depend only on the node, that record and the action.

Drawing a private input, binding a hidden value, opening it, staying silent and
announcing a public random draw are all moves of this kind. The restriction is
that nothing is told to some of the other players only. As a consequence, the
records of different players are independent given the public node, under every
profile of strategies.

This module defines values and reach weights by recursion on the tree. They
depend on the moves but not on the menus, so games that differ only in what they
forbid share them.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

/-- A finite game with a public tree and private records. -/
structure RecordGame where
  Player : Type
  Node : Type
  Record : Type
  Action : Type
  [playerFintype : Fintype Player]
  [playerDecidable : DecidableEq Player]
  [nodeFintype : Fintype Node]
  [nodeDecidable : DecidableEq Node]
  [recordFintype : Fintype Record]
  [recordDecidable : DecidableEq Record]
  [actionFintype : Fintype Action]
  [actionInhabited : Inhabited Action]
  root : Node
  parent : Node → Node
  /-- The number of steps from the root. -/
  rank : Node → ℕ
  /-- The records at the root. -/
  start : Player → Record
  mover : Node → Player
  /-- What the mover may do, given its own record. -/
  menu : Node → Record → Set Action
  /-- The next node and the mover's next record. Not used at a leaf. -/
  move : Node → Record → Action → PMF (Node × Record)
  /-- Records that a player may have at a node. Other records are never used. -/
  held : Node → Player → Set Record
  rank_root : rank root = 0
  rank_parent : ∀ {node}, node ≠ root → rank node = rank (parent node) + 1
  menu_nonempty : ∀ node record, (menu node record).Nonempty
  /-- A move leads to a child. -/
  enters : ∀ {node record action child}, (∃ other, other ≠ root ∧ parent other = node) →
    action ∈ menu node record → child ∈ (move node record action).support →
      child.1 ≠ root ∧ parent child.1 = node
  held_start : ∀ who, start who ∈ held root who
  held_own : ∀ {node record action child}, (∃ other, other ≠ root ∧ parent other = node) →
    record ∈ held node (mover node) → action ∈ menu node record →
      child ∈ (move node record action).support → child.2 ∈ held child.1 (mover node)
  held_other : ∀ {node who}, node ≠ root → who ≠ mover (parent node) →
    held (parent node) who ⊆ held node who
  /-- The mover remembers its record and its action. -/
  remembers : ∀ {node record record' action action' child},
    (∃ other, other ≠ root ∧ parent other = node) →
    record ∈ held node (mover node) → record' ∈ held node (mover node) →
    action ∈ menu node record → action' ∈ menu node record' →
    child ∈ (move node record action).support → child ∈ (move node record' action').support →
      record = record' ∧ action = action'

namespace RecordGame

attribute [instance] playerFintype playerDecidable nodeFintype nodeDecidable recordFintype
  recordDecidable actionFintype actionInhabited

variable (G : RecordGame)

/-- A node without children, where play is over. -/
def Leaf (node : G.Node) : Prop := ∀ child, child ≠ G.root → G.parent child ≠ node

instance (node : G.Node) : Decidable (G.Leaf node) :=
  inferInstanceAs (Decidable (∀ child, child ≠ G.root → G.parent child ≠ node))

variable {G} in
theorem running_iff {node : G.Node} :
    ¬ G.Leaf node ↔ ∃ child, child ≠ G.root ∧ G.parent child = node := by
  simp [Leaf]

/-- A node with the records of all players. -/
abbrev State := G.Node × (G.Player → G.Record)

/-- A strategy for every node and every record of its mover. -/
abbrev Table := G.Node → G.Record → PMF G.Action

/-- The table uses offered actions only. -/
def Legal (table : G.Table) : Prop :=
  ∀ node record action, action ∈ (table node record).support → action ∈ G.menu node record

/-- The table uses every offered action, and no other. -/
def Full (table : G.Table) : Prop :=
  ∀ node record action, action ∈ (table node record).support ↔ action ∈ G.menu node record

variable {G} in
theorem Full.legal {table : G.Table} (full : G.Full table) : G.Legal table :=
  fun node record action => (full node record action).mp

/-- The state after a move. Only the mover's record changes. -/
def next (state : G.State) (child : G.Node × G.Record) : G.State :=
  (child.1, Function.update state.2 (G.mover state.1) child.2)

/-! ## Values -/

/-- The expected value of `f` one step after a state. -/
def flow (table : G.Table) (f : G.State → ℝ) (state : G.State) : ℝ :=
  if G.Leaf state.1 then f state else
    expect (table state.1 (state.2 (G.mover state.1))) fun action =>
      expect (G.move state.1 (state.2 (G.mover state.1)) action) fun child => f (G.next state child)

/-- The length of the longest play. -/
def bound : ℕ := Finset.univ.sup G.rank

/-- The expected value of `f` at the end of play from a state. -/
def value (table : G.Table) (f : G.State → ℝ) : G.State → ℝ :=
  (G.flow table)^[G.bound] f

variable {G}

theorem rank_le_bound (node : G.Node) : G.rank node ≤ G.bound :=
  Finset.le_sup (f := G.rank) (Finset.mem_univ node)

theorem rank_child {node : G.Node} {record : G.Record} {action : G.Action}
    {child : G.Node × G.Record} (running : ¬ G.Leaf node)
    (offered : action ∈ G.menu node record)
    (reached : child ∈ (G.move node record action).support) :
    G.rank child.1 = G.rank node + 1 := by
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  rw [G.rank_parent entered, parent]

theorem leaf_of_rank {node : G.Node} (deep : G.bound ≤ G.rank node) : G.Leaf node := by
  intro child entered parent
  have below := rank_le_bound (G := G) child
  rw [G.rank_parent entered, parent] at below
  omega

theorem iterate_leaf (table : G.Table) (f : G.State → ℝ)
    {state : G.State} (stopped : G.Leaf state.1) (fuel : ℕ) :
    (G.flow table)^[fuel] f state = f state := by
  induction fuel with
  | zero => rfl
  | succ fuel ih => rw [Function.iterate_succ_apply', flow, ite_eq_left stopped, ih]

private theorem iterate_stable {table : G.Table} (legal : G.Legal table)
    (f : G.State → ℝ) (fuel : ℕ) : ∀ state : G.State,
      G.bound ≤ G.rank state.1 + fuel →
        (G.flow table)^[fuel + 1] f state = (G.flow table)^[fuel] f state := by
  induction fuel with
  | zero => exact fun state enough =>
      iterate_leaf table f (leaf_of_rank (by simpa using enough)) 1
  | succ fuel ih =>
      intro state enough
      by_cases stopped : G.Leaf state.1
      · rw [iterate_leaf table f stopped, iterate_leaf table f stopped]
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ fuel, flow, flow,
          ite_eq_right stopped, ite_eq_right stopped]
        refine expect_congr_on_support fun action chosen => expect_congr_on_support
          fun child reached => ?_
        rw [← Function.iterate_succ_apply' (G.flow table)]
        refine ih _ ?_
        have deeper := rank_child stopped (legal _ _ _ chosen) reached
        simp only [next]
        omega

theorem value_leaf (table : G.Table) (f : G.State → ℝ)
    {state : G.State} (stopped : G.Leaf state.1) : G.value table f state = f state :=
  iterate_leaf table f stopped _

theorem value_step {table : G.Table} (legal : G.Legal table)
    (f : G.State → ℝ) {state : G.State} (running : ¬ G.Leaf state.1) :
    G.value table f state =
      expect (table state.1 (state.2 (G.mover state.1))) fun action =>
        expect (G.move state.1 (state.2 (G.mover state.1)) action) fun child =>
          G.value table f (G.next state child) := by
  rw [value, ← iterate_stable legal f G.bound state (by omega), Function.iterate_succ_apply',
    flow, ite_eq_right running]

/-- Induction from the leaves of the tree. -/
theorem children_induction (G : RecordGame) {motive : G.Node → Prop}
    (step : ∀ node, (∀ child, child ≠ G.root → G.parent child = node → motive child) →
      motive node) (node : G.Node) : motive node := by
  suffices claim : ∀ fuel node, G.bound ≤ G.rank node + fuel → motive node from
    claim G.bound node (by omega)
  intro fuel
  induction fuel with
  | zero =>
      intro node deep
      refine step node fun child entered parent => ?_
      exact absurd parent (leaf_of_rank (by simpa using deep) child entered)
  | succ fuel ih =>
      intro node enough
      refine step node fun child entered parent => ih child ?_
      rw [G.rank_parent entered, parent]
      omega

/-- Induction from the root of the tree. -/
theorem parent_induction (G : RecordGame) {motive : G.Node → Prop}
    (root : motive G.root)
    (step : ∀ node, node ≠ G.root → motive (G.parent node) → motive node) (node : G.Node) :
    motive node := by
  induction same : G.rank node generalizing node with
  | zero =>
      by_cases start : node = G.root
      · exact start ▸ root
      · have := G.rank_parent start
        omega
  | succ rank ih =>
      by_cases start : node = G.root
      · exact start ▸ root
      · exact step node start (ih _ (by have := G.rank_parent start; omega))

/-- The value at a node depends on the table from that node on. -/
theorem value_congr {table table' : G.Table} (legal : G.Legal table) (legal' : G.Legal table')
    (f : G.State → ℝ) (node : G.Node) :
    (∀ later, G.rank node ≤ G.rank later → table later = table' later) →
      ∀ records, G.value table f (node, records) = G.value table' f (node, records) := by
  refine children_induction G (motive := fun node =>
    (∀ later, G.rank node ≤ G.rank later → table later = table' later) →
      ∀ records, G.value table f (node, records) = G.value table' f (node, records))
    (fun node ih same records => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf table f stopped, value_leaf table' f stopped]
  · rw [value_step legal f stopped, value_step legal' f stopped, same node le_rfl]
    refine expect_congr_on_support fun action chosen => expect_congr_on_support
      fun child reached => ?_
    have offered := legal' _ _ _ chosen
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) offered reached
    refine ih child.1 entered parent (fun later below => same later ?_) _
    rw [rank_child stopped offered reached] at below
    omega

/-- The value for a player that is out of the game and whose payoff depends on its record. -/
theorem value_absent {table : G.Table} (legal : G.Legal table) {f : G.State → ℝ} {who : G.Player}
    {out : Set G.Node} (closed : ∀ {node}, node ≠ G.root → G.parent node ∈ out → node ∈ out)
    (idle : ∀ {node}, node ∈ out → ¬ G.Leaf node → G.mover node ≠ who) {pay : G.Record → ℝ}
    (pays : ∀ {node}, node ∈ out → G.Leaf node → ∀ records, f (node, records) = pay (records who))
    (node : G.Node) : node ∈ out → ∀ records, G.value table f (node, records) =
      pay (records who) := by
  refine children_induction G (motive := fun node => node ∈ out → ∀ records,
    G.value table f (node, records) = pay (records who)) (fun node ih inside records => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf table f stopped, pays inside stopped]
  · rw [value_step legal f stopped]
    refine (expect_congr_on_support fun action used =>
      (expect_congr_on_support fun child reached => ?_).trans
        (expect_constant _ (pay (records who)))).trans (expect_constant _ _)
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) (legal _ _ _ used) reached
    refine (ih child.1 entered parent (closed entered (parent ▸ inside)) _).trans ?_
    exact congrArg pay (Function.update_of_ne (Ne.symm (idle inside stopped)) _ _)

/-! ## Reach weights -/

variable (G)

/-- The probability that the draws and the player's own actions are those of a
path of a given length ending in this node with this record. -/
def weightAt (table : G.Table) (who : G.Player) : ℕ → G.Node → G.Record → ℝ
  | 0, _, record => if record = G.start who then 1 else 0
  | length + 1, node, record =>
      if G.mover (G.parent node) = who then
        ∑ prior, weightAt table who length (G.parent node) prior *
          expect (table (G.parent node) prior) fun action =>
            (G.move (G.parent node) prior action (node, record)).toReal
      else weightAt table who length (G.parent node) record

/-- A player's part of the probability of reaching a node with a record. -/
def weight (table : G.Table) (who : G.Player) (node : G.Node) : G.Record → ℝ :=
  G.weightAt table who (G.rank node) node

/-- A player's part of the probability of reaching a node. -/
def mass (table : G.Table) (who : G.Player) (node : G.Node) : ℝ :=
  ∑ record, G.weight table who node record

/-- The probability of a player's record given the node. -/
def share (table : G.Table) (who : G.Player) (node : G.Node) (record : G.Record) : ℝ :=
  G.weight table who node record / G.mass table who node

variable {G}

theorem weight_root (table : G.Table) (who : G.Player) (record : G.Record) :
    G.weight table who G.root record = if record = G.start who then 1 else 0 := by
  rw [weight, G.rank_root, weightAt]

theorem weight_own (table : G.Table) {node : G.Node} (entered : node ≠ G.root)
    (record : G.Record) : G.weight table (G.mover (G.parent node)) node record =
      ∑ prior, G.weight table (G.mover (G.parent node)) (G.parent node) prior *
        expect (table (G.parent node) prior) fun action =>
          (G.move (G.parent node) prior action (node, record)).toReal := by
  rw [weight, G.rank_parent entered, weightAt, ite_eq_left rfl]
  rfl

theorem weight_other (table : G.Table) {who : G.Player} {node : G.Node}
    (entered : node ≠ G.root) (other : G.mover (G.parent node) ≠ who) :
    G.weight table who node = G.weight table who (G.parent node) := by
  funext record
  rw [weight, G.rank_parent entered, weightAt, ite_eq_right other]
  rfl

theorem weight_nonneg (table : G.Table) (who : G.Player) (node : G.Node) :
    ∀ record, 0 ≤ G.weight table who node record := by
  refine parent_induction G (motive := fun node => ∀ record, 0 ≤ G.weight table who node record)
    (fun record => ?_) (fun node entered ih record => ?_) node
  · rw [weight_root]
    split_ifs <;> norm_num
  · by_cases own : G.mover (G.parent node) = who
    · subst own
      rw [weight_own table entered]
      exact Finset.sum_nonneg fun prior _ => mul_nonneg (ih prior)
        (expect_nonneg _ _ fun _ _ => ENNReal.toReal_nonneg)
    · rw [weight_other table entered own]
      exact ih record

theorem mass_nonneg (table : G.Table) (who : G.Player) (node : G.Node) :
    0 ≤ G.mass table who node :=
  Finset.sum_nonneg fun record _ => weight_nonneg table who node record

theorem weight_le_mass (table : G.Table) (who : G.Player) (node : G.Node) (record : G.Record) :
    G.weight table who node record ≤ G.mass table who node :=
  Finset.single_le_sum (fun other _ => weight_nonneg table who node other) (Finset.mem_univ record)

theorem share_nonneg (table : G.Table) (who : G.Player) (node : G.Node) (record : G.Record) :
    0 ≤ G.share table who node record :=
  div_nonneg (weight_nonneg table who node record) (mass_nonneg table who node)

theorem share_le_one (table : G.Table) (who : G.Player) (node : G.Node) (record : G.Record) :
    G.share table who node record ≤ 1 :=
  div_le_one_of_le₀ (weight_le_mass table who node record) (mass_nonneg table who node)

theorem sum_share (table : G.Table) {who : G.Player} {node : G.Node}
    (positive : 0 < G.mass table who node) : ∑ record, G.share table who node record = 1 := by
  simp only [share, ← Finset.sum_div]
  exact div_self positive.ne'

/-- A positive weight comes from a positive weight one step earlier. -/
theorem exists_prior {table : G.Table} {node : G.Node} (entered : node ≠ G.root)
    {record : G.Record} (positive : 0 < G.weight table (G.mover (G.parent node)) node record) :
    ∃ prior action, 0 < G.weight table (G.mover (G.parent node)) (G.parent node) prior ∧
      action ∈ (table (G.parent node) prior).support ∧
      (node, record) ∈ (G.move (G.parent node) prior action).support := by
  rw [weight_own table entered] at positive
  obtain ⟨prior, _, term⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ : G.Record => (0 : ℝ)) (by simpa using positive)
  have first : 0 < G.weight table (G.mover (G.parent node)) (G.parent node) prior :=
    lt_of_le_of_ne (weight_nonneg _ _ _ _) fun zero => by simp [← zero] at term
  have second := (mul_pos_iff_of_pos_left first).mp term
  rw [expect_eq_sum] at second
  obtain ⟨action, _, inner⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ : G.Action => (0 : ℝ)) (by simpa using second)
  refine ⟨prior, action, first, ?_, ?_⟩
  · refine (PMF.mem_support_iff _ _).mpr fun zero => ?_
    simp [zero] at inner
  · refine (PMF.mem_support_iff _ _).mpr fun zero => ?_
    simp [zero] at inner

/-- A player has no weight on a record it cannot have. -/
theorem weight_eq_zero {table : G.Table} (legal : G.Legal table) {who : G.Player} {node : G.Node}
    {record : G.Record} (never : record ∉ G.held node who) :
    G.weight table who node record = 0 := by
  by_contra nonzero
  refine never ?_
  have positive := lt_of_le_of_ne (weight_nonneg table who node record) (Ne.symm nonzero)
  clear nonzero never
  revert record
  refine parent_induction G (motive := fun node => ∀ {record},
    0 < G.weight table who node record → record ∈ G.held node who)
    (fun {record} positive => ?_) (fun node entered ih {record} positive => ?_) node
  · rw [weight_root] at positive
    split_ifs at positive with same
    · exact same ▸ G.held_start who
    · exact absurd positive (lt_irrefl 0)
  · by_cases own : G.mover (G.parent node) = who
    · subst own
      obtain ⟨prior, action, earlier, chosen, reached⟩ := exists_prior entered positive
      exact G.held_own ⟨node, entered, rfl⟩ (ih earlier) (legal _ _ _ chosen) reached
    · rw [weight_other table entered own] at positive
      exact G.held_other entered (Ne.symm own) (ih positive)

/-- A move carries at least its own share of the weight. -/
theorem weight_child_ge (table : G.Table) {node : G.Node} {record : G.Record} {action : G.Action}
    {child : G.Node × G.Record} (entered : child.1 ≠ G.root) (parent : G.parent child.1 = node) :
    G.weight table (G.mover node) node record *
        ((table node record action).toReal * (G.move node record action child).toReal) ≤
      G.weight table (G.mover node) child.1 child.2 := by
  subst parent
  rw [weight_own table entered]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _ _))
    (Finset.single_le_sum (f := fun prior => G.weight table _ (G.parent child.1) prior *
      expect (table (G.parent child.1) prior) fun action =>
        (G.move (G.parent child.1) prior action (child.1, child.2)).toReal)
      (fun prior _ => mul_nonneg (weight_nonneg _ _ _ _)
        (expect_nonneg _ _ fun _ _ => ENNReal.toReal_nonneg)) (Finset.mem_univ record))
  rw [expect_eq_sum]
  exact Finset.single_le_sum (f := fun action => (table (G.parent child.1) record action).toReal *
    (G.move (G.parent child.1) record action (child.1, child.2)).toReal)
    (fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ action)

/-- The weight of a state entered by a move has a single term. -/
theorem weight_child {table : G.Table} (legal : G.Legal table) {node : G.Node}
    {record : G.Record} {action : G.Action} {child : G.Node × G.Record} (running : ¬ G.Leaf node)
    (holds : record ∈ G.held node (G.mover node)) (offered : action ∈ G.menu node record)
    (reached : child ∈ (G.move node record action).support) :
    G.weight table (G.mover node) child.1 child.2 =
      G.weight table (G.mover node) node record *
        ((table node record action).toReal * (G.move node record action child).toReal) := by
  obtain ⟨entered, rfl⟩ := G.enters (running_iff.mp running) offered reached
  have inside (prior : G.Record) (other : G.Action)
      (holds' : prior ∈ G.held (G.parent child.1) (G.mover (G.parent child.1)))
      (chosen : other ∈ (table (G.parent child.1) prior).support)
      (positive : G.move (G.parent child.1) prior other (child.1, child.2) ≠ 0) :
      prior = record ∧ other = action :=
    G.remembers (running_iff.mp running) holds' holds (legal _ _ _ chosen) offered
      ((PMF.mem_support_iff _ _).mpr positive) reached
  rw [weight_own table entered, Finset.sum_eq_single record]
  · congr 1
    rw [expect_eq_sum, Finset.sum_eq_single action]
    · intro other _ different
      by_cases chosen : other ∈ (table (G.parent child.1) record).support
      · by_cases positive : G.move (G.parent child.1) record other (child.1, child.2) = 0
        · rw [positive, ENNReal.toReal_zero, mul_zero]
        · exact absurd (inside _ _ holds chosen positive).2 different
      · rw [(PMF.apply_eq_zero_iff _ _).mpr chosen, ENNReal.toReal_zero, zero_mul]
    · exact fun absent => absurd (Finset.mem_univ _) absent
  · intro prior _ different
    by_cases holds' : prior ∈ G.held (G.parent child.1) (G.mover (G.parent child.1))
    swap
    · rw [weight_eq_zero legal holds', zero_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [← expect_constant (table (G.parent child.1) prior) 0]
    refine expect_congr_on_support fun other chosen => ?_
    by_cases positive : G.move (G.parent child.1) prior other (child.1, child.2) = 0
    · rw [positive, ENNReal.toReal_zero]
    · exact absurd (inside _ _ holds' chosen positive).1 different
  · exact fun absent => absurd (Finset.mem_univ _) absent

/-- A step cannot increase a player's total. -/
theorem mass_child_le (table : G.Table) (who : G.Player) {node : G.Node}
    (entered : node ≠ G.root) : G.mass table who node ≤ G.mass table who (G.parent node) := by
  by_cases own : G.mover (G.parent node) = who
  · subst own
    simp only [mass, weight_own table entered]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun prior _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_of_le_one_right (weight_nonneg _ _ _ _) ?_
    simp only [expect_eq_sum (table (G.parent node) prior)]
    rw [Finset.sum_comm]
    calc _ ≤ ∑ action, (table (G.parent node) prior action).toReal * 1 := by
          refine Finset.sum_le_sum fun action _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have total := expect_constant (G.move (G.parent node) prior action) (1 : ℝ)
          rw [expect_eq_sum, Fintype.sum_prod_type] at total
          refine le_trans ?_ total.le
          simp only [mul_one]
          exact Finset.single_le_sum (f := fun first => ∑ record,
            (G.move (G.parent node) prior action (first, record)).toReal)
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ node)
      _ = 1 := by rw [← expect_eq_sum, expect_constant]
  · simp only [mass, weight_other table entered own, le_refl]

/-- A move of another player does not change a player's total. -/
theorem mass_other (table : G.Table) {who : G.Player} {node : G.Node} (entered : node ≠ G.root)
    (other : G.mover (G.parent node) ≠ who) : G.mass table who node =
      G.mass table who (G.parent node) := by
  simp only [mass, weight_other table entered other]

/-- A move that uses an offered action keeps a positive weight. -/
theorem weight_child_pos {table : G.Table} (full : G.Full table) {node : G.Node}
    {record : G.Record} {action : G.Action} {child : G.Node × G.Record} (running : ¬ G.Leaf node)
    (positive : 0 < G.weight table (G.mover node) node record)
    (offered : action ∈ G.menu node record)
    (reached : child ∈ (G.move node record action).support) :
    0 < G.weight table (G.mover node) child.1 child.2 := by
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  refine lt_of_lt_of_le (mul_pos positive (mul_pos ?_ ?_)) (weight_child_ge table
    (action := action) entered parent)
  · exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ((full _ _ _).mpr offered))
      (PMF.apply_ne_top _ _)
  · exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp reached) (PMF.apply_ne_top _ _)

variable (G) in
/-- The sum of `g` over a player's records at a node, with their weights. -/
def tally (table : G.Table) (who : G.Player) (node : G.Node) (g : G.Record → ℝ) : ℝ :=
  ∑ record, G.weight table who node record * g record

theorem tally_congr {table : G.Table} (legal : G.Legal table) {who : G.Player} {node : G.Node}
    {g h : G.Record → ℝ} (same : ∀ record ∈ G.held node who, g record = h record) :
    G.tally table who node g = G.tally table who node h := by
  refine Finset.sum_congr rfl fun record _ => ?_
  by_cases holds : record ∈ G.held node who
  · rw [same record holds]
  · rw [weight_eq_zero legal holds, zero_mul, zero_mul]

theorem tally_other (table : G.Table) {who : G.Player} {node : G.Node} (entered : node ≠ G.root)
    (other : G.mover (G.parent node) ≠ who) (g : G.Record → ℝ) :
    G.tally table who node g = G.tally table who (G.parent node) g := by
  simp only [tally, weight_other table entered other]

theorem tally_own (table : G.Table) {node : G.Node} (entered : node ≠ G.root)
    (g : G.Record → ℝ) : G.tally table (G.mover (G.parent node)) node g =
      G.tally table (G.mover (G.parent node)) (G.parent node) fun prior =>
        expect (table (G.parent node) prior) fun action =>
          expect (G.move (G.parent node) prior action) fun child =>
            if child.1 = node then g child.2 else 0 := by
  simp only [tally, weight_own table entered, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun prior _ => ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp only [expect_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun action _ => ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_eq_single node]
  · simp
  · exact fun other _ different => by simp [different]
  · exact fun absent => absurd (Finset.mem_univ _) absent

theorem tally_mul (table : G.Table) (who : G.Player) (node : G.Node) (c : ℝ) (g : G.Record → ℝ) :
    G.tally table who node (fun record => c * g record) = c * G.tally table who node g := by
  simp only [tally, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tally_root (table : G.Table) (who : G.Player) (g : G.Record → ℝ) :
    G.tally table who G.root g = g (G.start who) := by
  simp [tally, weight_root]

theorem tally_eq_zero {table : G.Table} {who : G.Player} {node : G.Node}
    (empty : G.mass table who node = 0) (g : G.Record → ℝ) : G.tally table who node g = 0 := by
  refine Finset.sum_eq_zero fun record _ => ?_
  rw [le_antisymm ((weight_le_mass _ _ _ _).trans_eq empty) (weight_nonneg _ _ _ _), zero_mul]

theorem tally_one (table : G.Table) (who : G.Player) (node : G.Node) :
    G.tally table who node (fun _ => 1) = G.mass table who node := by
  simp [tally, mass]

/-! ## Averages over records -/

/-- Weights on the records of each player. -/
abbrev Law (G : RecordGame) := G.Player → G.Record → ℝ

/-- The average of `f` when each player's record has its own weights. -/
def mean (law : G.Law) (f : (G.Player → G.Record) → ℝ) : ℝ :=
  ∑ records, (∏ who, law who (records who)) * f records

/-- One player's record becomes known. -/
def focus (law : G.Law) (who : G.Player) (record : G.Record) : G.Law :=
  Function.update law who (Pi.single record 1)

theorem mean_congr {law : G.Law} {f g : (G.Player → G.Record) → ℝ}
    (same : ∀ records, (∀ who, law who (records who) ≠ 0) → f records = g records) :
    mean law f = mean law g := by
  refine Finset.sum_congr rfl fun records _ => ?_
  by_cases zero : ∏ who, law who (records who) = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [same records fun who => Finset.prod_ne_zero_iff.mp zero who (Finset.mem_univ who)]

theorem mean_mono {law : G.Law} (nonneg : ∀ who record, 0 ≤ law who record)
    {f g : (G.Player → G.Record) → ℝ}
    (below : ∀ records, (∀ who, law who (records who) ≠ 0) → f records ≤ g records) :
    mean law f ≤ mean law g := by
  refine Finset.sum_le_sum fun records _ => ?_
  by_cases likely : ∀ who, law who (records who) ≠ 0
  · exact mul_le_mul_of_nonneg_left (below records likely)
      (Finset.prod_nonneg fun who _ => nonneg who _)
  · obtain ⟨who, zero⟩ := not_forall.mp likely
    rw [Finset.prod_eq_zero (Finset.mem_univ who) (not_not.mp zero), zero_mul, zero_mul]

theorem mean_add (law : G.Law) (f g : (G.Player → G.Record) → ℝ) :
    mean law (fun records => f records + g records) = mean law f + mean law g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_mul (law : G.Law) (c : ℝ) (f : (G.Player → G.Record) → ℝ) :
    mean law (fun records => c * f records) = c * mean law f := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mean_const {law : G.Law} (total : ∀ who, ∑ record, law who record = 1) (c : ℝ) :
    mean law (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, ← Fintype.prod_sum, Finset.prod_congr rfl fun who _ => total who,
    Finset.prod_const_one, one_mul]

theorem mean_expect {α : Type*} [Finite α] (law : G.Law) (draw : PMF α)
    (f : α → (G.Player → G.Record) → ℝ) :
    mean law (fun records => expect draw fun value => f value records) =
      expect draw fun value => mean law (f value) := by
  have := Fintype.ofFinite α
  simp only [mean, expect_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem focus_total {law : G.Law} {who : G.Player}
    (total : ∀ other ≠ who, ∑ record, law other record = 1) (record : G.Record) (other : G.Player) :
    ∑ value, focus law who record other value = 1 := by
  by_cases same : other = who
  · subst same
    simp [focus]
  · simp only [focus, Function.update_of_ne same]
    exact total other same

theorem focus_self {law : G.Law} {who : G.Player} {record : G.Record}
    {records : G.Player → G.Record}
    (positive : ∀ other, focus law who record other (records other) ≠ 0) :
    records who = record := by
  by_contra different
  exact positive who (by simp [focus, Pi.single_eq_of_ne different])

theorem focus_of_ne {law : G.Law} {who : G.Player} {record : G.Record} {other : G.Player}
    (different : other ≠ who) : focus law who record other = law other :=
  Function.update_of_ne different _ _

/-- What a player expects from an action, given the weights of the others'
records and play by the table afterwards. -/
def score (table : G.Table)
    (belief : G.Law) (f : G.State → ℝ) (node : G.Node) (record : G.Record)
    (action : G.Action) : ℝ :=
  mean (focus belief (G.mover node) record) fun records =>
    expect (G.move node record action) fun child => G.value table f (G.next (node, records) child)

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

end RecordGame

end Vegas
