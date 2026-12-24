module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Equilibrium

@[expose] public section

/-! # A late turn

A player has a turn at which it can act or pass. In the larger game a player
that passed has a second turn with the same options, where an action is included
only with some probability and is lost otherwise. The smaller game forbids
everything but silence at the second turn.

An action that is included late has the same consequences as a timely one,
although everyone may see that it was late. Silence and a lost action both end
the owner's participation, and its payoff is then fixed. Others may or may not
be able to tell the two apart.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable (G : RecordGame)

/-- The game in which only one action is allowed at a node. -/
@[reducible] def forbid (node : G.Node) (only : G.Action)
    (offered : ∀ record, only ∈ G.menu node record) : RecordGame :=
  { G with
    menu := fun other record => if other = node then {only} else G.menu other record
    menu_nonempty := fun other record => by
      split_ifs
      · exact Set.singleton_nonempty _
      · exact G.menu_nonempty other record
    enters := fun {other record action child} running allowed reached => by
      refine G.enters running ?_ reached
      split_ifs at allowed with here
      · exact (Set.mem_singleton_iff.mp allowed) ▸ here ▸ offered record
      · exact allowed
    held_own := fun {other record action child} running holds allowed reached => by
      refine G.held_own running holds ?_ reached
      split_ifs at allowed with here
      · exact (Set.mem_singleton_iff.mp allowed) ▸ here ▸ offered record
      · exact allowed
    remembers := fun {other record record' action action' child} running holds holds' allowed
        allowed' reached reached' => by
      refine G.remembers running holds holds' ?_ ?_ reached reached'
      · split_ifs at allowed with here
        · exact (Set.mem_singleton_iff.mp allowed) ▸ here ▸ offered record
        · exact allowed
      · split_ifs at allowed' with here
        · exact (Set.mem_singleton_iff.mp allowed') ▸ here ▸ offered record'
        · exact allowed' }

/-- Where a node lies with respect to a late turn: elsewhere, after a late
success, after silence, or after a loss that others can tell from silence. -/
inductive Place
  | plain
  | late
  | silent
  | lost
  deriving DecidableEq

/-- A second turn for the owner of a node, with a lottery between timely
success and a fixed exit. -/
structure LateTurn (payoff : G.Player → G.State → ℝ) where
  /-- The first turn. -/
  turn : G.Node
  /-- The second turn. -/
  wait : G.Node
  /-- The node after silence at the second turn. -/
  silence : G.Node
  /-- Waiting at the first turn and silence at the second one. -/
  pass : G.Action
  place : G.Node → Place
  /-- The timely node with the same consequences. -/
  base : G.Node → G.Node
  /-- The probability that a late action is included. -/
  inclusion : ℝ
  /-- The law after a late action that is included. -/
  sent : G.Record → G.Action → PMF (G.Node × G.Record)
  /-- The law after a late action that is lost. -/
  dropped : G.Record → G.Action → PMF (G.Node × G.Record)
  /-- The owner's record after silence at the second turn. It differs from its
  record after a lost action, even if the others cannot tell. -/
  quiet : G.Record → G.Record
  /-- The owner's payoff after a failure, as a function of its record. -/
  exit : G.Record → ℝ
  place_root : place G.root = .plain
  wait_ne_root : wait ≠ G.root
  parent_wait : G.parent wait = turn
  place_wait : place wait = .plain
  silence_ne_root : silence ≠ G.root
  parent_silence : G.parent silence = wait
  place_silence : place silence = .silent
  place_child : ∀ {node}, node ≠ G.root → G.parent node ≠ wait →
    place node = place (G.parent node)
  place_after : ∀ {node}, node ≠ G.root → G.parent node = wait → node ≠ silence →
    place node = .late ∨ place node = .lost
  mover_wait : G.mover wait = G.mover turn
  menu_wait : ∀ record, G.menu wait record = G.menu turn record
  pass_offered : ∀ record, pass ∈ G.menu turn record
  move_pass : ∀ record, G.move turn record pass = PMF.pure (wait, record)
  act_ne_wait : ∀ {record action child}, action ∈ G.menu turn record → action ≠ pass →
    child ∈ (G.move turn record action).support → child.1 ≠ wait
  move_silent : ∀ record, G.move wait record pass = PMF.pure (silence, quiet record)
  exit_quiet : ∀ record, exit (quiet record) = exit record
  inclusion_pos : 0 < inclusion
  inclusion_le_one : inclusion ≤ 1
  move_late : ∀ {record action}, action ∈ G.menu turn record → action ≠ pass →
    G.move wait record action =
      mix inclusion inclusion_pos.le inclusion_le_one (sent record action) (dropped record action)
  sent_late : ∀ {record action child}, action ∈ G.menu turn record → action ≠ pass →
    child ∈ (sent record action).support → place child.1 = .late
  sent_base : ∀ {record action}, action ∈ G.menu turn record → action ≠ pass →
    (sent record action).map (Prod.map base id) = G.move turn record action
  dropped_failed : ∀ {record action child}, action ∈ G.menu turn record → action ≠ pass →
    child ∈ (dropped record action).support → place child.1 = .silent ∨ place child.1 = .lost
  dropped_exit : ∀ {record action child}, action ∈ G.menu turn record → action ≠ pass →
    child ∈ (dropped record action).support → exit child.2 = exit record
  base_eq : ∀ {node}, place node ≠ .late → base node = node
  base_ne_root : ∀ {node}, place node = .late → base node ≠ G.root
  base_ne_wait : ∀ {node}, place node = .late → base node ≠ wait
  parent_base : ∀ {node}, place node = .late → G.parent node ≠ wait →
    G.parent (base node) = base (G.parent node)
  parent_base_after : ∀ {node}, place node = .late → G.parent node = wait →
    G.parent (base node) = turn
  base_injective : ∀ {first second}, place first = .late → place second = .late →
    G.parent first = G.parent second → base first = base second → first = second
  mover_base : ∀ {node}, place node = .late → G.mover (base node) = G.mover node
  menu_base : ∀ {node}, place node = .late → ∀ record,
    G.menu (base node) record = G.menu node record
  leaf_base : ∀ {node}, place node = .late → (G.Leaf (base node) ↔ G.Leaf node)
  move_base : ∀ {node}, place node = .late → ¬ G.Leaf node → ∀ {record action},
    action ∈ G.menu node record →
      (G.move node record action).map (Prod.map base id) = G.move (base node) record action
  payoff_base : ∀ {node}, place node = .late → G.Leaf node → ∀ who records,
    payoff who (base node, records) = payoff who (node, records)
  owner_out : ∀ {node}, place node = .silent ∨ place node = .lost → ¬ G.Leaf node →
    G.mover node ≠ G.mover turn
  payoff_exit : ∀ {node}, place node = .silent ∨ place node = .lost → G.Leaf node → ∀ records,
    payoff (G.mover turn) (node, records) = exit (records (G.mover turn))

namespace LateTurn

variable {G} {payoff : G.Player → G.State → ℝ} (L : G.LateTurn payoff)

/-- The player who has the two turns. -/
def owner : G.Player := G.mover L.turn

/-- A node after a failure. -/
def Failed (node : G.Node) : Prop := L.place node = .silent ∨ L.place node = .lost

/-- The smaller game, with silence only at the second turn. -/
@[reducible] def timely : RecordGame :=
  G.forbid L.wait L.pass fun record => L.menu_wait record ▸ L.pass_offered record

variable {L}

theorem turn_running : ¬ G.Leaf L.turn := running_iff.mpr ⟨_, L.wait_ne_root, L.parent_wait⟩

theorem wait_running : ¬ G.Leaf L.wait :=
  running_iff.mpr ⟨_, L.silence_ne_root, L.parent_silence⟩

theorem turn_ne_wait : L.turn ≠ L.wait := fun same => by
  have := G.rank_parent L.wait_ne_root
  rw [L.parent_wait, same] at this
  omega

theorem place_turn : L.place L.turn = .plain := by
  rw [← L.place_wait, L.place_child L.wait_ne_root (by rw [L.parent_wait]; exact turn_ne_wait),
    L.parent_wait]

theorem not_failed_wait : ¬ L.Failed L.wait := by simp [Failed, L.place_wait]

theorem not_failed_turn : ¬ L.Failed L.turn := by simp [Failed, place_turn]

theorem not_failed_root : ¬ L.Failed G.root := by simp [Failed, L.place_root]

theorem plain_or_late {node : G.Node} (alive : ¬ L.Failed node) :
    L.place node = .plain ∨ L.place node = .late := by
  unfold Failed at alive
  cases same : L.place node <;> simp_all

theorem place_step {node child : G.Node} (entered : child ≠ G.root)
    (parent : G.parent child = node) (other : node ≠ L.wait) : L.place child = L.place node := by
  subst parent
  exact L.place_child entered other

/-- Failures are final. -/
theorem Failed.child {node child : G.Node} (failed : L.Failed node) (entered : child ≠ G.root)
    (parent : G.parent child = node) : L.place child = L.place node :=
  place_step entered parent fun same => not_failed_wait (same ▸ failed)

theorem alive_parent {node : G.Node} (entered : node ≠ G.root) (alive : ¬ L.Failed node) :
    ¬ L.Failed (G.parent node) := by
  by_cases after : G.parent node = L.wait
  · exact after ▸ not_failed_wait
  · unfold Failed at alive ⊢
    rwa [← L.place_child entered after]

theorem late_after {node : G.Node} (entered : node ≠ G.root) (after : G.parent node = L.wait)
    (alive : ¬ L.Failed node) : L.place node = .late := by
  have different : node ≠ L.silence := fun same => alive (.inl (same ▸ L.place_silence))
  exact (L.place_after entered after different).resolve_right fun lost => alive (.inr lost)

theorem base_wait : L.base L.wait = L.wait := L.base_eq (by simp [L.place_wait])

theorem base_turn : L.base L.turn = L.turn := L.base_eq (by simp [place_turn])

/-- Forgetting lateness commutes with parents, except at the second turn. -/
theorem base_step {node : G.Node} (entered : node ≠ G.root) (alive : ¬ L.Failed node)
    (other : G.parent node ≠ L.wait) :
    L.base node ≠ G.root ∧ G.parent (L.base node) = L.base (G.parent node) := by
  have same := L.place_child entered other
  rcases plain_or_late alive with plain | late
  · rw [L.base_eq (by simp [plain]), L.base_eq (by simp [← same, plain])]
    exact ⟨entered, rfl⟩
  · exact ⟨L.base_ne_root late, L.parent_base late other⟩

theorem mover_base_of_alive {node : G.Node} (alive : ¬ L.Failed node) :
    G.mover (L.base node) = G.mover node := by
  rcases plain_or_late alive with plain | late
  · rw [L.base_eq (by simp [plain])]
  · exact L.mover_base late

theorem base_ne_wait_of_ne {node : G.Node} (other : node ≠ L.wait) : L.base node ≠ L.wait := by
  by_cases late : L.place node = .late
  · exact L.base_ne_wait late
  · rwa [L.base_eq late]

theorem menu_base_of_any (node : G.Node) (record : G.Record) :
    G.menu (L.base node) record = G.menu node record := by
  by_cases late : L.place node = .late
  · exact L.menu_base late record
  · rw [L.base_eq late]

/-- A move of a node that is neither turn reads the same on the timely side. -/
theorem move_base_of_alive {node : G.Node} (alive : ¬ L.Failed node) (running : ¬ G.Leaf node)
    (other : node ≠ L.wait) {record : G.Record} {action : G.Action}
    (offered : action ∈ G.menu node record) :
    (G.move node record action).map (Prod.map L.base id) = G.move (L.base node) record action := by
  rcases plain_or_late alive with plain | late
  · rw [L.base_eq (by simp [plain])]
    refine (?_ : _ = (G.move node record action).map id).trans (PMF.map_id _)
    rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
    refine bind_congr_on_support _ fun child reached => ?_
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
    have same : L.place child.1 = .plain := (place_step entered parent other).trans plain
    exact congrArg PMF.pure (Prod.ext (L.base_eq (by simp [same])) rfl)
  · exact L.move_base late running offered

/-- Relabelling siblings does not merge them. -/
theorem copy_apply {law : PMF (G.Node × G.Record)} {node : G.Node}
    (alive : ¬ L.Failed node)
    (siblings : ∀ child ∈ law.support,
      G.parent child.1 = G.parent node ∧ L.place child.1 = L.place node) (record : G.Record) :
    (law.map (Prod.map L.base id)) (L.base node, record) = law (node, record) := by
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [toReal_map_apply, ← mul_one (law (node, record)).toReal, ← expect_ite_eq]
  refine expect_congr_on_support fun child reached => ?_
  obtain ⟨parent, place⟩ := siblings child reached
  refine ite_congr (propext ⟨fun same => ?_, fun same => ?_⟩) (fun _ => rfl) fun _ => rfl
  · have nodes : L.base node = L.base child.1 := congrArg Prod.fst same
    have records : record = child.2 := congrArg Prod.snd same
    refine Prod.ext ?_ records
    change node = child.1
    rcases plain_or_late alive with plain | late
    · rwa [L.base_eq (by simp [plain]), L.base_eq (by simp [place, plain])] at nodes
    · exact L.base_injective late (place.trans late) parent.symm nodes
  · rw [← same]
    rfl

theorem move_copy {node : G.Node} (entered : node ≠ G.root) (alive : ¬ L.Failed node)
    (other : G.parent node ≠ L.wait) {record : G.Record} {action : G.Action}
    (offered : action ∈ G.menu (G.parent node) record) (next : G.Record) :
    G.move (L.base (G.parent node)) record action (L.base node, next) =
      G.move (G.parent node) record action (node, next) := by
  have running : ¬ G.Leaf (G.parent node) := running_iff.mpr ⟨node, entered, rfl⟩
  rw [← move_base_of_alive (alive_parent entered alive) running other offered]
  refine copy_apply alive (fun child reached => ?_) next
  obtain ⟨inside, parent⟩ := G.enters (running_iff.mp running) offered reached
  exact ⟨parent, (place_step inside parent other).trans (L.place_child entered other).symm⟩

/-- Only passing leads from the first turn to the second. -/
theorem pass_of_wait {record : G.Record} {action : G.Action} {next : G.Record}
    (offered : action ∈ G.menu L.turn record)
    (reached : (L.wait, next) ∈ (G.move L.turn record action).support) :
    record = next ∧ action = L.pass := by
  have passes : action = L.pass := by
    by_contra acts
    exact L.act_ne_wait offered acts reached rfl
  subst passes
  rw [L.move_pass, PMF.mem_support_pure_iff] at reached
  exact ⟨(congrArg Prod.snd reached).symm, rfl⟩

end LateTurn

end RecordGame

end Vegas
