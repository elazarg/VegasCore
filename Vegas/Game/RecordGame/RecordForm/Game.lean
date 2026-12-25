module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.RecordForm.Basic
public import Vegas.Game.RecordGame.Protocol
public import GameTheoryExtensions.Protocol.SingleStep

@[expose] public section

/-! # The record game of a protocol in record form

The nodes are the public parts of the states that can be reached, and a record is what a
player keeps. The moves are the joint actions. At a step in which nobody moves, an
additional player has one move.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

namespace RecordForm

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E} (R : RecordForm M)

/-- The public nodes. -/
abbrev Node := {seen : R.Public // ∃ h : E.History, R.shown h.state = seen}

/-- The private records. The additional player has none. -/
abbrev Record := Option {own : R.Private // ∃ (i : ι) (h : E.History), R.kept i h.state = own}

/-- The actions. The one without a name is `none`. -/
abbrev Move := Option {action : R.Action // ∃ (i : ι) (h : E.History),
  ∃ chosen ∈ E.available h.state i, R.name i chosen = some action}

instance [Finite E.History] : Finite R.Node :=
  Finite.of_surjective (fun h : E.History => (⟨_, h, rfl⟩ : R.Node)) fun ⟨_, h, same⟩ =>
    ⟨h, Subtype.ext same⟩

variable {R} in
private theorem finite_kept [Finite ι] [Finite E.History] :
    Finite {own : R.Private // ∃ (i : ι) (h : E.History), R.kept i h.state = own} :=
  Finite.of_surjective (fun place : ι × E.History => ⟨_, place.1, place.2, rfl⟩)
    fun ⟨_, i, h, same⟩ => ⟨(i, h), Subtype.ext same⟩

variable {R} in
private theorem finite_names [Finite ι] [Finite E.History] :
    Finite {action : R.Action // ∃ (i : ι) (h : E.History),
      ∃ chosen ∈ E.available h.state i, R.name i chosen = some action} := by
  have finite : (⋃ i : ι, ⋃ h : E.History, R.name i '' E.available h.state i).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun h => (R.finite_available h i).image _
  refine (Set.finite_coe_iff (s := {action : R.Action | ∃ (i : ι) (h : E.History),
    ∃ chosen ∈ E.available h.state i, R.name i chosen = some action})).mpr
      ((finite.preimage (Option.some_injective _).injOn).subset ?_)
  rintro action ⟨i, h, chosen, offered, same⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨h, chosen, offered, same⟩⟩

instance [Finite ι] [Finite E.History] : Finite R.Record :=
  have := finite_kept (R := R)
  inferInstance

instance [Finite ι] [Finite E.History] : Finite R.Move :=
  have := finite_names (R := R)
  inferInstance

/-- The node of a play. -/
def node (h : E.History) : R.Node := ⟨_, h, rfl⟩

/-- What a player keeps in a play. -/
def note (h : E.History) : Option ι → R.Record
  | some i => some ⟨_, i, h, rfl⟩
  | none => none

theorem node_eq {h h' : E.History} : R.node h = R.node h' ↔ R.shown h.state = R.shown h'.state :=
  Subtype.ext_iff

theorem note_eq {h h' : E.History} {i : ι} :
    R.note h (some i) = R.note h' (some i) ↔ R.kept i h.state = R.kept i h'.state :=
  Option.some_inj.trans Subtype.ext_iff

/-- A play that ends in a node. -/
def play (place : R.Node) : E.History := place.2.choose

theorem node_play (place : R.Node) : R.node (R.play place) = place :=
  Subtype.ext place.2.choose_spec

open Classical in
/-- The player who moves at a node. The additional player is `none`. -/
def mover (place : R.Node) : Option ι :=
  if moves : ∃ i, E.active (R.play place).state i then some moves.choose else none

theorem mover_eq_some {h : E.History} {i : ι} :
    R.mover (R.node h) = some i ↔ E.active h.state i := by
  have same := R.active_iff (R.node_eq.mp (R.node_play (R.node h)))
  unfold mover
  split_ifs with moves
  · exact ⟨fun equal => Option.some.inj equal ▸ (same _).mp moves.choose_spec, fun acts =>
      congrArg some (R.alone _ moves.choose_spec ((same i).mpr acts))⟩
  · exact ⟨nofun, fun acts => absurd ⟨i, (same i).mpr acts⟩ moves⟩

theorem mover_eq_none {h : E.History} :
    R.mover (R.node h) = none ↔ ∀ i, ¬ E.active h.state i := by
  simp only [Option.eq_none_iff_forall_ne_some, ne_eq, R.mover_eq_some]

open Classical in
/-- The move for an action. -/
def move (i : ι) (action : E.Action i) : R.Move :=
  if named : ∃ label, R.name i action = some label ∧ ∃ (i : ι) (h : E.History),
      ∃ chosen ∈ E.available h.state i, R.name i chosen = some label then
    some ⟨named.choose, named.choose_spec.2⟩
  else none

theorem move_val {h : E.History} {i : ι} {action : E.Action i}
    (offered : action ∈ E.available h.state i) :
    (R.move i action).map Subtype.val = R.name i action := by
  unfold move
  split_ifs with named
  · exact named.choose_spec.1.symm
  · cases label : R.name i action with
    | none => rfl
    | some label' => exact absurd ⟨label', label, i, h, action, offered, label⟩ named

theorem move_injOn (h : E.History) {i : ι} (acts : E.active h.state i) :
    Set.InjOn (R.move i) (E.available h.state i) := fun first offered second offered' same =>
  R.name_injOn h acts offered offered' (by rw [← R.move_val offered, same, R.move_val offered'])

/-- What a player can do after a play. -/
def offers (h : E.History) : Option ι → Set R.Move
  | some i => R.move i '' E.available h.state i
  | none => {none}

open Classical in
/-- A play that ends in a node and in which the mover keeps a record, if there is one. -/
def pick (place : R.Node) (record : R.Record) : E.History :=
  if held : ∃ h, R.node h = place ∧ R.note h (R.mover place) = record then held.choose
  else R.play place

variable {R}

theorem node_pick (place : R.Node) (record : R.Record) :
    R.node (R.pick place record) = place := by
  unfold pick
  split_ifs with held
  · exact held.choose_spec.1
  · exact R.node_play place

theorem note_pick {place : R.Node} {record : R.Record}
    (held : ∃ h, R.node h = place ∧ R.note h (R.mover place) = record) :
    R.note (R.pick place record) (R.mover place) = record := by
  unfold pick
  rw [dite_eq_left held]
  exact held.choose_spec.2

/-- A picked play agrees with every play for which it was picked. -/
theorem kept_pick {h : E.History} (i : ι) (acts : E.active h.state i) :
    R.kept i h.state = R.kept i (R.pick (R.node h) (R.note h (R.mover (R.node h)))).state := by
  have same := note_pick (R := R) ⟨h, rfl, rfl⟩
  rw [R.mover_eq_some.mpr acts] at same ⊢
  exact (R.note_eq.mp same).symm

/-- What a player can do depends on the node and on its record. -/
theorem offers_same {h h' : E.History} (shown : R.node h = R.node h')
    (kept : ∀ i, E.active h.state i → R.kept i h.state = R.kept i h'.state) :
    R.offers h (R.mover (R.node h)) = R.offers h' (R.mover (R.node h)) := by
  cases moves : R.mover (R.node h) with
  | none => rfl
  | some i =>
      have acts := R.mover_eq_some.mp moves
      exact congrArg (R.move i '' ·) (R.available_eq acts (R.node_eq.mp shown) (kept i acts))

/-! ### The tree -/

theorem node_extend_ne {h : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {target : E.State}
    (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support) :
    R.node (h.extend legal reached) ≠ R.node E.initHistory :=
  fun same => R.fresh legal reached (R.node_eq.mp same)

/-- Every play that ends in the same node came through the same node. -/
theorem node_prior {h later : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {target : E.State}
    (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support)
    (same : R.node later = R.node (h.extend legal reached)) : R.node later.prior = R.node h := by
  obtain ⟨state, trace⟩ := later
  cases trace with
  | start => exact absurd same.symm (node_extend_ne legal reached)
  | extend prior joint' legal' reached' =>
      exact R.node_eq.mpr (R.back (h := ⟨_, prior⟩) legal' legal reached' reached
        (R.node_eq.mp same))

theorem exists_extend {place : R.Node} (entered : place ≠ R.node E.initHistory) :
    ∃ (h : E.History) (joint : ∀ i, Option (E.Action i)) (legal : E.Legal h.state joint)
      (target : E.State) (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support),
        place = R.node (h.extend legal reached) := by
  have same := R.node_play place
  generalize R.play place = later at same
  obtain ⟨state, trace⟩ := later
  cases trace with
  | start => exact absurd same.symm entered
  | extend prior joint legal reached => exact ⟨⟨_, prior⟩, joint, legal, state, reached, same.symm⟩

/-- A node has a child if and only if the play goes on. -/
theorem has_child_iff {h : E.History} :
    (∃ child, child ≠ R.node E.initHistory ∧ R.node (R.play child).prior = R.node h) ↔
      ¬ E.terminal h.state := by
  constructor
  · rintro ⟨child, entered, parent⟩
    obtain ⟨before, joint, legal, target, reached, rfl⟩ := exists_extend entered
    have same := (node_prior legal reached (R.node_play _)).symm.trans parent
    exact mt (R.terminal_iff (R.node_eq.mp same)).mpr legal.1
  · intro running
    obtain ⟨joint, legal⟩ := E.progress h.state running
    obtain ⟨target, reached⟩ := (E.step h.state ⟨joint, running, legal⟩).support_nonempty
    exact ⟨R.node (h.extend ⟨running, legal⟩ reached), node_extend_ne _ _,
      node_prior ⟨running, legal⟩ reached (R.node_play _)⟩

/-! ### Moves -/

variable (R) [DecidableEq ι]

open Classical in
/-- The joint action for a move. -/
def plan (h : E.History) : Option ι → R.Move → ∀ i, Option (E.Action i)
  | some i, choice => if chosen : ∃ action ∈ E.available h.state i, R.move i action = choice then
      E.singletonJoint i (some chosen.choose) else fun _ => none
  | none, _ => fun _ => none

variable {R}

theorem plan_eq {h : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {i : ι} {action : E.Action i} (acts : E.active h.state i)
    (chosen : joint i = some action) : R.plan h (some i) (R.move i action) = joint := by
  have offered : action ∈ E.available h.state i := by
    have option := E.legalOption_of_legal legal i
    rw [chosen] at option
    exact option.2
  have found : ∃ other ∈ E.available h.state i, R.move i other = R.move i action :=
    ⟨action, offered, rfl⟩
  refine (dite_eq_left found).trans ?_
  obtain ⟨offered', same⟩ := found.choose_spec
  funext j
  by_cases equal : j = i
  · subst equal
    rw [E.singletonJoint_self, chosen, R.move_injOn h acts offered' offered same]
  · rw [E.singletonJoint_of_ne i _ equal]
    exact ((E.legalOption_of_legal legal j).eq_none_of_inactive _ fun acts' =>
      equal (R.alone h acts' acts)).symm

/-- Every move is a joint action. -/
theorem legal_plan {h : E.History} (running : ¬ E.terminal h.state) {choice : R.Move}
    (offered : choice ∈ R.offers h (R.mover (R.node h))) :
    E.Legal h.state (R.plan h (R.mover (R.node h)) choice) := by
  cases moves : R.mover (R.node h) with
  | none =>
      refine legal_of_legalOption running fun i => ?_
      exact R.mover_eq_none.mp moves i
  | some i =>
      rw [moves] at offered
      obtain ⟨action, offered, rfl⟩ := offered
      have acts := R.mover_eq_some.mp moves
      have legal : E.Legal h.state (E.singletonJoint i (some action)) := by
        refine legal_of_legalOption running fun j => ?_
        by_cases equal : j = i
        · subst equal
          rw [E.singletonJoint_self]
          exact ⟨acts, offered⟩
        · rw [E.singletonJoint_of_ne i _ equal]
          exact fun acts' => equal (R.alone h acts' acts)
      rw [plan_eq legal acts (E.singletonJoint_self ..)]
      exact legal

/-- Every joint action is a move. -/
theorem exists_offer {h : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) :
    ∃ choice ∈ R.offers h (R.mover (R.node h)), R.plan h (R.mover (R.node h)) choice = joint := by
  cases moves : R.mover (R.node h) with
  | none =>
      refine ⟨none, rfl, funext fun i => ?_⟩
      exact ((E.legalOption_of_legal legal i).eq_none_of_inactive _
        (R.mover_eq_none.mp moves i)).symm
  | some i =>
      have acts := R.mover_eq_some.mp moves
      have option := E.legalOption_of_legal legal i
      obtain ⟨action, chosen⟩ := option.exists_eq_some_of_active _ acts
      rw [chosen] at option
      exact ⟨_, ⟨action, option.2, rfl⟩, plan_eq legal acts chosen⟩

theorem plan_self {h : E.History} {i : ι} (acts : E.active h.state i) {action : E.Action i}
    (offered : action ∈ E.available h.state i) :
    R.plan h (some i) (R.move i action) i = some action := by
  have found : ∃ other ∈ E.available h.state i, R.move i other = R.move i action :=
    ⟨action, offered, rfl⟩
  refine (congrFun (dite_eq_left found) i).trans ?_
  rw [E.singletonJoint_self]
  exact congrArg some (R.move_injOn h acts found.choose_spec.1 offered found.choose_spec.2)

/-- The plan for corresponding actions. -/
theorem plan_corresponds {h : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) {joint' : Option ι → Option R.Move}
    (corresponds : ∀ i action, joint i = some action → joint' (some i) = some (R.move i action)) :
    R.plan h (R.mover (R.node h)) ((joint' (R.mover (R.node h))).getD default) = joint := by
  cases moves : R.mover (R.node h) with
  | none =>
      exact funext fun i => ((E.legalOption_of_legal legal i).eq_none_of_inactive _
        (R.mover_eq_none.mp moves i)).symm
  | some i =>
      have acts := R.mover_eq_some.mp moves
      obtain ⟨action, chosen⟩ :=
        (E.legalOption_of_legal legal i).exists_eq_some_of_active _ acts
      rw [corresponds i action chosen]
      exact plan_eq legal acts chosen

variable (R) in
/-- The law of the next node and of the mover's next record. -/
def result (h : E.History) (who : Option ι) (choice : R.Move) : PMF (R.Node × R.Record) :=
  (h.follow (R.plan h who choice)).map fun later => (R.node later, R.note later who)

/-- The law of a move depends on the node and on the mover's record. -/
theorem result_same {h h' : E.History} (running : ¬ E.terminal h.state)
    (shown : R.node h = R.node h')
    (kept : ∀ i, E.active h.state i → R.kept i h.state = R.kept i h'.state) {choice : R.Move}
    (offered : choice ∈ R.offers h (R.mover (R.node h))) :
    R.result h (R.mover (R.node h)) choice = R.result h' (R.mover (R.node h)) choice := by
  have shown' := R.node_eq.mp shown
  have legal := legal_plan running offered
  have legal' := R.legal_same legal shown' kept
  have plans : R.plan h' (R.mover (R.node h)) choice = R.plan h (R.mover (R.node h)) choice := by
    cases moves : R.mover (R.node h) with
    | none => rfl
    | some i =>
        rw [moves] at offered legal'
        obtain ⟨action, offered, rfl⟩ := offered
        have acts := R.mover_eq_some.mp moves
        exact plan_eq legal' (R.active_shown shown' acts) (plan_self acts offered)
  let parts (child : R.Node × R.Record) : R.Public × Option R.Private :=
    (child.1.1, child.2.map Subtype.val)
  have injective : Function.Injective parts := fun first second same =>
    Prod.ext (Subtype.ext (congrArg Prod.fst same))
      (Option.map_injective Subtype.val_injective (congrArg Prod.snd same))
  have law {h : E.History} {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint)
      (who : Option ι) :
      ((h.follow joint).map fun later => (R.node later, R.note later who)).map parts =
        (E.step h.state ⟨joint, legal⟩).map fun target =>
          (R.shown target, who.map (R.kept · target)) := by
    rw [PMF.map_comp]
    refine h.follow_map_eq legal _ _ fun target reached => ?_
    cases who <;> rfl
  refine pmf_map_injective injective ?_
  have laws (who : Option ι) (moves : R.mover (R.node h) = who)
      {joint : ∀ i, Option (E.Action i)} (legal : E.Legal h.state joint)
      (legal' : E.Legal h'.state joint) :
      ((E.step h.state ⟨joint, legal⟩).map fun target =>
          (R.shown target, who.map (R.kept · target))) =
        (E.step h'.state ⟨joint, legal'⟩).map fun target =>
          (R.shown target, who.map (R.kept · target)) := by
    cases who with
    | none =>
        have same := R.law_idle legal legal' (R.mover_eq_none.mp moves) shown'
        have both := congrArg (PMF.map fun seen => (seen, (none : Option R.Private))) same
        rwa [PMF.map_comp, PMF.map_comp] at both
    | some i =>
        have acts := R.mover_eq_some.mp moves
        have same := R.law legal legal' acts shown' (kept i acts)
        have both := congrArg (PMF.map fun seen => (seen.1, some seen.2)) same
        rwa [PMF.map_comp, PMF.map_comp] at both
  unfold result
  rw [plans, law legal, law legal']
  exact laws _ rfl legal legal'

/-- A move extends the picked play. -/
theorem exists_later {place : R.Node} {record : R.Record} {choice : R.Move}
    {child : R.Node × R.Record}
    (inner : ∃ child, child ≠ R.node E.initHistory ∧ R.node (R.play child).prior = place)
    (offered : choice ∈ R.offers (R.pick place record) (R.mover place))
    (reached : child ∈ (R.result (R.pick place record) (R.mover place) choice).support) :
    ∃ (legal : E.Legal (R.pick place record).state
        (R.plan (R.pick place record) (R.mover place) choice)) (target : E.State)
      (possible : target ∈ (E.step (R.pick place record).state ⟨_, legal⟩).support),
        child = (R.node ((R.pick place record).extend legal possible),
          R.note ((R.pick place record).extend legal possible) (R.mover place)) := by
  have here := node_pick (R := R) place record
  have running : ¬ E.terminal (R.pick place record).state :=
    has_child_iff.mp (by rwa [here])
  have legal := legal_plan running (choice := choice) (by rwa [here])
  rw [here] at legal
  obtain ⟨later, member, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  obtain ⟨target, possible, rfl⟩ := (History.mem_follow_support legal).mp member
  exact ⟨legal, target, possible, rfl⟩

variable (R) in
/-- The record game of a protocol. -/
@[reducible] def game [Fintype ι] [Finite E.History] : RecordGame where
  Player := Option ι
  Node := R.Node
  Record := R.Record
  Action := R.Move
  nodeFintype := Fintype.ofFinite _
  nodeDecidable := Classical.decEq _
  recordFintype := Fintype.ofFinite _
  recordDecidable := Classical.decEq _
  actionFintype := Fintype.ofFinite _
  root := R.node E.initHistory
  parent place := R.node (R.play place).prior
  rank place := (R.play place).trace.length
  start := R.note E.initHistory
  mover := R.mover
  menu place record := R.offers (R.pick place record) (R.mover place)
  move place record choice := R.result (R.pick place record) (R.mover place) choice
  held place who := {record | ∃ h, R.node h = place ∧ R.note h who = record}
  rank_root := R.length_eq _ .start (R.node_eq.mp (R.node_play _))
  rank_parent {place} entered := by
    obtain ⟨h, joint, legal, target, reached, rfl⟩ := exists_extend entered
    rw [node_prior legal reached (R.node_play _),
      R.length_eq _ (h.extend legal reached).trace (R.node_eq.mp (R.node_play _)),
      R.length_eq _ h.trace (R.node_eq.mp (R.node_play _))]
    rfl
  menu_nonempty place record := by
    cases moves : R.mover place with
    | none => exact ⟨none, rfl⟩
    | some i =>
        rw [← node_pick place record] at moves
        have acts := R.mover_eq_some.mp moves
        obtain ⟨joint, legal⟩ := E.progress _ (R.active_running _ acts)
        have option := E.legalOption_of_legal ⟨R.active_running _ acts, legal⟩ i
        obtain ⟨action, chosen⟩ := option.exists_eq_some_of_active _ acts
        rw [chosen] at option
        exact ⟨_, action, option.2, rfl⟩
  enters inner offered reached := by
    obtain ⟨legal, target, possible, rfl⟩ := exists_later inner offered reached
    exact ⟨node_extend_ne legal possible,
      (node_prior legal possible (R.node_play _)).trans (node_pick _ _)⟩
  held_start who := ⟨E.initHistory, rfl, rfl⟩
  held_own inner _ offered reached := by
    obtain ⟨legal, target, possible, rfl⟩ := exists_later inner offered reached
    exact ⟨_, rfl, rfl⟩
  held_other := by
    rintro place who entered other record ⟨h, here, rfl⟩
    obtain ⟨before, joint, legal, target, reached, rfl⟩ := exists_extend entered
    have parent := node_prior legal reached (R.node_play _)
    rw [parent] at here other
    cases who with
    | none => exact ⟨_, rfl, rfl⟩
    | some i =>
        have idle : ¬ E.active before.state i := fun acts =>
          other (R.mover_eq_some.mpr acts).symm
        obtain ⟨mixed, shown, own, others⟩ := R.splice i h.trace before.trace (R.node_eq.mp here)
        obtain ⟨legal', result, possible, shown', -⟩ := R.exists_same legal shown.symm
          (fun j acts => (others j fun same => idle (same ▸ acts)).symm) reached
        refine ⟨mixed.extend legal' possible, R.node_eq.mpr shown', R.note_eq.mpr ?_⟩
        exact (R.other legal' possible (mt (R.active_iff shown i).mp idle)).trans own
  remembers {place record record' choice choice' child} inner holds holds' offered offered' reached
      reached' := by
    obtain ⟨legal, target, possible, rfl⟩ := exists_later inner offered reached
    obtain ⟨legal', target', possible', same⟩ := exists_later inner offered' reached'
    have records := note_pick holds
    have records' := note_pick holds'
    have nodes := R.node_eq.mp (congrArg Prod.fst same)
    have notes := congrArg Prod.snd same
    cases moves : R.mover place with
    | none =>
        rw [moves] at records records' offered offered'
        exact ⟨records.symm.trans records', offered.trans offered'.symm⟩
    | some i =>
        rw [← node_pick place record] at moves
        have acts := R.mover_eq_some.mp moves
        rw [node_pick] at moves
        have kept : R.kept i target = R.kept i target' := by
          simp only [moves] at notes
          exact R.note_eq.mp notes
        obtain ⟨own, action⟩ := R.own legal legal' possible possible' acts nodes kept
        have acts' := R.active_shown (R.node_eq.mp
          ((node_pick place record).trans (node_pick place record').symm)) acts
        rw [moves] at records records' offered offered' action
        refine ⟨records.symm.trans ((R.note_eq.mpr own).trans records'), ?_⟩
        obtain ⟨first, offered, rfl⟩ := offered
        obtain ⟨second, offered', rfl⟩ := offered'
        rw [plan_self acts offered, plan_self acts' offered'] at action
        exact congrArg _ (Option.some.inj action)

end RecordForm

end Vegas
