module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadline.Basic
public import Vegas.Game.RecordGame.LateTurn.Preservation

@[expose] public section

/-! # Opening one second turn of a deadline game

Fix a turn at which its owner waits. A history that continues after a late
success at this turn has a timely counterpart, in which the owner acted at once.
Results, menus and laws agree along the two. So allowing late actions at this
turn adds a late turn (`Vegas.DeadlineGame.lateTurn`), if they are still
forbidden at every later event.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

namespace DeadlineGame

variable {D : DeadlineGame} (start : D.Trail)

/-- The timely counterpart of a step at the second turn. -/
def advance : Step D.Signal D.Residue → D.Trail
  | .late signal => .sent signal :: start
  | step => step :: .wait :: start

/-- What a step at the second turn means. -/
def effect : Step D.Signal D.Residue → RecordGame.Place
  | .late _ => .late
  | .failed none => .silent
  | .failed (some _) => .lost
  | _ => .plain

/-- The timely counterpart of a history. -/
def shift : D.Trail → D.Trail
  | [] => []
  | step :: trail => if trail = .wait :: start then advance start step
      else step :: shift trail

/-- Where a history lies with respect to the turn. -/
def region : D.Trail → RecordGame.Place
  | [] => .plain
  | step :: trail => if trail = .wait :: start then effect step else region trail

variable {start}

theorem shift_other {step : Step D.Signal D.Residue} {trail : D.Trail}
    (other : trail ≠ .wait :: start) : shift start (step :: trail) = step :: shift start trail := by
  rw [shift, ite_eq_right other]

theorem region_other {step : Step D.Signal D.Residue} {trail : D.Trail}
    (other : trail ≠ .wait :: start) : region start (step :: trail) = region start trail := by
  rw [region, ite_eq_right other]

theorem shift_here (step : Step D.Signal D.Residue) :
    shift start (step :: .wait :: start) = advance start step := by
  rw [shift, ite_eq_left rfl]

theorem region_here (step : Step D.Signal D.Residue) :
    region start (step :: .wait :: start) = effect step := by
  rw [region, ite_eq_left rfl]

/-- A step after a late success is a later step, or the late success itself. -/
theorem late_cases {step : Step D.Signal D.Residue} {trail : D.Trail}
    (late : region start (step :: trail) = .late) :
    (∃ signal, step = .late signal ∧ trail = .wait :: start) ∨
      (trail ≠ .wait :: start ∧ region start trail = .late) := by
  by_cases here : trail = .wait :: start
  · subst here
    rw [region_here] at late
    match step, late with
    | .late signal, _ => exact .inl ⟨signal, rfl, rfl⟩
  · exact .inr ⟨here, region_other here ▸ late⟩

theorem shift_eq {trail : D.Trail} (other : region start trail ≠ .late) :
    shift start trail = trail := by
  induction trail with
  | nil => rfl
  | cons step trail ih =>
      by_cases here : trail = .wait :: start
      · subst here
        rw [region_here] at other
        rw [shift_here]
        cases step with
        | late signal => exact absurd rfl other
        | _ => rfl
      · rw [region_other here] at other
        rw [shift_other here, ih other]

theorem past_shift (trail : D.Trail) : past (shift start trail) = past trail := by
  induction trail with
  | nil => rfl
  | cons step trail ih =>
      by_cases here : trail = .wait :: start
      · subst here
        rw [shift_here]
        cases step <;> rfl
      · rw [shift_other here]
        cases step <;> simp [past, ih]

theorem waiting_shift (trail : D.Trail) : waiting (shift start trail) = waiting trail := by
  cases trail with
  | nil => rfl
  | cons step trail =>
      by_cases here : trail = .wait :: start
      · subst here
        rw [shift_here]
        cases step <;> rfl
      · rw [shift_other here]
        cases step <;> rfl

/-- Validity of a further step depends on the results and on whether the owner
is waiting. -/
theorem valid_congr {step : Step D.Signal D.Residue} {trail other : D.Trail} (valid : Valid trail)
    (valid' : Valid other) (results : past trail = past other)
    (waits : waiting trail = waiting other) : Valid (step :: trail) ↔ Valid (step :: other) := by
  cases step <;> simp only [Valid, valid, valid', results, waits]

theorem shift_valid (opened : Valid (.wait :: start)) {trail : D.Trail} (valid : Valid trail) :
    Valid (shift start trail) := by
  induction trail with
  | nil => trivial
  | cons step trail ih =>
      by_cases here : trail = .wait :: start
      · subst here
        rw [shift_here]
        cases step with
        | late signal => exact ⟨opened.1, opened.2.1, opened.2.2.2.2.2⟩
        | _ => exact valid
      · rw [shift_other here]
        exact (valid_congr valid.tail (ih valid.tail) (past_shift trail).symm
          (waiting_shift trail).symm).mp valid

theorem shift_length {trail : D.Trail} (late : region start trail = .late) :
    start.length < (shift start trail).length := by
  induction trail with
  | nil => exact RecordGame.Place.noConfusion late
  | cons step trail ih =>
      rcases late_cases late with ⟨signal, rfl, rfl⟩ | ⟨here, late⟩
      · rw [shift_here]
        exact Nat.lt_succ_self _
      · rw [shift_other here]
        exact (ih late).trans (Nat.lt_succ_self _)

theorem past_length_le (step : Step D.Signal D.Residue) (trail : D.Trail) :
    (past trail).length ≤ (past (step :: trail)).length := by
  cases step <;> simp [past]

/-- A history after a success or a failure at the turn has more results. -/
theorem region_length {trail : D.Trail} (after : region start trail ≠ .plain) :
    (past start).length < (past trail).length := by
  induction trail with
  | nil => exact absurd rfl after
  | cons step trail ih =>
      by_cases here : trail = .wait :: start
      · subst here
        cases step with
        | late signal => exact Nat.lt_succ_self _
        | failed residue => exact Nat.lt_succ_self _
        | sent signal => exact absurd (region_here _) after
        | wait => exact absurd (region_here _) after
      · rw [region_other here] at after
        exact (ih after).trans_le (past_length_le step trail)

/-- The results after a failure at the turn contain this failure. -/
theorem region_failed {trail : D.Trail}
    (failed : region start trail = .silent ∨ region start trail = .lost) :
    ∃ later residue, past trail = later ++ .inr residue :: past start := by
  induction trail with
  | nil => rcases failed with failed | failed <;> exact RecordGame.Place.noConfusion failed
  | cons step trail ih =>
      by_cases here : trail = .wait :: start
      · subst here
        cases step with
        | failed residue => exact ⟨[], residue, rfl⟩
        | late signal => exact absurd failed (by simp [region_here, effect])
        | sent signal => exact absurd failed (by simp [region_here, effect])
        | wait => exact absurd failed (by simp [region_here, effect])
      · rw [region_other here] at failed
        obtain ⟨later, residue, results⟩ := ih failed
        cases step with
        | wait => exact ⟨later, residue, results⟩
        | sent signal => exact ⟨.inl signal :: later, residue, by simp [past, results]⟩
        | late signal => exact ⟨.inl signal :: later, residue, by simp [past, results]⟩
        | failed other => exact ⟨.inr other :: later, residue, by simp [past, results]⟩

theorem region_start : region start (.wait :: start) = .plain := by
  by_contra after
  exact absurd (region_length after) (lt_irrefl _)

/-- The timely counterpart of a node. -/
def counterpart (opened : Valid (.wait :: start)) (node : D.Node) : D.Node :=
  ⟨shift start node.1, shift_valid opened node.2⟩

theorem counterpart_extend (opened : Valid (.wait :: start)) {node : D.Node}
    (later : node.1 ≠ .wait :: start) (step : Step D.Signal D.Residue) :
    counterpart opened (extend node step) = extend (counterpart opened node) step := by
  have same : Valid (step :: node.1) ↔ Valid (step :: (counterpart opened node).1) :=
    valid_congr node.2 (counterpart opened node).2 (past_shift _).symm (waiting_shift _).symm
  unfold extend
  by_cases valid : Valid (step :: node.1)
  · rw [dite_eq_left valid, dite_eq_left (same.mp valid)]
    exact Subtype.ext (shift_other later)
  · rw [dite_eq_right valid, dite_eq_right (same.not.mp valid)]

theorem map_mix {α β : Type} (weight : ℝ) (nonneg : 0 ≤ weight) (small : weight ≤ 1)
    (first second : PMF α) (f : α → β) :
    (mix weight nonneg small first second).map f =
      mix weight nonneg small (first.map f) (second.map f) := by
  classical
  ext b
  simp only [PMF.map_apply, mix_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_congr fun a => ?_
  split_ifs <;> simp

theorem map_included (opened : Valid (.wait :: start)) {node : D.Node}
    (later : node.1 ≠ .wait :: start) (step : D.Signal → Step D.Signal D.Residue)
    (record : D.Record) (action : D.Action) :
    (included step node record action).map (Prod.map (counterpart opened) id) =
      included step (counterpart opened node) record action := by
  unfold included
  rw [PMF.map_comp]
  have results : past (counterpart opened node).1 = past node.1 := past_shift _
  rw [results]
  refine congrArg (PMF.map · _) (funext fun result => ?_)
  simp only [Function.comp_apply, Prod.map, id, counterpart_extend opened later]

theorem map_move (opened : Valid (.wait :: start)) {node : D.Node}
    (later : node.1 ≠ .wait :: start) (record : D.Record) (choice : Option D.Action) :
    (move node record choice).map (Prod.map (counterpart opened) id) =
      move (counterpart opened node) record choice := by
  have results : past (counterpart opened node).1 = past node.1 := past_shift _
  have waits : waiting (counterpart opened node).1 = waiting node.1 := waiting_shift _
  cases choice with
  | none =>
      simp only [move, waits]
      split_ifs <;>
        rw [PMF.pure_map] <;> simp only [Prod.map, id, counterpart_extend opened later]
  | some action =>
      simp only [move, waits, results]
      split_ifs
      · rw [map_mix, map_included opened later, PMF.pure_map]
        simp only [lost, Prod.map, id, counterpart_extend opened later, results]
      · exact map_included opened later _ _ _

theorem leaf_iff {closed : Set D.Node} {node : D.Node} :
    (D.game closed).Leaf node ↔ ¬ (past node.1).length < D.length := by
  rw [← not_iff_not, RecordGame.running_iff, not_not]
  refine ⟨running, fun room => ?_⟩
  suffices ∃ step, Valid (step :: node.1) by
    obtain ⟨step, valid⟩ := this
    refine ⟨⟨_, valid⟩, fun same => ?_, rfl⟩
    exact List.cons_ne_nil _ _ (congrArg Subtype.val same)
  cases waits : waiting node.1 with
  | true => exact ⟨.failed none, node.2, waits⟩
  | false =>
      obtain ⟨action, -⟩ := D.menu_nonempty (past node.1) []
      obtain ⟨result, -⟩ := (D.act (past node.1) [] action).support_nonempty
      exact ⟨.sent result.1, node.2, waits, room⟩

/-- Allowing late actions at one more turn adds a late turn, if they are still
forbidden at every later event. -/
def lateTurn (opened : Valid (.wait :: start)) (closed : Set D.Node)
    (waits : ∀ node ∈ closed, waiting node.1 = true) (isOpen : (⟨_, opened⟩ : D.Node) ∉ closed)
    (later : ∀ node : D.Node, waiting node.1 = true →
      (past start).length < (past node.1).length → node ∈ closed) :
    (D.game closed).LateTurn D.utility where
  turn := ⟨start, opened.1⟩
  wait := ⟨.wait :: start, opened⟩
  silence := ⟨.failed none :: .wait :: start, opened, rfl⟩
  pass := none
  place node := region start node.1
  base := counterpart opened
  inclusion := D.inclusion (past start)
  sent record
    | none => PMF.pure (⟨[], trivial⟩, record)
    | some action => included .late ⟨.wait :: start, opened⟩ record action
  dropped record
    | none => PMF.pure (⟨[], trivial⟩, record)
    | some action => PMF.pure (lost ⟨.wait :: start, opened⟩ record action)
  quiet record := note record .quiet
  exit record := D.exit (D.owner (past start)) record.1
  place_root := rfl
  wait_ne_root same := List.cons_ne_nil _ _ (congrArg Subtype.val same)
  parent_wait := rfl
  place_wait := region_start
  silence_ne_root same := List.cons_ne_nil _ _ (congrArg Subtype.val same)
  parent_silence := rfl
  place_silence := region_here _
  place_child := by
    rintro ⟨trail, valid⟩ entered other
    cases trail with
    | nil => exact absurd rfl entered
    | cons step trail => exact region_other fun same => other (Subtype.ext same)
  place_after := by
    rintro ⟨trail, valid⟩ entered after notSilence
    cases trail with
    | nil => exact absurd rfl entered
    | cons step trail =>
        obtain rfl : trail = .wait :: start := congrArg Subtype.val after
        cases step with
        | late signal => exact .inl (region_here _)
        | sent signal => exact absurd valid.2.1 (by simp [waiting])
        | wait => exact absurd valid.2.1 (by simp [waiting])
        | failed residue =>
            cases residue with
            | none => exact absurd rfl notSilence
            | some residue => exact .inr (region_here _)
  mover_wait := rfl
  menu_wait record := by
    ext choice
    cases choice with
    | none =>
        refine iff_of_true (pass_mem.mpr (.inl rfl)) (pass_mem.mpr (.inr ⟨opened.2.2, ?_⟩))
        exact fun inside => Bool.false_ne_true (opened.2.1.symm.trans (waits _ inside))
    | some action =>
        change _ ∧ _ ↔ _ ∧ _
        simp only [past, isOpen, not_false_eq_true, implies_true, and_true, opened.2.1,
          Bool.false_eq_true, false_implies]
  pass_offered _ := pass_mem.mpr (.inr ⟨opened.2.2, fun inside =>
    Bool.false_ne_true (opened.2.1.symm.trans (waits _ inside))⟩)
  move_pass record := by
    have valid : Valid (.wait :: start) := opened
    simp only [move, opened.2.1, Bool.false_eq_true, ite_false]
    rw [show extend ⟨start, opened.1⟩ .wait = (⟨.wait :: start, opened⟩ : D.Node) from
      Subtype.ext (extend_val valid)]
  act_ne_wait := by
    rintro record (_ | action) child offered acts reached same
    · exact acts rfl
    · simp only [move, opened.2.1, Bool.false_eq_true, ite_false] at reached
      obtain ⟨result, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      have valid : Valid (.sent result.1 :: start) := ⟨opened.1, opened.2.1, opened.2.2.2.2.2⟩
      have steps := congrArg Subtype.val same
      change (extend ⟨start, opened.1⟩ _).1 = _ at steps
      rw [extend_val valid] at steps
      exact absurd (List.cons.inj steps).1 (by simp)
  move_silent record := by
    have valid : Valid (.failed none :: .wait :: start) := ⟨opened, rfl⟩
    simp only [move, waiting, ite_true]
    rw [show extend ⟨.wait :: start, opened⟩ (.failed none) =
      (⟨.failed none :: .wait :: start, valid⟩ : D.Node) from Subtype.ext (extend_val valid)]
  exit_quiet record := by
    unfold note
    split_ifs
    · exact exit_quiet _ _
    · rfl
  inclusion_pos := D.inclusion_pos _
  inclusion_le_one := D.inclusion_le_one _
  move_late := by
    rintro record (_ | action) offered acts
    · exact absurd rfl acts
    · simp only [move, waiting, past, ite_true]
  sent_late := by
    rintro record (_ | action) child offered acts reached
    · exact absurd rfl acts
    · obtain ⟨result, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      have valid : Valid (.late result.1 :: .wait :: start) := ⟨opened, rfl⟩
      change region start (extend ⟨_, opened⟩ _).1 = _
      rw [extend_val valid]
      exact region_here _
  sent_base := by
    rintro record (_ | action) offered acts
    · exact absurd rfl acts
    · simp only [move, opened.2.1, Bool.false_eq_true, ite_false, included, past]
      rw [PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun result => Prod.ext (Subtype.ext ?_) rfl)
      have valid : Valid (.late result.1 :: .wait :: start) := ⟨opened, rfl⟩
      have valid' : Valid (.sent result.1 :: start) := ⟨opened.1, opened.2.1, opened.2.2.2.2.2⟩
      change shift start (extend ⟨_, opened⟩ _).1 = (extend ⟨start, opened.1⟩ _).1
      rw [extend_val valid, extend_val valid', shift_here, advance]
  dropped_failed := by
    rintro record (_ | action) child offered acts reached
    · exact absurd rfl acts
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      have valid (residue : Option D.Residue) : Valid (.failed residue :: .wait :: start) :=
        ⟨opened, rfl⟩
      change region start (extend ⟨_, opened⟩ _).1 = _ ∨ region start (extend ⟨_, opened⟩ _).1 = _
      rw [extend_val (valid _)]
      cases D.residue (past (.wait :: start)) record.1 action with
      | none => exact .inl (region_here _)
      | some residue => exact .inr (region_here _)
  dropped_exit := by
    rintro record (_ | action) child offered acts reached
    · exact absurd rfl acts
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      change D.exit _ (note record _).1 = _
      unfold note
      split_ifs
      · exact exit_gone _ _ _
      · rfl
  base_eq other := Subtype.ext (shift_eq other)
  base_ne_root := by
    intro node late same
    have long := shift_length late
    rw [show shift start node.1 = [] from congrArg Subtype.val same] at long
    exact absurd long (Nat.not_lt_zero _)
  base_ne_wait := by
    rintro ⟨trail, valid⟩ late same
    have steps : shift start trail = .wait :: start := congrArg Subtype.val same
    cases trail with
    | nil => exact RecordGame.Place.noConfusion late
    | cons step trail =>
        rcases late_cases late with ⟨signal, rfl, rfl⟩ | ⟨here, late⟩
        · rw [shift_here] at steps
          exact absurd (List.cons.inj steps).1 (by simp)
        · rw [shift_other here] at steps
          have long := shift_length late
          rw [(List.cons.inj steps).2] at long
          exact lt_irrefl _ long
  parent_base := by
    rintro ⟨trail, valid⟩ late other
    cases trail with
    | nil => exact RecordGame.Place.noConfusion late
    | cons step trail =>
        have here : trail ≠ .wait :: start := fun same => other (Subtype.ext same)
        refine Subtype.ext ?_
        change (shift start (step :: trail)).tail = shift start trail
        rw [shift_other here, List.tail_cons]
  parent_base_after := by
    rintro ⟨trail, valid⟩ late after
    cases trail with
    | nil => exact RecordGame.Place.noConfusion late
    | cons step trail =>
        obtain rfl : trail = .wait :: start := congrArg Subtype.val after
        rcases late_cases late with ⟨signal, rfl, _⟩ | ⟨here, _⟩
        · refine Subtype.ext ?_
          change (shift start (.late signal :: .wait :: start)).tail = start
          rw [shift_here, advance, List.tail_cons]
        · exact absurd rfl here
  base_injective := by
    rintro ⟨first, valid⟩ ⟨second, valid'⟩ late late' parents same
    cases first with
    | nil => exact RecordGame.Place.noConfusion late
    | cons step trail =>
        cases second with
        | nil => exact RecordGame.Place.noConfusion late'
        | cons step' trail' =>
            obtain rfl : trail = trail' := congrArg Subtype.val parents
            have steps : shift start (step :: trail) = shift start (step' :: trail) :=
              congrArg Subtype.val same
            refine Subtype.ext ?_
            rcases late_cases late with ⟨signal, rfl, rfl⟩ | ⟨here, _⟩
            · rcases late_cases late' with ⟨signal', rfl, _⟩ | ⟨here, _⟩
              · rw [shift_here, shift_here, advance, advance, List.cons.injEq,
                  Step.sent.injEq] at steps
                rw [steps.1]
              · exact absurd rfl here
            · rw [shift_other here, shift_other here] at steps
              exact congrArg (· :: trail) (List.cons.inj steps).1
  mover_base {node} _ := congrArg D.owner (past_shift node.1)
  menu_base := by
    intro node late record
    have results : past (counterpart opened node).1 = past node.1 := past_shift _
    have same : waiting (counterpart opened node).1 = waiting node.1 := waiting_shift _
    have after : (past start).length < (past node.1).length :=
      region_length (by rw [late]; exact RecordGame.Place.noConfusion)
    ext choice
    cases choice with
    | none =>
        refine pass_mem.trans (Iff.trans ?_ pass_mem.symm)
        rw [results, same]
        refine or_congr_right' fun acts => and_congr_right fun _ => ?_
        exact iff_of_true (fun inside => acts (same ▸ waits _ inside))
          fun inside => acts (waits _ inside)
    | some action =>
        change _ ∧ _ ↔ _ ∧ _
        rw [results, same]
        refine and_congr_right fun _ => forall_congr' fun waited => not_congr ?_
        exact iff_of_true (later _ (same.trans waited) (results.symm ▸ after))
          (later _ waited after)
  leaf_base {node} _ := by
    rw [leaf_iff, leaf_iff]
    exact not_congr (iff_of_eq (congrArg (fun results : D.Past => results.length < D.length)
      (past_shift node.1)))
  move_base := by
    intro node late _ record choice _
    refine map_move opened (fun same => ?_) record choice
    rw [same, region_start] at late
    exact RecordGame.Place.noConfusion late
  payoff_base {node} _ _ who records := by
    change D.payoff who (past (shift start node.1)) _ = D.payoff who (past node.1) _
    rw [past_shift]
  owner_out := by
    intro node failed _
    obtain ⟨later, residue, results⟩ := region_failed failed
    change D.owner (past node.1) ≠ D.owner (past start)
    rw [results]
    exact owner_out _ _ opened.2.2
  payoff_exit := by
    intro node failed _ records
    obtain ⟨later, residue, results⟩ := region_failed failed
    change D.payoff (D.owner (past start)) (past node.1) _ = _
    rw [results]
    exact payoff_exit _ _ _ _

end DeadlineGame

end Vegas
