module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.History
public import GameTheory.Protocol.Information

@[expose] public section

/-! # Protocols that are record games

A protocol is in record form (`Vegas.RecordForm`) if its states split into a public part and
a private part for each player. A step may change the public part and the private part of
the player who moves, by a law that depends on these two parts only.

Then it is a record game (`Vegas.RecordForm.game`), and the two games have the same laws of
final states in sequential equilibrium (`Vegas.RecordForm.results_eq`). Here is what the
parts say about the plays of the protocol.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

/-- How the states of a protocol split. Conditions on steps are about histories, because they
only have to hold at states that can be reached. -/
structure RecordForm {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E) where
  Public : Type
  Private : Type
  /-- Names of actions. -/
  Action : Type
  shown : E.State → Public
  kept : ι → E.State → Private
  /-- The name of an action. At each turn, one action may go without a name. -/
  name : ∀ i, E.Action i → Option Action
  alone : ∀ (h : E.History) {i j}, E.active h.state i → E.active h.state j → i = j
  active_running : ∀ (h : E.History) {i}, E.active h.state i → ¬ E.terminal h.state
  /-- Everyone sees who moves. -/
  active_shown : ∀ {h h' : E.History} {i}, shown h.state = shown h'.state →
    E.active h.state i → E.active h'.state i
  /-- Everyone sees the end. -/
  terminal_shown : ∀ {h h' : E.History}, shown h.state = shown h'.state →
    E.terminal h.state → E.terminal h'.state
  finite_available : ∀ (h : E.History) i, (E.available h.state i).Finite
  name_injOn : ∀ (h : E.History) {i}, E.active h.state i →
    Set.InjOn (name i) (E.available h.state i)
  /-- A player knows the public part and its own private part. -/
  info_iff : ∀ {h h' : E.History} {i}, M.infoOf i h.trace = M.infoOf i h'.trace ↔
    shown h.state = shown h'.state ∧ kept i h.state = kept i h'.state
  /-- The public part never returns to the start. -/
  fresh : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {target},
    target ∈ (E.step h.state ⟨joint, legal⟩).support → shown target ≠ shown E.init
  /-- The public part contains the previous one. -/
  back : ∀ {h h' : E.History} {joint joint'} (legal : E.Legal h.state joint)
    (legal' : E.Legal h'.state joint') {target target'},
    target ∈ (E.step h.state ⟨joint, legal⟩).support →
    target' ∈ (E.step h'.state ⟨joint', legal'⟩).support →
      shown target = shown target' → shown h.state = shown h'.state
  /-- A step does not change what the other players keep. -/
  other : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {target i},
    target ∈ (E.step h.state ⟨joint, legal⟩).support → ¬ E.active h.state i →
      kept i target = kept i h.state
  /-- The mover remembers what it kept and what it did. -/
  own : ∀ {h h' : E.History} {joint joint'} (legal : E.Legal h.state joint)
    (legal' : E.Legal h'.state joint') {target target' i},
    target ∈ (E.step h.state ⟨joint, legal⟩).support →
    target' ∈ (E.step h'.state ⟨joint', legal'⟩).support → E.active h.state i →
      shown target = shown target' → kept i target = kept i target' →
        kept i h.state = kept i h'.state ∧ joint i = joint' i
  /-- The law of a move depends on the public part and on what the mover keeps. -/
  law : ∀ {h h' : E.History} {joint} (legal : E.Legal h.state joint)
    (legal' : E.Legal h'.state joint) {i}, E.active h.state i →
      shown h.state = shown h'.state → kept i h.state = kept i h'.state →
        (E.step h.state ⟨joint, legal⟩).map (fun target => (shown target, kept i target)) =
          (E.step h'.state ⟨joint, legal'⟩).map fun target => (shown target, kept i target)
  /-- The law of a step in which nobody moves depends on the public part. -/
  law_idle : ∀ {h h' : E.History} {joint} (legal : E.Legal h.state joint)
    (legal' : E.Legal h'.state joint), (∀ i, ¬ E.active h.state i) →
      shown h.state = shown h'.state →
        (E.step h.state ⟨joint, legal⟩).map shown = (E.step h'.state ⟨joint, legal'⟩).map shown
  /-- The parts determine the result of a step. -/
  faithful : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {target target'},
    target ∈ (E.step h.state ⟨joint, legal⟩).support →
    target' ∈ (E.step h.state ⟨joint, legal⟩).support → shown target = shown target' →
      (∀ i, kept i target = kept i target') → target = target'

namespace RecordForm

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E} (R : RecordForm M)

/-! ## Plays with the same parts -/

theorem active_iff {h h' : E.History} (same : R.shown h.state = R.shown h'.state) (i : ι) :
    E.active h.state i ↔ E.active h'.state i :=
  ⟨R.active_shown same, R.active_shown same.symm⟩

theorem terminal_iff {h h' : E.History} (same : R.shown h.state = R.shown h'.state) :
    E.terminal h.state ↔ E.terminal h'.state :=
  ⟨R.terminal_shown same, R.terminal_shown same.symm⟩

theorem available_eq {h h' : E.History} {i : ι} (acts : E.active h.state i)
    (shown : R.shown h.state = R.shown h'.state)
    (kept : R.kept i h.state = R.kept i h'.state) :
    E.available h.state i = E.available h'.state i := by
  have info := R.info_iff.mpr ⟨shown, kept⟩
  ext action
  have first := M.menu_adequate i h.trace (some action)
  have second := M.menu_adequate i h'.trace (some action)
  rw [← info] at second
  exact (and_iff_right acts).symm.trans
    ((first.symm.trans second).trans (and_iff_right (R.active_shown shown acts)))

/-- The parts determine the play. -/
theorem unique : ∀ {first second : E.State} (trace : E.Trace first) (trace' : E.Trace second),
    R.shown first = R.shown second → (∀ i, R.kept i first = R.kept i second) →
      (⟨first, trace⟩ : E.History) = ⟨second, trace'⟩
  | _, _, .start, .start, _, _ => rfl
  | _, _, .start, .extend prior _ legal reached, same, _ =>
      absurd same.symm (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend prior _ legal reached, .start, same, _ =>
      absurd same (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend (source := source) prior joint legal reached,
      .extend (source := source') prior' joint' legal' reached', same, keeps => by
      have before := R.back (h := ⟨source, prior⟩) (h' := ⟨source', prior'⟩) legal legal'
        reached reached' same
      have steps (i : ι) : R.kept i source = R.kept i source' ∧ joint i = joint' i := by
        by_cases acts : E.active source i
        · exact R.own (h := ⟨source, prior⟩) (h' := ⟨source', prior'⟩) legal legal' reached
            reached' acts same (keeps i)
        · have idle : ¬ E.active source' i :=
            mt (R.active_iff (h := ⟨source, prior⟩) (h' := ⟨source', prior'⟩) before i).mpr acts
          exact ⟨(R.other (h := ⟨source, prior⟩) legal reached acts).symm.trans
              ((keeps i).trans (R.other (h := ⟨source', prior'⟩) legal' reached' idle)),
            ((E.legalOption_of_legal legal i).eq_none_of_inactive _ acts).trans
              ((E.legalOption_of_legal legal' i).eq_none_of_inactive _ idle).symm⟩
      cases unique prior prior' before fun i => (steps i).1
      obtain rfl : joint = joint' := funext fun i => (steps i).2
      obtain rfl := R.faithful (h := ⟨source, prior⟩) legal reached reached' same keeps
      rfl

include R in
theorem tree : Function.Injective fun h : E.History => h.state := by
  rintro ⟨state, trace⟩ ⟨other, trace'⟩ same
  exact R.unique trace trace' (congrArg R.shown same) fun i => congrArg (R.kept i) same

theorem length_eq : ∀ {first second : E.State} (trace : E.Trace first) (trace' : E.Trace second),
    R.shown first = R.shown second → trace.length = trace'.length
  | _, _, .start, .start, _ => rfl
  | _, _, .start, .extend prior _ legal reached, same =>
      absurd same.symm (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend prior _ legal reached, .start, same =>
      absurd same (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend prior _ legal reached, .extend prior' _ legal' reached', same =>
      congrArg (· + 1) (length_eq prior prior'
        (R.back (h := ⟨_, prior⟩) (h' := ⟨_, prior'⟩) legal legal' reached reached' same))

/-- What the players may do together depends on the public part and on what the mover keeps. -/
theorem legal_same {h h' : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) (shown : R.shown h.state = R.shown h'.state)
    (kept : ∀ i, E.active h.state i → R.kept i h.state = R.kept i h'.state) :
    E.Legal h'.state joint := by
  refine legal_of_legalOption (mt (R.terminal_iff shown).mpr legal.1) fun i => ?_
  have option := E.legalOption_of_legal legal i
  cases chosen : joint i with
  | none =>
      rw [chosen] at option
      exact mt (R.active_iff shown i).mpr option
  | some action =>
      rw [chosen] at option
      exact ⟨R.active_shown shown option.1,
        R.available_eq option.1 shown (kept i option.1) ▸ option.2⟩

/-- So do the results. -/
theorem exists_same {h h' : E.History} {joint : ∀ i, Option (E.Action i)}
    (legal : E.Legal h.state joint) (shown : R.shown h.state = R.shown h'.state)
    (kept : ∀ i, E.active h.state i → R.kept i h.state = R.kept i h'.state) {target : E.State}
    (reached : target ∈ (E.step h.state ⟨joint, legal⟩).support) :
    ∃ legal' : E.Legal h'.state joint, ∃ target' ∈ (E.step h'.state ⟨joint, legal'⟩).support,
      R.shown target' = R.shown target ∧
        ∀ i, E.active h.state i → R.kept i target' = R.kept i target := by
  refine ⟨R.legal_same legal shown kept, ?_⟩
  by_cases moves : ∃ i, E.active h.state i
  · obtain ⟨i, acts⟩ := moves
    have possible : (R.shown target, R.kept i target) ∈
        ((E.step h.state ⟨joint, legal⟩).map fun target =>
          (R.shown target, R.kept i target)).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨target, reached, rfl⟩
    rw [R.law legal (R.legal_same legal shown kept) acts shown (kept i acts)] at possible
    obtain ⟨target', reached', same⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
    refine ⟨target', reached', congrArg Prod.fst same, fun j acts' => ?_⟩
    obtain rfl := R.alone h acts acts'
    exact congrArg Prod.snd same
  · have idle (i : ι) (acts : E.active h.state i) : False := moves ⟨i, acts⟩
    have possible : R.shown target ∈
        ((E.step h.state ⟨joint, legal⟩).map R.shown).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨target, reached, rfl⟩
    rw [R.law_idle legal (R.legal_same legal shown kept) idle shown] at possible
    obtain ⟨target', reached', same⟩ := (PMF.mem_support_map_iff _ _ _).mp possible
    exact ⟨target', reached', same, fun j acts' => (idle j acts').elim⟩

/-- What a player keeps combines with every play of the others that shows the same. -/
theorem splice (who : ι) : ∀ {first second : E.State} (_ : E.Trace first) (_ : E.Trace second),
    R.shown first = R.shown second → ∃ h : E.History, R.shown h.state = R.shown second ∧
      R.kept who h.state = R.kept who first ∧ ∀ i ≠ who, R.kept i h.state = R.kept i second
  | _, _, .start, .start, _ => ⟨E.initHistory, rfl, rfl, fun _ _ => rfl⟩
  | _, _, .start, .extend prior _ legal reached, same =>
      absurd same.symm (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend prior _ legal reached, .start, same =>
      absurd same (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend (source := source) (target := target) prior _ legal reached,
      .extend (source := source') (target := target') prior' _ legal' reached', same => by
      have before := R.back (h := ⟨source, prior⟩) (h' := ⟨source', prior'⟩) legal legal'
        reached reached' same
      obtain ⟨h, shown, own, others⟩ := splice who prior prior' before
      by_cases acts : E.active source who
      · have only (i : ι) (moves : E.active source i) : i = who :=
          R.alone ⟨source, prior⟩ moves acts
        obtain ⟨legal'', result, possible, shown', kept'⟩ :=
          R.exists_same (h := ⟨source, prior⟩) (h' := h) legal (before.trans shown.symm)
            (fun i moves => only i moves ▸ own.symm) reached
        refine ⟨h.extend legal'' possible, shown'.trans same, kept' who acts, fun i different => ?_⟩
        have idle : ¬ E.active source i := fun moves => different (only i moves)
        refine (R.other legal'' possible (mt (R.active_iff (h := h) (h' := ⟨source, prior⟩)
          (shown.trans before.symm) i).mp idle)).trans ((others i different).trans ?_)
        exact (R.other (h := ⟨source', prior'⟩) legal' reached'
          (mt (R.active_iff (h := ⟨source', prior'⟩) (h' := ⟨source, prior⟩) before.symm i).mp
            idle)).symm
      · have idle : ¬ E.active source' who :=
          mt (R.active_iff (h := ⟨source', prior'⟩) (h' := ⟨source, prior⟩) before.symm who).mp acts
        have different (i : ι) (moves : E.active source' i) : i ≠ who := fun equal =>
          idle (equal ▸ moves)
        obtain ⟨legal'', result, possible, shown', kept'⟩ :=
          R.exists_same (h := ⟨source', prior'⟩) (h' := h) legal' shown.symm
            (fun i moves => (others i (different i moves)).symm) reached'
        have still {i : ι} (rests : ¬ E.active source' i) : R.kept i result = R.kept i h.state :=
          R.other legal'' possible
            (mt (R.active_iff (h := h) (h' := ⟨source', prior'⟩) shown i).mp rests)
        refine ⟨h.extend legal'' possible, shown', (still idle).trans (own.trans
          (R.other (h := ⟨source, prior⟩) legal reached acts).symm), fun i apart => ?_⟩
        by_cases moves : E.active source' i
        · exact kept' i moves
        · exact (still moves).trans ((others i apart).trans
            (R.other (h := ⟨source', prior'⟩) legal' reached' moves).symm)

end RecordForm

end Vegas
