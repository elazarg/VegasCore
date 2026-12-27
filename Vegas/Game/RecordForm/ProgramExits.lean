module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordForm.Program
public import Vegas.Game.RecordForm.Exits
public import Vegas.Game.RecordForm.Restriction

@[expose] public section

/-! # Omitting an action ends the participation of a player

In the program in which players may omit an action, a player who does so leaves
(`Vegas.SourceProgram.Setup.exits`). Everyone sees who has left, and the later turns of the player
are skipped.

This holds if the private inputs of the players are independent. The guards are arbitrary.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability SourceProgram

namespace SourceProgram.Setup

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- In a legal joint action, every player does something that its view offers. -/
theorem offered_menu {omits : Bool} {state : SourceProgram.ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (legal : (setup.offeredProtocol omits).Legal (some state) joint) (who : Player) :
    ProtocolView.offeredMenu omits who setup.program
      (ProtocolState.observe who setup.program state) (joint who) := by
  have allowed := (setup.offeredProtocol omits).legalOption_of_legal legal who
  cases chosen : joint who <;> rw [chosen] at allowed <;> exact allowed

/-- **Every player that has not failed can open what it committed.** -/
theorem sound_of_trace (wellFormed : setup.WellFormed) :
    ∀ {state} (_ : (setup.offeredProtocol true).Trace state),
      state.elim True (ProtocolState.Sound setup.program)
  | _, .start => trivial
  | _, .extend (source := source) prior _ legal reached => by
      have earlier := sound_of_trace wellFormed prior
      cases source with
      | none =>
          obtain ⟨_, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ProtocolState.sound_entry setup.program fun who _ =>
            (setup.initialConfig_intended wellFormed drawn).intendedFor who
      | some source =>
          obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact (ProtocolState.sound_step (offered_menu legal) earlier moved).1

/-- Every play starts from an initial state that can be drawn. -/
theorem base_of_trace {omits : Bool} :
    ∀ {state} (_ : (setup.offeredProtocol omits).Trace state), state.elim True fun point =>
      ProtocolState.base setup.program point ∈ setup.initialDistribution.support
  | _, .start => trivial
  | _, .extend (source := source) prior joint _ reached => by
      have earlier := base_of_trace prior
      cases source with
      | none =>
          obtain ⟨_, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          change ProtocolState.base _ _ ∈ _
          exact (ProtocolState.base_entry setup.program _).symm ▸ drawn
      | some source =>
          obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          change ProtocolState.base _ _ ∈ _
          exact (ProtocolState.base_step _ source joint _ moved).symm ▸ earlier

/-- The next instruction is one of a player who has failed. -/
def Skips (state : Option (PublicState setup.program)) : Prop :=
  state.elim False (PublicState.Skips setup.program)

/-- The choice with which a player leaves: at its turn it does nothing. -/
def omission (who : Player) (view : (setup.offeredModel true).InfoState who) :
    (setup.offeredModel true).Choice who view :=
  match view with
  | none => ⟨none, rfl⟩
  | some view => ⟨_, (ProtocolView.exists_omission who setup.program view).choose_spec.1⟩

theorem omission_sent {who : Player} {view : (setup.offeredModel true).InfoState who}
    {action : OwnAction Player L} (chosen : (omission who view).1 = some action) :
    action.sent = none := by
  cases view with
  | none => cases chosen
  | some view => exact (ProtocolView.exists_omission who setup.program view).choose_spec.2 _ chosen

/-- The program in which players may omit an action, in record form. -/
abbrev offeredForm (independent : setup.IndependentInputs)
    (finite : setup.program.FiniteBindingTypes) : RecordForm (setup.offeredModel true) :=
  (setup.recordForm independent finite (.values setup.program)).restrict _ _

/-- A player fails exactly if it omits an action. -/
theorem failed_step (wellFormed : setup.WellFormed) {h : (setup.offeredProtocol true).History}
    {joint : Player → Option (OwnAction Player L)}
    (legal : (setup.offeredProtocol true).Legal h.state joint) {target : setup.ProtocolState}
    (reached : target ∈ ((setup.offeredProtocol true).step h.state ⟨joint, legal⟩).support)
    (who : Player) : who ∈ out (setup.shown target) ↔
      who ∈ out (setup.shown h.state) ∨ ∃ action, joint who = some action ∧ action.sent = none := by
  obtain ⟨source, trace⟩ := h
  cases source with
  | none =>
      obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      rw [mem_out, ProtocolState.disqualified_entry]
      refine iff_of_false (Finset.notMem_empty _) (not_or.mpr ⟨id, ?_⟩)
      rintro ⟨action, chosen, -⟩
      have idle := legal.2 who
      rw [chosen] at idle
      exact idle.1
  | some source =>
      obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      rw [mem_out, mem_out]
      exact (ProtocolState.sound_step (offered_menu legal) (sound_of_trace wellFormed trace)
        moved).2 who

/-- At a turn one thing happens. -/
theorem follow_turn {h : (setup.offeredProtocol true).History} {who : Player}
    (acts : (setup.offeredProtocol true).active h.state who)
    (choice : (setup.offeredModel true).Choice who ((setup.offeredModel true).infoOf who h.trace)) :
    ∃ y, h.follow ((setup.offeredProtocol true).singletonJoint who choice.1) = PMF.pure y ∧
      ∃ legal, y.state ∈ ((setup.offeredProtocol true).step h.state
        ⟨(setup.offeredProtocol true).singletonJoint who choice.1, legal⟩).support := by
  obtain ⟨state, trace⟩ := h
  cases state with
  | none => exact acts.elim
  | some state =>
      have legal := (setup.offeredModel true).legal_singletonJoint (h := ⟨some state, trace⟩)
        (ProtocolState.not_terminal_of_actor who who _ state acts)
        (fun _ other => setup.protocol_singleMover (.values setup.program) (some state) other acts)
        choice
      obtain ⟨after, sure⟩ := ProtocolState.step_eq_pure_of_actor who who _ state
        ((setup.offeredProtocol true).singletonJoint who choice.1) acts
      have only : (setup.offeredProtocol true).step (some state) ⟨_, legal⟩ =
          PMF.pure (some after) := (congrArg (PMF.map some) sure).trans (PMF.pure_map _ _)
      obtain ⟨y, law⟩ := History.follow_eq_pure (E := setup.offeredProtocol true)
        ⟨some state, trace⟩ legal only
      obtain ⟨_, reached, same⟩ := (History.mem_follow_support legal).mp
        (law ▸ (PMF.mem_support_pure_iff y y).mpr rfl)
      exact ⟨y, law, legal, same ▸ reached⟩

/-- Nobody acts after it has failed. -/
theorem not_mem_out {state : setup.ProtocolState} {who : Player}
    (acts : (setup.offeredProtocol true).active state who) : who ∉ out (setup.shown state) := by
  intro gone
  cases state with
  | none => exact acts
  | some state =>
      rw [mem_out, ← ProtocolState.disqualified_observe who] at gone
      exact ProtocolView.actor_ne_of_disqualified who _ _ gone acts

/-- At its turn a player has an action. -/
theorem choice_of_active {h : (setup.offeredProtocol true).History} {who : Player}
    (acts : (setup.offeredProtocol true).active h.state who)
    (choice : (setup.offeredModel true).Choice who ((setup.offeredModel true).infoOf who h.trace)) :
    ∃ action ∈ (setup.offeredProtocol true).available h.state who, choice.1 = some action := by
  have legal := ((setup.offeredModel true).menu_adequate who h.trace choice.1).mp choice.2
  cases chosen : choice.1 with
  | none =>
      rw [chosen] at legal
      exact (legal acts).elim
  | some action =>
      rw [chosen] at legal
      exact ⟨action, legal.2, rfl⟩

/-- **A player who omits an action leaves the program.** -/
@[reducible] def exits (independent : setup.IndependentInputs)
    (finite : setup.program.FiniteBindingTypes) (wellFormed : setup.WellFormed) :
    (setup.offeredForm independent finite).Exits where
  out := out
  skips := Skips
  start := id
  omission := omission
  inside := not_mem_out
  remains legal _ reached who gone := (failed_step wellFormed legal reached who).mpr (.inl gone)
  mover := by
    intro h joint legal target who reached gone
    refine ((failed_step wellFormed legal reached who).mp gone).imp_right ?_
    rintro ⟨action, chosen, -⟩
    have acts := legal.2 who
    rw [chosen] at acts
    exact acts.1
  forced := by
    rintro ⟨state, trace⟩ skips
    cases state with
    | none => exact skips.elim
    | some state =>
        obtain ⟨running, idle, after, sure⟩ := ProtocolState.step_of_skips skips
        have still : (setup.offeredProtocol true).IsChance (some state) := ⟨running, idle⟩
        have only : (setup.offeredProtocol true).step (some state)
            ⟨_, (setup.offeredProtocol true).noop_isLegal still.1 still.2⟩ =
              PMF.pure (some after) := (congrArg (PMF.map some) (sure _)).trans (PMF.pure_map _ _)
        exact ⟨still, History.follow_eq_pure (E := setup.offeredProtocol true)
          ⟨some state, trace⟩ _ only⟩
  leaves acts := (follow_turn acts _).imp fun _ => And.left
  leaves_iff := by
    intro h y who choice acts member
    obtain ⟨y', law, legal, reached⟩ := follow_turn acts choice
    rw [law, PMF.mem_support_pure_iff] at member
    subst member
    refine (failed_step wellFormed legal reached who).trans
      ((or_iff_right (not_mem_out acts)).trans ?_)
    obtain ⟨action, offered, chosen⟩ := choice_of_active acts choice
    obtain ⟨other, offered', omits⟩ := choice_of_active acts (omission who _)
    rw [(setup.offeredProtocol true).singletonJoint_self, ← Subtype.val_inj, chosen, omits]
    constructor
    · rintro ⟨_, same, fails⟩
      cases same
      exact congrArg some ((setup.recordForm independent finite (.values setup.program)).name_injOn
        (h := restrictAvailable.history h) acts
        (setup.offeredAvailable_subset true _ _ _ offered)
        (setup.offeredAvailable_subset true _ _ _ offered')
        (fails.trans (omission_sent omits).symm))
    · intro same
      exact ⟨action, rfl, omission_sent (omits.trans same.symm)⟩
  alike := by
    rintro ⟨state, trace⟩ ⟨state', trace'⟩ y y' who same acts law law'
    have acts' := active_shown (admission := .values setup.program) same acts
    obtain ⟨_, only, _, reached⟩ := follow_turn acts (omission who _)
    obtain ⟨_, only', _, reached'⟩ := follow_turn acts' (omission who _)
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (law.symm.trans only ▸ (PMF.mem_support_pure_iff y y).mpr rfl)
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp
      (law'.symm.trans only' ▸ (PMF.mem_support_pure_iff y' y').mpr rfl)
    obtain ⟨action, _, chosen⟩ := choice_of_active acts (omission who _)
    obtain ⟨action', _, chosen'⟩ := choice_of_active acts' (omission who _)
    cases state with
    | none => exact acts.elim
    | some state =>
        cases state' with
        | none => cases same
        | some state' =>
            obtain ⟨_, moved, shows⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
            obtain ⟨_, moved', shows'⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
            change setup.shown y.state = setup.shown y'.state
            rw [← shows, ← shows']
            exact congrArg some (ProtocolState.shown_failure (Option.some.inj same) acts
              (((setup.offeredProtocol true).singletonJoint_self _ _).trans chosen)
              (omission_sent chosen)
              (((setup.offeredProtocol true).singletonJoint_self _ _).trans chosen')
              (omission_sent chosen') moved moved')

end SourceProgram.Setup

end Vegas
