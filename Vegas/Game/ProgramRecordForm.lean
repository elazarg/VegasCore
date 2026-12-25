module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.PublicPlay
public import Vegas.Source.Omission
public import Vegas.Source.ProtocolChoiceFiniteness
public import Vegas.Game.RecordForm.Basic
public import Vegas.Game.IntendedPreservation

@[expose] public section

/-! # The game of a program is in record form

A state of a program splits into what everyone sees and what each player has done
(`Vegas.SourceProgram.Setup.recordForm`). This holds for programs whose initial state is known.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability SourceProgram

namespace SourceProgram.Setup

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- **The game of a program is in record form.** Failures are the actions without a name. -/
@[reducible] def recordForm {initial : State L setup.context}
    (certain : setup.initialDistribution = PMF.pure initial)
    (finite : setup.program.FiniteBindingTypes) (admission : CommitmentInterface setup.program) :
    RecordForm (setup.informationModel admission) where
  Public := Option (PublicState setup.program)
  Private := List (OwnAction Player L)
  Action := OwnAction Player L
  shown := setup.shown
  kept := setup.ownHistory
  name _ := OwnAction.sent
  alone h _ _ := setup.protocol_singleMover admission h.state
  active_running := by
    rintro ⟨state, trace⟩ who acts
    cases state with
    | none => exact acts.elim
    | some state => exact ProtocolState.not_terminal_of_actor who who _ state acts
  active_shown := active_shown
  terminal_shown := by
    rintro ⟨first, _⟩ ⟨second, _⟩ same stopped
    cases first <;> cases second
    · exact stopped
    · cases same
    · cases same
    · exact ProtocolState.terminal_shown (Option.some.inj same) stopped
  finite_available := by
    rintro ⟨state, _⟩ who
    cases state with
    | none => exact Set.finite_empty
    | some state => exact ProtocolView.available_finite who _ finite admission _
  name_injOn := by
    rintro ⟨state, _⟩ who acts
    cases state with
    | none => exact acts.elim
    | some state => exact ProtocolView.sent_injOn who admission _
  info_iff := by
    rintro ⟨first, trace⟩ ⟨second, trace'⟩ who
    refine (setup.protocol_info admission who trace ▸ setup.protocol_info admission who trace' ▸
      Iff.rfl : _ ↔ setup.protocolObserve who first = setup.protocolObserve who second).trans ?_
    constructor
    · intro same
      cases first <;> cases second
      · exact ⟨rfl, rfl⟩
      · cases same
      · cases same
      · exact (ProtocolState.parts_of_observe (Option.some.inj same)).imp_left (congrArg some)
    · rintro ⟨same, histories⟩
      cases alike_of_parts certain who trace trace' same histories with
      | none => rfl
      | some alike => exact congrArg some alike.observe
  fresh := by
    rintro ⟨source, _⟩ joint legal target reached same
    cases source <;> obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
      cases same
  back legal legal' _ _ reached reached' := shown_back legal.1 legal'.1 reached reached'
  other := by
    intro h joint legal target who reached idle
    rw [ownHistory_step who legal reached, ((setup.executionProtocol admission).legalOption_of_legal
      legal who).eq_none_of_inactive _ idle]
    exact List.append_nil _
  own legal legal' _ _ who reached reached' _ same histories :=
    ownHistory_back who legal legal' reached reached'
      (shown_back legal.1 legal'.1 reached reached' same) histories
  law := by
    intro h h' (joint : Player → Option (OwnAction Player L)) legal legal' who acts same histories
    have pairs {h : (setup.executionProtocol admission).History}
        (legal : (setup.executionProtocol admission).Legal h.state joint) :
        (setup.protocolStep h.state joint).map
            (fun target => (setup.shown target, setup.ownHistory who target)) =
          ((setup.protocolStep h.state joint).map setup.shown).map
            (·, setup.ownHistory who h.state ++ (joint who).toList) := by
      rw [PMF.map_comp]
      exact map_congr_on_support _ fun target reached =>
        Prod.ext rfl (ownHistory_step who legal reached)
    refine (pairs legal).trans (Eq.trans ?_ (pairs legal').symm)
    rw [histories, shown_step (admission := admission) same fun other acts' => ?_]
    obtain rfl := setup.protocol_singleMover admission h.state acts acts'
    exact alike_of_parts certain who h.trace h'.trace same histories
  law_idle _ _ idle same :=
    shown_step (admission := admission) same fun who acts => (idle who acts).elim
  faithful := by
    rintro ⟨source, _⟩ joint legal target target' reached reached' same -
    cases source <;> obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
      obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
    · rw [certain, PMF.mem_support_pure_iff] at possible possible'
      rw [possible, possible']
    · exact congrArg some (ProtocolState.step_faithful possible possible' (Option.some.inj same))

/-! ## Failures -/

/-- The players that have failed. -/
def out (state : Option (PublicState setup.program)) : Set Player :=
  state.elim ∅ fun state => ↑(state.defaulted setup.program)

theorem mem_out {state : SourceProgram.ProtocolState setup.program} {who : Player} :
    who ∈ out (setup.shown (some state)) ↔ who ∈ ProtocolState.defaulted setup.program state := by
  rw [← ProtocolState.defaulted_shown]
  exact Finset.mem_coe

end SourceProgram.Setup

end Vegas
