module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.PublicPlay
public import Vegas.Source.Omission
public import Vegas.Source.Unguarded
public import Vegas.Source.ProtocolChoiceFiniteness
public import Vegas.Game.RecordGame.RecordForm.Failures
public import Vegas.Game.IntendedPreservation

@[expose] public section

/-! # The game of a program is a record game

The nodes are the public parts of the states, and a player's record is what it has done
(`Vegas.SourceProgram.Setup.recordForm`). This holds for programs whose initial state is known.
If the guards accept everything, a player fails exactly if it omits an action
(`Vegas.SourceProgram.Setup.failures`).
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

/-- Every player that has not failed can open what it committed. -/
theorem sound_trace (wellFormed : setup.WellFormed) (accepts : setup.program.Unguarded) :
    ∀ {state} (_ : (setup.executionProtocol (.values setup.program)).Trace state),
      state.elim True (ProtocolState.Sound setup.program)
  | _, .start => trivial
  | _, .extend (source := source) prior _ legal reached => by
      have earlier := sound_trace wellFormed accepts prior
      cases source with
      | none =>
          obtain ⟨_, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ProtocolState.sound_entry setup.program fun who _ =>
            (setup.initialConfig_intended wellFormed drawn).intendedFor who
      | some source =>
          obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact (ProtocolState.sound_step (fun who => accepts.offeredMenu (protocol_menu legal who))
            earlier moved).1

/-- The players that have failed. -/
def out (state : Option (PublicState setup.program)) : Set Player :=
  state.elim ∅ fun state => ↑(state.defaulted setup.program)

theorem mem_out {state : SourceProgram.ProtocolState setup.program} {who : Player} :
    who ∈ out (setup.shown (some state)) ↔ who ∈ ProtocolState.defaulted setup.program state := by
  rw [← ProtocolState.defaulted_shown]
  exact Finset.mem_coe

/-- **A program in which players may fail.** They fail by omitting an action. What a player gets
after that depends on what it did. -/
@[reducible] def failures {initial : State L setup.context}
    (certain : setup.initialDistribution = PMF.pure initial)
    (finite : setup.program.FiniteBindingTypes) (wellFormed : setup.WellFormed)
    (accepts : setup.program.Unguarded) {payoff : Player → setup.ProtocolState → ℝ}
    (exit : Player → List (OwnAction Player L) → ℝ)
    (pays : ∀ who {state : SourceProgram.ProtocolState setup.program},
      (setup.executionProtocol (.values setup.program)).Trace (some state) →
        ProtocolState.terminal setup.program state →
        who ∈ ProtocolState.defaulted setup.program state →
          payoff who (some state) = exit who (setup.ownHistory who (some state))) :
    (setup.recordForm certain finite (.values setup.program)).Failures payoff where
  gone := out
  exit := exit
  gone_init _ := id
  gone_step := by
    rintro ⟨source, trace⟩ joint legal target who reached
    cases source with
    | none =>
        obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        rw [mem_out, ProtocolState.defaulted_entry]
        refine iff_of_false (Finset.notMem_empty _) (not_or.mpr ⟨id, ?_⟩)
        rintro ⟨action, chosen, -⟩
        have idle := legal.2 who
        rw [chosen] at idle
        exact idle.1
    | some source =>
        obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        rw [mem_out, mem_out]
        exact (ProtocolState.sound_step (fun who => accepts.offeredMenu (protocol_menu legal who))
          (sound_trace wellFormed accepts trace) moved).2 who
  gone_active := by
    rintro ⟨state, _⟩ who acts gone
    cases state with
    | none => exact acts
    | some state =>
        rw [mem_out, ← ProtocolState.defaulted_observe who] at gone
        exact ProtocolView.actor_ne_of_defaulted who _ _ gone acts
  offered := by
    rintro ⟨state, _⟩ who acts
    cases state with
    | none => exact acts.elim
    | some state =>
        obtain ⟨choice, legal, fails⟩ := ProtocolView.exists_failure_menu who setup.program
          (.values setup.program) (ProtocolState.observe who setup.program state)
        cases choice with
        | none => exact absurd acts legal
        | some action => exact ⟨action, legal.2, OwnAction.sent_eq_none.mpr (fails _ rfl)⟩
  silent := by
    rintro ⟨source, _⟩ ⟨source', _⟩ joint joint' legal legal' target target' who action action'
      same chosen fails chosen' fails' reached reached'
    have acts := legal.2 who
    rw [chosen] at acts
    cases source with
    | none => exact acts.1.elim
    | some source =>
        cases source' with
        | none => cases same
        | some source' =>
            obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
            obtain ⟨_, moved', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
            exact congrArg some (ProtocolState.shown_failure (Option.some.inj same) acts.1 chosen
              fails chosen' fails' moved moved')
  settled := by
    rintro ⟨source, _⟩ joint legal who action chosen -
    have acts := legal.2 who
    rw [chosen] at acts
    cases source with
    | none => exact acts.1.elim
    | some source =>
        obtain ⟨after, same⟩ := ProtocolState.step_eq_pure_of_actor who who _ source joint acts.1
        exact ⟨some after, (congrArg (PMF.map some) same).trans (PMF.pure_map _ _)⟩
  pays := by
    rintro ⟨state, trace⟩ who stopped gone
    cases state with
    | none => exact stopped.elim
    | some state => exact pays who trace stopped (mem_out.mp gone)

/-- The laws of final states of the program in sequential equilibrium. -/
def Results [Fintype Player] (setup : Setup (Player := Player) (L := L))
    (admission : CommitmentInterface setup.program)
    (payoff : Player → setup.ProtocolState → ℝ) : Set (PMF setup.ProtocolState) :=
  {law | ∃ assessment : (setup.informationModel admission).BehavioralAssessment,
    assessment.IsSequentialEquilibrium
      (setup.protocol_decisionRecall admission).decisionInformationAntichain
      (setup.protocol_bounded admission).wellFoundedHistories
      (fun who history => payoff who history.state) ∧
      ((setup.informationModel admission).runBehavioralTerminalFrom
        (setup.protocol_bounded admission).wellFoundedHistories assessment.strategy
          (setup.executionProtocol admission).initHistory).map
            ExecutionProtocol.History.state = law}

end SourceProgram.Setup

end Vegas
