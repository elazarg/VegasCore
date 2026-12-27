module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.FailureChoice
public import Vegas.Source.Language.IndependentInputs
public import Vegas.Source.Abstract.PublicPlay
public import Vegas.Source.Abstract.Omission
public import Vegas.Source.Protocol.ChoiceFiniteness
public import Vegas.Game.RecordForm.Basic
public import Vegas.Game.Program.AbstractPreservation

@[expose] public section

/-! # The game of a program is in record form

A state of a program splits into what everyone sees and, for each player, what it was given and what
it has done (`Vegas.SourceProgram.Setup.recordForm`). This holds if the private inputs of the
players are independent.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability SourceProgram

namespace SourceProgram.Setup

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- What a player was given and what it has done. -/
def kept (who : Player) (state : setup.ProtocolState) :
    Option (SourceObservation L who setup.context) × List (OwnAction Player L) :=
  (setup.ownInputs who state, setup.ownHistory who state)

/-- A state after the draw. -/
private abbrev drawn (setup : Setup (Player := Player) (L := L)) (initial : State L setup.context) :
    setup.ProtocolState :=
  some (ProtocolState.entry setup.program (Config.initial initial))

private theorem drawn_injective : Function.Injective setup.drawn := fun _ _ same =>
  congrArg Config.state (ProtocolState.entry_injective setup.program (Option.some.inj same))

private theorem shown_drawn (initial : State L setup.context) : setup.shown (setup.drawn initial) =
    some (PublicState.entry setup.program (Config.initial initial).shown) :=
  congrArg some (ProtocolState.shown_entry _ _)

private theorem kept_drawn (who : Player) (initial : State L setup.context) :
    kept who (setup.drawn initial) = (some (sourceObserve who initial), []) :=
  Prod.ext (ownInputs_entry who initial) (ProtocolState.ownHistory_entry _ who _)

private theorem joins_drawn (who : Player) {own rest : State L setup.context}
    (same : sourcePublicEnv own = sourcePublicEnv rest) :
    Joins setup.shown kept who (setup.drawn own) (setup.drawn rest)
      (setup.drawn (State.join who own rest)) := by
  refine ⟨?_, ?_, fun other different => ?_⟩
  · rw [shown_drawn, shown_drawn]
    exact congrArg (fun env => some (PublicState.entry setup.program (env, _)))
      (State.publicEnv_join who own rest)
  · rw [kept_drawn, kept_drawn, State.observe_join same]
  · rw [kept_drawn, kept_drawn, State.observe_join_of_ne different]

/-- **The game of a program is in record form**, if the private inputs are independent. Failures are
the actions without a name. -/
@[reducible] def recordForm (independent : setup.IndependentInputs)
    (finite : setup.program.FiniteBindingTypes) (admission : AdmissionRules setup.program) :
    RecordForm (setup.disqualificationModel admission) where
  Public := Option (PublicState setup.program)
  Private who := Option (SourceObservation L who setup.context) × List (OwnAction Player L)
  Action := OwnAction Player L
  shown := setup.shown
  kept := kept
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
      · have same := Option.some.inj same
        have parts := ProtocolState.parts_of_observe same
        exact ⟨congrArg some parts.1, Prod.ext (congrArg some
          (ProtocolState.sourceObserve_base_eq_of_observe_eq who _ _ _ same)) parts.2⟩
    · rintro ⟨same, keeps⟩
      cases alike_of_parts who trace trace' same (congrArg Prod.fst keeps)
        (congrArg Prod.snd keeps) with
      | none => rfl
      | some alike => exact congrArg some alike.observe
  fresh := by
    rintro ⟨source, _⟩ joint legal target reached same
    cases source <;> obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
      cases same
  back legal legal' _ _ reached reached' := shown_back legal.1 legal'.1 reached reached'
  start_idle _ := id
  draw := by
    intro joint legal who _ _ reached reached' same
    obtain ⟨first, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    obtain ⟨second, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
    have public_ : sourcePublicEnv first = sourcePublicEnv second := congrArg Prod.fst
      (ProtocolState.shown_entry_injective setup.program (Option.some.inj same))
    refine ⟨_, _, joins_drawn who public_, joins_drawn who public_.symm, ?_⟩
    have law (initial : State L setup.context) :
        setup.protocolStep none joint (setup.drawn initial) = setup.initialDistribution initial :=
      pmf_map_apply_of_injective _ drawn_injective initial
    change setup.protocolStep none joint _ * setup.protocolStep none joint _ =
      setup.protocolStep none joint _ * setup.protocolStep none joint _
    rw [law, law, law, law]
    exact independent who first second public_
  other := by
    rintro ⟨source, _⟩ joint legal target who later reached idle
    cases source with
    | none => exact (later rfl).elim
    | some source =>
        refine Prod.ext (ownInputs_step who reached) ?_
        change setup.ownHistory who target = _
        rw [ownHistory_step who legal reached,
          ((setup.disqualificationProtocol admission).legalOption_of_legal legal
          who).eq_none_of_inactive
            _ idle]
        exact List.append_nil _
  own legal legal' _ _ who reached reached' same keeps :=
    have before := shown_back legal.1 legal'.1 reached reached' same
    have acts := ownHistory_back who legal legal' reached reached' before (congrArg Prod.snd keeps)
    ⟨Prod.ext (ownInputs_back who reached reached' before (congrArg Prod.fst keeps)) acts.1, acts.2⟩
  law := by
    intro h h' (joint : Player → Option (OwnAction Player L)) legal legal' who acts same keeps
    have pairs {h : (setup.disqualificationProtocol admission).History}
        (legal : (setup.disqualificationProtocol admission).Legal h.state joint)
        (acts : (setup.disqualificationProtocol admission).active h.state who) :
        (setup.protocolStep h.state joint).map
            (fun target => (setup.shown target, kept who target)) =
          ((setup.protocolStep h.state joint).map setup.shown).map
            (·, (kept who h.state).1, (kept who h.state).2 ++ (joint who).toList) := by
      obtain ⟨state, _⟩ := h
      cases state with
      | none => exact acts.elim
      | some state =>
          rw [PMF.map_comp]
          exact map_congr_on_support _ fun target reached => Prod.ext rfl
            (Prod.ext (ownInputs_step who reached) (ownHistory_step who legal reached))
    refine (pairs legal acts).trans (Eq.trans ?_ (pairs legal' (active_shown same acts)).symm)
    rw [keeps, shown_step (admission := admission) same fun other acts' => ?_]
    obtain rfl := setup.protocol_singleMover admission h.state acts acts'
    exact alike_of_parts who h.trace h'.trace same (congrArg Prod.fst keeps)
      (congrArg Prod.snd keeps)
  law_idle _ _ idle same :=
    shown_step (admission := admission) same fun who acts => (idle who acts).elim
  faithful := by
    rintro ⟨source, _⟩ joint legal target target' reached reached' same keeps
    cases source <;> obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
      obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
    · refine congrArg setup.drawn (State.eq_of_observe (congrArg Prod.fst
        (ProtocolState.shown_entry_injective setup.program (Option.some.inj same))) fun who => ?_)
      have seen := congrArg Prod.fst (keeps who)
      exact Option.some.inj
        ((ownInputs_entry who _).symm.trans (seen.trans (ownInputs_entry who _)))
    · exact congrArg some (ProtocolState.step_faithful possible possible' (Option.some.inj same))

/-! ## Failures -/

/-- The players that have failed. -/
def out (state : Option (PublicState setup.program)) : Set Player :=
  state.elim ∅ fun state => ↑(state.disqualified setup.program)

theorem mem_out {state : SourceProgram.ProtocolState setup.program} {who : Player} :
    who ∈ out (setup.shown (some state)) ↔ who ∈ ProtocolState.disqualified setup.program state :=
      by
  rw [← ProtocolState.disqualified_shown]
  exact Finset.mem_coe

end SourceProgram.Setup

end Vegas
