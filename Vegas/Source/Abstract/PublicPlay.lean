module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.Play
public import Vegas.Source.Protocol.PublicState

@[expose] public section

/-! # What a play of a program shows

Everyone sees the public part of the states (`Vegas.SourceProgram.Setup.shown`). A player also
knows what it was given at the start (`Vegas.SourceProgram.Setup.ownInputs`) and what it has done
(`Vegas.SourceProgram.Setup.ownHistory`). The public part of a state
determines the public part of the state before (`Vegas.SourceProgram.Setup.shown_back`), and the
history of a player shows its last action (`Vegas.SourceProgram.Setup.ownHistory_back`). The
three parts determine everything that the player sees
(`Vegas.SourceProgram.Setup.alike_of_parts`).
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (admission : AdmissionRules setup.program)

/-- The public part of a state. Before the start there is nothing to see. -/
def shown (state : setup.ProtocolState) : Option (PublicState setup.program) :=
  state.map (ProtocolState.shown setup.program)

/-- What a player was given at the start. -/
def ownInputs (who : Player) (state : setup.ProtocolState) :
    Option (SourceObservation L who setup.context) :=
  state.map fun point => sourceObserve who (ProtocolState.base setup.program point)

/-- What a player has done. -/
def ownHistory (who : Player) (state : setup.ProtocolState) : List (OwnAction Player L) :=
  state.elim [] (ProtocolState.ownHistory who setup.program)

variable {setup admission}

theorem remaining_shown {first second : setup.ProtocolState}
    (same : setup.shown first = setup.shown second) :
    setup.protocolRemaining first = setup.protocolRemaining second := by
  cases first <;> cases second
  · rfl
  · cases same
  · cases same
  · exact ProtocolState.remaining_shown (Option.some.inj same)

/-- In a legal joint action, every player does something that its view offers. -/
theorem protocol_menu {state : SourceProgram.ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (legal : (setup.disqualificationProtocol admission).Legal (some state) joint) (who : Player) :
    ProtocolView.menu who setup.program admission
      (ProtocolState.observe who setup.program state) (joint who) := by
  have allowed := (setup.disqualificationProtocol admission).legalOption_of_legal legal who
  cases chosen : joint who <;> rw [chosen] at allowed <;> exact allowed

theorem ownHistory_step (who : Player) {before after : setup.ProtocolState}
    {joint : Player → Option (OwnAction Player L)}
    (legal : (setup.disqualificationProtocol admission).Legal before joint)
    (reached : after ∈ (setup.protocolStep before joint).support) :
    setup.ownHistory who after = setup.ownHistory who before ++ (joint who).toList := by
  cases before with
  | none =>
      obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      rw [((setup.disqualificationProtocol admission).legalOption_of_legal legal
        who).eq_none_of_inactive
        _ id]
      exact ProtocolState.ownHistory_entry setup.program who _
  | some before =>
      obtain ⟨target, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      exact ProtocolState.ownHistory_step who (protocol_menu legal who) moved

theorem shown_back {before before' after after' : setup.ProtocolState}
    {joint joint' : Player → Option (OwnAction Player L)}
    (running : ¬ before.elim False (ProtocolState.terminal setup.program))
    (running' : ¬ before'.elim False (ProtocolState.terminal setup.program))
    (reached : after ∈ (setup.protocolStep before joint).support)
    (reached' : after' ∈ (setup.protocolStep before' joint').support)
    (same : setup.shown after = setup.shown after') : setup.shown before = setup.shown before' := by
  have level := (setup.protocol_remaining_step before after joint running reached).symm.trans
    ((congrArg (· + 1) (remaining_shown same)).trans
      (setup.protocol_remaining_step before' after' joint' running' reached'))
  cases before <;> cases before'
  · rfl
  · exact absurd level (Nat.lt_succ_of_le (ProtocolState.remaining_le _ _)).ne'
  · exact absurd level (Nat.lt_succ_of_le (ProtocolState.remaining_le _ _)).ne
  · obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
    exact congrArg some
      (ProtocolState.back level running possible possible' (Option.some.inj same))

theorem active_shown {first second : setup.ProtocolState} {who : Player}
    (same : setup.shown first = setup.shown second)
    (acts : (setup.disqualificationProtocol admission).active first who) :
    (setup.disqualificationProtocol admission).active second who := by
  cases first <;> cases second
  · exact acts
  · cases same
  · cases same
  · exact (ProtocolState.actor_shown who (Option.some.inj same)).symm.trans acts

/-- A history shows what the player did last. -/
theorem ownHistory_back (who : Player) {before before' after after' : setup.ProtocolState}
    {joint joint' : Player → Option (OwnAction Player L)}
    (legal : (setup.disqualificationProtocol admission).Legal before joint)
    (legal' : (setup.disqualificationProtocol admission).Legal before' joint')
    (reached : after ∈ (setup.protocolStep before joint).support)
    (reached' : after' ∈ (setup.protocolStep before' joint').support)
    (same : setup.shown before = setup.shown before')
    (histories : setup.ownHistory who after = setup.ownHistory who after') :
    setup.ownHistory who before = setup.ownHistory who before' ∧ joint who = joint' who := by
  rw [ownHistory_step who legal reached, ownHistory_step who legal' reached'] at histories
  have option := (setup.disqualificationProtocol admission).legalOption_of_legal legal who
  have option' := (setup.disqualificationProtocol admission).legalOption_of_legal legal' who
  cases chosen : joint who <;> cases chosen' : joint' who <;> rw [chosen] at option histories <;>
    rw [chosen'] at option' histories
  · exact ⟨by simpa using histories, rfl⟩
  · exact absurd (active_shown same.symm option'.1) option
  · exact absurd (active_shown same option.1) option'
  · obtain ⟨earlier, last⟩ := List.append_inj' histories rfl
    exact ⟨earlier, congrArg some (List.singleton_inj.mp last)⟩

theorem ownInputs_entry (who : Player) (initial : State L setup.context) :
    setup.ownInputs who (some (ProtocolState.entry setup.program (Config.initial initial))) =
      some (sourceObserve who initial) :=
  congrArg (fun state => some (sourceObserve who state)) (ProtocolState.base_entry _ _)

/-- The inputs do not change. -/
theorem ownInputs_step (who : Player) {before : SourceProgram.ProtocolState setup.program}
    {after : setup.ProtocolState} {joint : Player → Option (OwnAction Player L)}
    (reached : after ∈ (setup.protocolStep (some before) joint).support) :
    setup.ownInputs who after = setup.ownInputs who (some before) := by
  obtain ⟨target, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  exact congrArg (fun state => some (sourceObserve who state))
    (ProtocolState.base_step _ before joint target moved)

theorem ownInputs_back (who : Player) {before before' after after' : setup.ProtocolState}
    {joint joint' : Player → Option (OwnAction Player L)}
    (reached : after ∈ (setup.protocolStep before joint).support)
    (reached' : after' ∈ (setup.protocolStep before' joint').support)
    (same : setup.shown before = setup.shown before')
    (inputs : setup.ownInputs who after = setup.ownInputs who after') :
    setup.ownInputs who before = setup.ownInputs who before' := by
  cases before <;> cases before'
  · rfl
  · cases same
  · cases same
  · exact (ownInputs_step who reached).symm.trans (inputs.trans (ownInputs_step who reached'))

/-- The law of the public part after a step depends on the public part and on what the actor
knows. -/
theorem shown_step {before before' : setup.ProtocolState}
    {joint : Player → Option (OwnAction Player L)}
    (same : setup.shown before = setup.shown before')
    (alike : ∀ who, (setup.disqualificationProtocol admission).active before who →
      Option.Rel (ProtocolState.Alike who setup.program) before before') :
    (setup.protocolStep before joint).map setup.shown =
      (setup.protocolStep before' joint).map setup.shown := by
  cases before <;> cases before'
  · rfl
  · cases same
  · cases same
  · have laws := congrArg (PMF.map some) (ProtocolState.shown_step (joint := joint)
      (Option.some.inj same) fun who acts => by
        cases alike who acts with | some alike => exact alike)
    rw [PMF.map_comp, PMF.map_comp] at laws
    simp only [protocolStep, PMF.map_comp]
    exact laws

/-- What everyone sees, what a player was given and what it has done determine what it knows. -/
theorem alike_of_parts (who : Player) :
    ∀ {first second : setup.ProtocolState}
      (_ : (setup.disqualificationProtocol admission).Trace first)
      (_ : (setup.disqualificationProtocol admission).Trace second),
      setup.shown first = setup.shown second →
        setup.ownInputs who first = setup.ownInputs who second →
          setup.ownHistory who first = setup.ownHistory who second →
            Option.Rel (ProtocolState.Alike who setup.program) first second
  | _, _, .start, .start, _, _, _ => .none
  | _, _, .start, .extend (source := source) _ _ legal reached, same, _, _ => by
      cases source <;> obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
        cases same
  | _, _, .extend (source := source) _ _ legal reached, .start, same, _, _ => by
      cases source <;> obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
        cases same
  | _, _, .extend (source := source) prior joint legal reached,
      .extend (source := source') prior' joint' legal' reached', same, inputs, histories => by
      have before := shown_back legal.1 legal'.1 reached reached' same
      obtain ⟨earlier, action⟩ :=
        ownHistory_back who legal legal' reached reached' before histories
      have alike := alike_of_parts who prior prior' before
        (ownInputs_back who reached reached' before inputs) earlier
      cases alike with
      | none =>
          obtain ⟨_, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, drawn', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          rw [ownInputs_entry, ownInputs_entry] at inputs
          exact .some (ProtocolState.alike_entry _
            ⟨congrArg (DecisionView.mk · _ _) (Option.some.inj inputs), rfl⟩)
      | some alike =>
          obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, moved', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact .some (alike.step action moved moved'
            (Option.some.inj same))

end Vegas.SourceProgram.Setup
