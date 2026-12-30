module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.FailedBindingDeviation
public import Vegas.Source.Abstract.ForPlayer
public import Vegas.Source.Protocol.Disqualification
public import Vegas.Source.Language.PublicObservation

@[expose] public section

/-! # Disqualified players and available failure choices

A hidden unusable binding is handled by failed-binding debt. It does not disqualify its
owner before a public omission or failed publication. Every active decision
admits a public failure choice, independently of binding admission.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ProtocolState

/-- A source point regular for one player keeps that player publicly active. -/
theorem not_disqualified_of_regularFor (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    RegularFor who program state → who ∉ disqualified program state
  | _, _, .ret _, _, regular => regular.active
  | _, _, .sample _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.active
      | inr rest => exact not_disqualified_of_regularFor who next rest regular
  | _, _, .commit _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.active
      | inr rest => exact not_disqualified_of_regularFor who next rest regular
  | _, _, .reveal _ _ _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.active
      | inr rest => exact not_disqualified_of_regularFor who next rest regular

/-- A player's view determines what it observes of the variables of the program
point's entry context. -/
theorem sourceObserve_base_eq_of_observe_eq (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (left right : ProtocolState program) →
    observe who program left = observe who program right →
      sourceObserve who (base program left) = sourceObserve who (base program right)
  | _, _, .ret _, _, _, same => congrArg DecisionView.observation same
  | _, _, .sample _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact congrArg DecisionView.observation (Sum.inl.inj same)
          | inr _ => cases same
      | inr first =>
          cases right with
          | inl _ => cases same
          | inr second =>
              exact sourceObserve_tail_eq
                (sourceObserve_base_eq_of_observe_eq who next first second (Sum.inr.inj same))
  | _, _, .commit _ _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact congrArg DecisionView.observation (Sum.inl.inj same)
          | inr _ => cases same
      | inr first =>
          cases right with
          | inl _ => cases same
          | inr second =>
              exact sourceObserve_tail_eq
                (sourceObserve_base_eq_of_observe_eq who next first second (Sum.inr.inj same))
  | _, _, .reveal _ _ _ _ _ _ next, left, right, same => by
      cases left with
      | inl first =>
          cases right with
          | inl second => exact congrArg DecisionView.observation (Sum.inl.inj same)
          | inr _ => cases same
      | inr first =>
          cases right with
          | inl _ => cases same
          | inr second =>
              exact sourceObserve_tail_eq
                (sourceObserve_base_eq_of_observe_eq who next first second (Sum.inr.inj same))

/-- No position of abstract play has a disqualified player. -/
theorem not_disqualified_of_regular (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId}
    →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    Regular program state → who ∉ disqualified program state
  | _, _, .ret _, _, regular => regular.not_disqualified who
  | _, _, .sample _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.1.not_disqualified who
      | inr rest => exact not_disqualified_of_regular who next rest regular
  | _, _, .commit _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.1.not_disqualified who
      | inr rest => exact not_disqualified_of_regular who next rest regular
  | _, _, .reveal _ _ _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.1.not_disqualified who
      | inr rest => exact not_disqualified_of_regular who next rest regular.2

/-- Every failed publication created by a completed instruction has its owner
in the current set of disqualified players. Setup publication variables are
not generated instructions and impose no initialization premise here. -/
def PublicationsDisqualified : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → Prop
  | _, _, .ret _ => fun _ => True
  | _, _, .sample _ _ _ next => Sum.elim (fun _ => True) (PublicationsDisqualified next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun _ => True) (PublicationsDisqualified next)
  | _, _, .reveal _ owner _ _ _ _ next => Sum.elim (fun _ => True)
      (fun rest => ((base next rest).get .here = .failure → owner ∈ disqualified next rest) ∧
        PublicationsDisqualified next rest)

/-- No generated instruction has completed at entry, for any incoming configuration. -/
theorem publicationsDisqualified_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) :
    PublicationsDisqualified program (entry program config) := by
  cases program <;> trivial

/-- Every step preserves that failed publications disqualify their owners. -/
theorem publicationsDisqualified_step : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (before after : ProtocolState program) →
    (joint : Player → Option (OwnAction Player L)) →
    PublicationsDisqualified program before → after ∈ (step program before joint).support →
    PublicationsDisqualified program after
  | _, _, .ret _, _, _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, before, after, joint, valid, reached => by
      cases before with
      | inl config =>
          obtain ⟨value, _, rfl⟩ := PMF.support_map .. ▸ reached
          exact publicationsDisqualified_entry next _
      | inr rest =>
          obtain ⟨target, supported, rfl⟩ := PMF.support_map .. ▸ reached
          exact publicationsDisqualified_step next rest target joint valid supported
  | _, _, .commit _ _ _ _ next, before, after, joint, valid, reached => by
      cases before with
      | inl config =>
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst after
          exact publicationsDisqualified_entry next _
      | inr rest =>
          obtain ⟨target, supported, rfl⟩ := PMF.support_map .. ▸ reached
          exact publicationsDisqualified_step next rest target joint valid supported
  | _, _, .reveal published owner name _ selected _ next,
      before, after, joint, valid, reached => by
      cases before with
      | inl config =>
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst after
          refine ⟨?_, publicationsDisqualified_entry next _⟩
          rw [base_entry, disqualified_entry]
          intro failed
          rw [revealSuccessor_disqualified_of_failure published selected config _ failed]
          exact Finset.mem_insert_self owner _
      | inr rest =>
          obtain ⟨target, supported, rfl⟩ := PMF.support_map .. ▸ reached
          refine ⟨?_, publicationsDisqualified_step next rest target joint valid.2 supported⟩
          intro failed
          have earlier : (base next rest).get .here = .failure := by
            rw [← base_step next rest joint target supported]
            exact failed
          exact disqualified_step next rest target joint supported (valid.1 earlier)

/-- The complete terminal configuration retains the current disqualifications. -/
theorem disqualified_eq_of_terminalConfig : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    {final : Config Player L program.terminalCtx} → terminalConfig? program state = some final →
    disqualified program state = final.disqualified
  | _, _, .ret _, _, _, read => by cases read; rfl
  | _, _, .sample _ _ _ next, state, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest => exact disqualified_eq_of_terminalConfig next rest read
  | _, _, .commit _ _ _ _ next, state, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest => exact disqualified_eq_of_terminalConfig next rest read
  | _, _, .reveal _ _ _ _ _ _ next, state, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest => exact disqualified_eq_of_terminalConfig next rest read

/-- An owed failure at a terminal point is a generated failed publication;
unresolved guard or binding debt cannot remain at the empty terminal obligation set. -/
theorem disqualified_of_owesFailure_of_publicationsDisqualified (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    PublicationsDisqualified program state → OwesFailure who program state →
    {final : Config Player L program.terminalCtx} → terminalConfig? program state = some final →
    who ∈ final.disqualified
  | _, _, .ret _, _, _, owed, _, _ =>
      owed.elim (fun debt => (Config.Indebted.not_resolved debt).elim)
        (fun debt => (Config.FailedBinding.not_resolved debt).elim)
  | _, _, .sample _ _ _ next, state, valid, owed, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest =>
          exact disqualified_of_owesFailure_of_publicationsDisqualified who next rest valid owed
            read
  | _, _, .commit _ _ _ _ next, state, valid, owed, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest =>
          exact disqualified_of_owesFailure_of_publicationsDisqualified who next rest valid owed
            read
  | _, _, .reveal _ owner _ _ _ _ next, state, valid, owed, final, read => by
      cases state with
      | inl _ => cases read
      | inr rest =>
          have published : (owner = who ∧ (base next rest).get .here = .failure) →
              who ∈ final.disqualified := by
            rintro ⟨rfl, failed⟩
            rw [← disqualified_eq_of_terminalConfig next rest read]
            exact valid.1 failed
          rcases owed with (failed | debt) | (failed | debt)
          · exact published failed
          · exact disqualified_of_owesFailure_of_publicationsDisqualified who next rest valid.2
              (Or.inl debt) read
          · exact published failed
          · exact disqualified_of_owesFailure_of_publicationsDisqualified who next rest valid.2
              (Or.inr debt) read

end ProtocolState

namespace ProtocolView

/-- A disqualified player never becomes the active actor again. -/
theorem actor_ne_of_disqualified (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (view : ProtocolView who program) →
    who ∈ disqualified who program view → actor who program view ≠ some who
  | _, _, .ret _, _, _ => by simp [actor]
  | _, _, .sample _ _ _ next, view, inactive => by
      cases view with
      | inl _ => simp [actor]
      | inr later => exact actor_ne_of_disqualified who next later inactive
  | _, _, .commit _ owner _ _ next, view, inactive => by
      cases view with
      | inl current =>
          by_cases own : owner = who
          · subst owner
            change who ∈ current.disqualified at inactive
            simp [actor, inactive]
          · simp [actor, own]
      | inr later => exact actor_ne_of_disqualified who next later inactive
  | _, _, .reveal _ owner _ _ _ _ next, view, inactive => by
      cases view with
      | inl current =>
          by_cases own : owner = who
          · subst owner
            change who ∈ current.disqualified at inactive
            simp [actor, inactive]
          · simp [actor, own]
      | inr later => exact actor_ne_of_disqualified who next later inactive

end ProtocolView

namespace Setup

/-- Every initialized source history records the disqualification of every failed
publication generated by the program; initial hidden variables need no such premise. -/
theorem publicationsDisqualified_trace (setup : Setup (Player := Player) (L := L))
    (admission : AdmissionRules setup.program) :
    ∀ {state} (_ : (setup.disqualificationProtocol admission).Trace state),
      state.elim True (ProtocolState.PublicationsDisqualified setup.program)
  | _, .start => trivial
  | _, .extend (source := before) (target := after) prior joint _ reached => by
      have earlier := setup.publicationsDisqualified_trace admission prior
      cases before with
      | none =>
          change after ∈ (setup.initialDistribution.map fun initial =>
            some (ProtocolState.entry setup.program (Config.initial initial))).support at reached
          obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ reached
          exact ProtocolState.publicationsDisqualified_entry setup.program _
      | some state =>
          change after ∈ ((ProtocolState.step setup.program state joint).map some).support
            at reached
          obtain ⟨target, supported, rfl⟩ := PMF.support_map .. ▸ reached
          exact ProtocolState.publicationsDisqualified_step setup.program state target joint
            earlier supported

/-- At the end of a play, a player that owed a failure is disqualified. The failure can come from a
commitment that only fails when it is revealed. -/
theorem disqualified_of_owesFailure_trace (setup : Setup (Player := Player) (L := L))
    (admission : AdmissionRules setup.program)
    {state : SourceProgram.ProtocolState setup.program}
    (trace : (setup.disqualificationProtocol admission).Trace (some state)) (who : Player)
    (owed : ProtocolState.OwesFailure who setup.program state)
    {final : Config Player L setup.program.terminalCtx}
    (read : ProtocolState.terminalConfig? setup.program state = some final) : who ∈
        final.disqualified :=
  ProtocolState.disqualified_of_owesFailure_of_publicationsDisqualified who setup.program state
    (setup.publicationsDisqualified_trace admission trace) owed read

end Setup

end Vegas.SourceProgram
