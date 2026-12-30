module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.FailedBinding

@[expose] public section

/-! # Departures from abstract play under arbitrary commitment admission

Irrevocable failed bindings, rejected values and withheld publications each
force a failed reveal of the deviating owner. This property uses the existing
source transitions and allows any choice of commitment admission at each site.
-/

noncomputable section

namespace Vegas.SourceProgram.ProtocolState

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

def OwesFailure (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program) : Prop :=
  Indebted who program state ∨ FailedBinding who program state

theorem owesFailure_step (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program)
    (joint : Player → Option (OwnAction Player L)) (target : ProtocolState program)
    (owed : OwesFailure who program state) (reached : target ∈ (step program state joint).support) :
    OwesFailure who program target :=
  owed.elim (fun indebted => Or.inl (indebted_step who program state joint target indebted reached))
    (fun failed => Or.inr (failedBinding_step who program state joint target failed reached))

theorem failedReveals_pos_of_owesFailure (who : Player) {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) (state : ProtocolState program)
    (owed : OwesFailure who program state) {terminal : Config Player L program.terminalCtx}
    (read : terminalConfig? program state = some terminal) :
    1 ≤ failedReveals program who (publicOutcome program terminal) :=
  owed.elim (fun indebted => failedReveals_pos_of_indebted who program state indebted read)
    (fun failed => failedReveals_pos_of_failedBinding who program state failed read)

/-- Every legal action outside the menu of the abstract game leaves an owner with an
unresolved failed binding or guard debt, including public omission. -/
theorem owesFailure_of_deviation (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : AdmissionRules program) →
    (state : ProtocolState program) → Regular program state →
    (joint : Player → Option (OwnAction Player L)) → (action : OwnAction Player L) →
    joint who = some action →
    ProtocolView.actor who program (observe who program state) = some who →
    action ∈ ProtocolView.available who program admission (observe who program state) →
    action ∉ ProtocolView.offered false who program (observe who program state) →
    ∀ target ∈ (step program state joint).support, OwesFailure who program target
  | _, _, .ret _, _, _, _, _, _, _, acts, _, _, _, _ => by
      simp [ProtocolView.actor] at acts
  | _, _, .sample _ _ _ next, admission, state, regular, joint, action, chosen, acts,
      available, new, target, reached => by
      cases state with
      | inl _ => simp [ProtocolView.actor, observe] at acts
      | inr rest =>
          obtain ⟨after, supported, rfl⟩ := PMF.support_map .. ▸ reached
          exact owesFailure_of_deviation who next admission rest regular joint action
            chosen acts available new after supported
  | _, _, .commit (payload := payload) name owner fresh guard next, admission, state,
      regular, joint, action, chosen, acts, available, new, target, reached => by
      cases state with
      | inl config =>
          have same : owner = who := by
            simpa [ProtocolView.actor, observe, regular.1.not_disqualified owner] using acts
          subst who
          obtain ⟨choice, _admits, rfl⟩ := available
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst target
          rw [chosen, OwnAction.binding_commit]
          cases choice with
          | none => exact Or.inr (failedBinding_entry next _
              (Config.failedBinding_omission config regular.1.unique fresh guard _))
          | some result =>
              cases result with
              | failure => exact Or.inr (failedBinding_entry next _
                  (Config.failedBinding_commit config regular.1.unique fresh guard _))
              | success value =>
                  have rejected : guard.predicts (sourceObserve owner config.state) value =
                      false := by
                    have unexpected :
                        value ∉ predictedValues owner guard (sourceObserve owner config.state) :=
                      fun predicted => new ⟨some value,
                        fun _ same => Option.some.inj same ▸ predicted, nofun, rfl⟩
                    rw [mem_predictedValues_self] at unexpected
                    simpa using unexpected
                  exact Or.inl (indebted_entry next _
                    (regular.1.indebted_commit fresh guard value rejected))
      | inr rest =>
          obtain ⟨after, supported, rfl⟩ := PMF.support_map .. ▸ reached
          exact owesFailure_of_deviation who next (fun site => admission (some site))
            rest regular joint action chosen acts available new after supported
  | _, _, .reveal published owner name fresh source _ next, admission, state, regular,
      joint, action, chosen, acts, available, new, target, reached => by
      cases state with
      | inl config =>
          have same : owner = who := by
            simpa [ProtocolView.actor, observe, regular.1.not_disqualified owner] using acts
          subst who
          obtain ⟨attempt, rfl⟩ := available
          cases attempt with
          | true => exact (new ⟨true, nofun, rfl⟩).elim
          | false =>
              have same := (PMF.mem_support_pure_iff _ _).mp reached
              subst target
              rw [chosen]
              refine Or.inl (Or.inl ⟨rfl, ?_⟩)
              rw [base_entry]
              exact revealSuccessor_result_of_withholding published source config
      | inr rest =>
          obtain ⟨after, supported, rfl⟩ := PMF.support_map .. ▸ reached
          rcases owesFailure_of_deviation who next admission rest regular.2 joint action
            chosen acts available new after supported with indebted | failed
          · exact Or.inl (Or.inr indebted)
          · exact Or.inr (Or.inr failed)

end Vegas.SourceProgram.ProtocolState

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace Config

variable {Γ : SourceCtx Player L} {unresolved : Finset VarId} {config : Config Player L Γ}

omit [IExpr.ResultTypes L] in
/-- A regular configuration owes no failed reveal. -/
theorem Regular.not_indebted (regular : config.Regular unresolved) (who : Player) :
    ¬ config.Indebted who unresolved := by
  intro indebted
  obtain ⟨obligation, member, _, _, value, bound, rejects⟩ := indebted.pending
  rw [regular.predicted obligation member value bound] at rejects
  cases rejects

omit [IExpr.ResultTypes L] in
/-- A regular configuration has no failed binding. -/
theorem Regular.not_failedBinding (regular : config.Regular unresolved) (who : Player) :
    ¬ config.FailedBinding who unresolved := by
  intro failed
  obtain ⟨_, _, source, _, failure⟩ := failed.pending
  obtain ⟨value, success⟩ := regular.bound source
  rw [success] at failure
  cases failure

end Config

namespace ProtocolState

/-- A point of the abstract game has no failed reveal or debt. -/
theorem Regular.not_indebted (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    Regular program state → ¬ Indebted who program state
  | _, _, .ret _, _, regular =>
      Config.Regular.not_indebted (unresolved := ∅) regular who
  | _, _, .sample _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact Config.Regular.not_indebted regular.1 who
      | inr rest => exact Regular.not_indebted who next rest regular
  | _, _, .commit _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact Config.Regular.not_indebted regular.1 who
      | inr rest => exact Regular.not_indebted who next rest regular
  | _, _, .reveal _ _ _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact Config.Regular.not_indebted regular.1 who
      | inr rest =>
          rintro (⟨_, failure⟩ | indebted)
          · obtain ⟨value, success⟩ := regular.1
            rw [success] at failure
            cases failure
          · exact Regular.not_indebted who next rest regular.2 indebted

/-- A point of the abstract game has no failed binding. -/
theorem Regular.not_failedBinding (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (state : ProtocolState program) → Regular program state → ¬ FailedBinding who program state
  | _, _, .ret _, _, regular =>
      Config.Regular.not_failedBinding (unresolved := ∅) regular who
  | _, _, .sample _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact Config.Regular.not_failedBinding regular.1 who
      | inr rest => exact Regular.not_failedBinding who next rest regular
  | _, _, .commit _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact Config.Regular.not_failedBinding regular.1 who
      | inr rest => exact Regular.not_failedBinding who next rest regular
  | _, _, .reveal _ _ _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact Config.Regular.not_failedBinding regular.1 who
      | inr rest =>
          rintro (⟨_, failure⟩ | failed)
          · obtain ⟨value, success⟩ := regular.1
            rw [success] at failure
            cases failure
          · exact Regular.not_failedBinding who next rest regular.2 failed

/-- **Regular points owe nothing.** No player owes a failure at a point of the
abstract game. -/
theorem Regular.not_owesFailure (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program)
    (regular : Regular program state) : ¬ OwesFailure who program state := by
  rintro (indebted | failed)
  · exact Regular.not_indebted who program state regular indebted
  · exact Regular.not_failedBinding who program state regular failed

end ProtocolState

end Vegas.SourceProgram
