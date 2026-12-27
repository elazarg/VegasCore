module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.Setup

@[expose] public section

/-! # Public absorbing disqualifications along source protocol steps -/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ProtocolView

/-- The complete record of disqualifications visible at the current program point. -/
def disqualifications (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolView who program → Disqualifications Player
  | _, _, .ret _ => DecisionView.disqualifications
  | _, _, .sample _ _ _ next => Sum.elim DecisionView.disqualifications (disqualifications who next)
  | _, _, .commit _ _ _ _ next =>
      Sum.elim DecisionView.disqualifications (disqualifications who next)
  | _, _, .reveal _ _ _ _ _ _ next =>
      Sum.elim DecisionView.disqualifications (disqualifications who next)

/-- The same disqualification status at every source program point. -/
def disqualified (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (view : ProtocolView who program) : Finset Player :=
  (disqualifications who program view).disqualified

end ProtocolView

namespace ProtocolState

/-- The complete record of disqualifications retained by the current configuration. -/
def disqualifications : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → Disqualifications Player
  | _, _, .ret _ => Config.disqualifications
  | _, _, .sample _ _ _ next => Sum.elim Config.disqualifications (disqualifications next)
  | _, _, .commit _ _ _ _ next => Sum.elim Config.disqualifications (disqualifications next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.elim Config.disqualifications (disqualifications next)

@[simp] theorem disqualifications_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) :
    disqualifications program (entry program config) = config.disqualifications := by
  cases program <;> rfl

/-- Every player observes the same complete record of disqualifications. -/
theorem disqualifications_observe (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    ProtocolView.disqualifications who program (observe who program state) = disqualifications
      program state
  | _, _, .ret _, _ => rfl
  | _, _, .sample _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact disqualifications_observe who next rest
  | _, _, .commit _ _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact disqualifications_observe who next rest
  | _, _, .reveal _ _ _ _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact disqualifications_observe who next rest

/-- Public absorbing disqualifications at the current source program point. -/
def disqualified {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program) : Finset Player :=
  (disqualifications program state).disqualified

@[simp] theorem disqualified_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) :
    disqualified program (entry program config) = config.disqualified := by
  cases program <;> rfl

/-- Disqualification membership is read from the complete record of disqualifications. -/
theorem disqualified_eq_disqualifications {Γ : SourceCtx Player L} {names : Finset VarId}
    (program : SourceProgram Player L Γ names) (point : ProtocolState program) :
    ProtocolState.disqualified program point =
      (ProtocolState.disqualifications program point).disqualified := rfl

/-- Every player observes the complete disqualification status. -/
theorem disqualified_observe (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program) :
    ProtocolView.disqualified who program (observe who program state) = disqualified program state
      := by
  exact congrArg Disqualifications.disqualified (disqualifications_observe who program state)

/-- Even arbitrary joint actions cannot restore a disqualified player. -/
theorem disqualified_step : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (before after : ProtocolState program) →
    (joint : Player → Option (OwnAction Player L)) →
    after ∈ (step program before joint).support →
      disqualified program before ⊆ disqualified program after
  | _, _, .ret _, before, after, joint, reached => by
      have same := (PMF.mem_support_pure_iff _ _).mp reached
      subst after
      exact Finset.Subset.refl _
  | _, _, .sample name _ _ next, before, after, joint, reached => by
      cases before with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image] at reached
          obtain ⟨value, _, rfl⟩ := reached
          simp only [disqualified, disqualifications, Sum.elim_inl, Sum.elim_inr,
            disqualifications_entry]
          change config.disqualified ⊆ (sampleSuccessor name config value).disqualified
          rw [sampleSuccessor_disqualified]
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          exact disqualified_step next rest target joint supported
  | _, _, .commit name owner _ guard next, before, after, joint, reached => by
      cases before with
      | inl config =>
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst after
          simp only [disqualified, disqualifications, Sum.elim_inl, Sum.elim_inr,
            disqualifications_entry]
          change config.disqualified ⊆
            (commitSuccessor name guard config
              (OwnAction.binding owner name _ (joint owner))).disqualified
          exact commitSuccessor_disqualified_mono name guard config
            (OwnAction.binding owner name _ (joint owner))
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          exact disqualified_step next rest target joint supported
  | _, _, .reveal published owner name _ source _ next, before, after, joint, reached => by
      cases before with
      | inl config =>
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst after
          simp only [disqualified, disqualifications, Sum.elim_inl, Sum.elim_inr,
            disqualifications_entry]
          change config.disqualified ⊆
            (revealSuccessor published source config
              (OwnAction.disclosure (joint owner))).disqualified
          exact revealSuccessor_disqualified_mono published source config
            (OwnAction.disclosure (joint owner))
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          exact disqualified_step next rest target joint supported

end ProtocolState

end Vegas.SourceProgram
