module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Semantics

@[expose] public section

/-! # Syntax-determined source metadata

Registry and revelation metadata follow the remaining syntax independently of
player decisions. The evaluator retains precisely these fields, allowing a
compiler readout to reconstruct them without another execution semantics.
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The revelations after following the remaining source syntax. -/
def finalRevelations : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Revelations Γ →
      Revelations (terminalCtx program)
  | _, _, .ret _, revelations => revelations
  | _, _, .sample _ _ _ next, revelations => finalRevelations next revelations.weaken
  | _, _, .commit _ _ _ _ next, revelations => finalRevelations next revelations.weaken
  | _, _, .reveal published _ _ _ source _ next, revelations =>
      finalRevelations next (revelations.reveal (published := published) source)

/-- The guard registry obtained after following the remaining source syntax.
It retains every original typed guard and its subject provenance. -/
def finalRegistry : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Registry Γ →
      Registry (terminalCtx program)
  | _, _, .ret _, registry => registry
  | _, _, .sample _ _ _ next, registry => finalRegistry next registry.weaken
  | _, _, .commit name owner _ guard next, registry =>
      let obligation : Obligation _ :=
        { owner := owner, subject := name, payload := _, source := .here,
          guard := guard.weaken }
      finalRegistry next (obligation :: registry.weaken)
  | _, _, .reveal _ _ _ _ _ _ next, registry => finalRegistry next registry.weaken

end Vegas.SourceProgram
