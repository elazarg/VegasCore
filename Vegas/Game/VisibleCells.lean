module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphLayout
public import Vegas.EventGraph.Information
public import Vegas.Source.CellLookup
public import Vegas.Source.IntendedForPlayer
public import Vegas.Source.ProtocolTermination

@[expose] public section

/-! # What a player knows about the cells of a program point

If a player observes two program points alike, then they leave the same number of instructions
(`Vegas.SourceProgram.ProtocolState.remaining_eq_of_observe`), and every cell that the player can
see has the same value at both (`Vegas.visibleCellsAgree_of_observe`).

As long as a player follows the rules, its commitments hold values
(`Vegas.SourceProgram.ProtocolState.cell?_commitment_success`). A commitment that it has revealed
(`Vegas.SourceProgram.ProtocolState.RevealedInto`) has the value that was published
(`Vegas.SourceProgram.ProtocolState.cell?_eq_of_revealedInto`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Equal observations of one player are at the same program point, so the
same number of instructions remains. -/
theorem ProtocolState.remaining_eq_of_observe (who : Player) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    {first second : ProtocolState program} →
    observe who program first = observe who program second →
    remaining program first = remaining program second
  | _, _, .ret _, _, _, _ => rfl
  | _, _, .sample _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq] at same
      · rfl
      · exact remaining_eq_of_observe who next same
  | _, _, .commit _ _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq] at same
      · rfl
      · exact remaining_eq_of_observe who next same
  | _, _, .reveal _ _ _ _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq] at same
      · rfl
      · exact remaining_eq_of_observe who next same

/-- The current configuration of a program point, with its context. -/
def ProtocolState.currentConfig : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program →
      Σ Δ : SourceCtx Player L, Config Player L Δ
  | _, _, .ret _ => fun config => ⟨_, config⟩
  | _, _, .sample _ _ _ next => Sum.elim (fun config => ⟨_, config⟩) (currentConfig next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun config => ⟨_, config⟩) (currentConfig next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.elim (fun config => ⟨_, config⟩) (currentConfig next)

/-- The commitment cell `name` of a configuration is revealed into the
publication cell `published`. -/
def Config.RevealedInto {Γ : SourceCtx Player L} (config : Config Player L Γ) (owner : Player)
    (payload : L.Ty) (name published : VarId) : Prop :=
  ∃ (source : HasVar Γ name (.commitment owner payload))
    (cell : HasVar Γ published (.publication payload)),
    config.revelations source = .revealed cell

/-- The commitment cell `name` is revealed into the publication cell `published`
at the current configuration of a program point. -/
def ProtocolState.RevealedInto {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program) (owner : Player)
    (payload : L.Ty) (name published : VarId) : Prop :=
  (ProtocolState.currentConfig program state).2.RevealedInto owner payload name published

/-- If a program point is intended for a player, then so is its current configuration. -/
theorem ProtocolState.intendedFor_currentConfig {who : Player} : ∀ {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) {state : ProtocolState program},
    IntendedFor who program state →
      ∃ unresolved, (currentConfig program state).2.IntendedFor who unresolved
  | _, _, .ret _, _, intended => ⟨∅, intended⟩
  | _, _, .sample _ _ _ next, state, intended | _, _, .commit _ _ _ _ next, state, intended
  | _, _, .reveal _ _ _ _ _ _ next, state, intended => by
      cases state with
      | inl _ => exact ⟨_, intended⟩
      | inr rest => exact intendedFor_currentConfig next intended

section CellLookup

variable [DecidableEq (CellTy Player L)]

/-- A lookup at a program point is a lookup in its current configuration. -/
theorem ProtocolState.cell?_eq_currentConfig (name : VarId) (kind : CellTy Player L) :
    ∀ {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
      (state : ProtocolState program),
      cell? program state name kind = State.cell? (currentConfig program state).2.state name kind
  | _, _, .ret _, _ => rfl
  | _, _, .sample _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact cell?_eq_currentConfig name kind next rest
  | _, _, .commit _ _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact cell?_eq_currentConfig name kind next rest
  | _, _, .reveal _ _ _ _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact cell?_eq_currentConfig name kind next rest

omit [IExpr.ResultTypes L] [DecidableEq (CellTy Player L)] in
/-- Equal observations of one player agree on every cell visible to that player. -/
private theorem get_eq_of_sourceObserve {who : Player} {Γ : SourceCtx Player L}
    {left right : State L Γ} (same : sourceObserve who left = sourceObserve who right)
    {name : VarId} {kind : CellTy Player L} (visible : (cellField kind).VisibleTo who)
    (source : HasVar Γ name kind) : left.get source = right.get source := by
  have cell := congrArg (fun observation => observation.cells name kind source) same
  cases kind with
  | publicData _ => exact cell
  | publication _ => exact cell
  | commitment owner _ =>
      have mine : owner = who := visible
      subst mine
      simp only [sourceObserve_commitment, ↓reduceIte] at cell
      exact Option.some.inj cell
  | privateInput owner _ =>
      have mine : owner = who := visible
      subst mine
      simp only [sourceObserve_privateInput, ↓reduceIte] at cell
      exact Option.some.inj cell

omit [IExpr.ResultTypes L] in
/-- Equal observations of one player give equal lookups of every cell visible
to that player. -/
theorem State.cell?_eq_of_sourceObserve {who : Player} {name : VarId}
    {kind : CellTy Player L} (visible : (cellField kind).VisibleTo who)
    {Γ : SourceCtx Player L} {left right : State L Γ}
    (same : sourceObserve who left = sourceObserve who right) :
    State.cell? left name kind = State.cell? right name kind :=
  cell?_eq_of_get_eq fun source => get_eq_of_sourceObserve same visible source

/-- Equal observations of one player give equal lookups, at the two program
points, of every cell visible to that player. -/
theorem ProtocolState.cell?_eq_of_observe {who : Player} {name : VarId}
    {kind : CellTy Player L} (visible : (cellField kind).VisibleTo who) :
    ∀ {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
      {first second : ProtocolState program},
      observe who program first = observe who program second →
        cell? program first name kind = cell? program second name kind
  | _, _, .ret _, _, _, same =>
      State.cell?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
  | _, _, .sample _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
      · exact State.cell?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
      · exact cell?_eq_of_observe visible next same
  | _, _, .commit _ _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
      · exact State.cell?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
      · exact cell?_eq_of_observe visible next same
  | _, _, .reveal _ _ _ _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
      · exact State.cell?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
      · exact cell?_eq_of_observe visible next same

/-- **The commitments of a player who follows the rules hold values.** -/
theorem ProtocolState.cell?_commitment_success {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program} {owner : Player}
    (intended : IntendedFor owner program state) {name : VarId} {payload : L.Ty}
    {found : PublicationResult (L.Val payload)}
    (lookup : cell? program state name (.commitment owner payload) = some found) :
    ∃ value, found = .success value := by
  rw [cell?_eq_currentConfig] at lookup
  obtain ⟨_, current⟩ := intendedFor_currentConfig program intended
  obtain ⟨source, rfl⟩ := State.exists_hasVar_of_cell?_eq_some lookup
  exact current.bound source

/-- **What a player who follows the rules reveals is published.** -/
theorem ProtocolState.cell?_eq_of_revealedInto {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program} {owner : Player}
    (intended : IntendedFor owner program state) {payload : L.Ty} {name published : VarId}
    (revealed : RevealedInto program state owner payload name published) :
    cell? program state name (.commitment owner payload) =
      cell? program state published (.publication payload) := by
  obtain ⟨_, current⟩ := intendedFor_currentConfig program intended
  obtain ⟨source, cell, recorded⟩ := revealed
  have publishes : ((currentConfig program state).2.revelations source).result _ = _ :=
    current.publishes source (by simp only [recorded, Revelation.isRevealed])
  rw [recorded] at publishes
  rw [cell?_eq_currentConfig, cell?_eq_currentConfig,
    State.cell?_eq_of_hasVar source current.unique, State.cell?_eq_of_hasVar cell current.unique]
  exact congrArg some publishes.symm

end CellLookup

end Vegas.SourceProgram

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [DecidableEq (CellTy Player L)]

/-- **Indistinguishable points agree on visible cells.** At two program points
one player observes alike, every cell visible to that player has the same
lookup. -/
theorem visibleCellsAgree_of_observe {p q : ProtocolState setup.program} {who : Player}
    (sameView : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program q)
    (name : VarId) {kind : CellTy Player L} (visible : (cellField kind).VisibleTo who) :
    ProtocolState.cell? setup.program p name kind =
      ProtocolState.cell? setup.program q name kind :=
  ProtocolState.cell?_eq_of_observe visible setup.program sameView

end Vegas
