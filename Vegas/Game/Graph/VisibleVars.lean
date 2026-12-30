module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Layout
public import Vegas.EventGraph.Information.Basic
public import Vegas.Source.Protocol.VariableLookup
public import Vegas.Source.Abstract.ForPlayer
public import Vegas.Source.Protocol.Termination

@[expose] public section

/-! # What a player knows about the variables of a program point

If a player observes two program points alike, then every variable that the player can see has the
same value at both (`Vegas.visibleVarsAgree_of_observe`).

As long as a player follows the rules, its commitments hold values
(`Vegas.SourceProgram.ProtocolState.lookup?_commitment_success`). A commitment that it has revealed
(`Vegas.SourceProgram.ProtocolState.RevealedInto`) has the value that was published
(`Vegas.SourceProgram.ProtocolState.lookup?_eq_of_revealedInto`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The current configuration of a program point, with its context. -/
def ProtocolState.currentConfig : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program →
      Σ Δ : SourceCtx Player L, Config Player L Δ
  | _, _, .ret _ => fun config => ⟨_, config⟩
  | _, _, .sample _ _ _ next => Sum.elim (fun config => ⟨_, config⟩) (currentConfig next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun config => ⟨_, config⟩) (currentConfig next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.elim (fun config => ⟨_, config⟩) (currentConfig next)

/-- The commitment variable `name` of a configuration is revealed into the
publication variable `published`. -/
def Config.RevealedInto {Γ : SourceCtx Player L} (config : Config Player L Γ) (owner : Player)
    (payload : L.Ty) (name published : VarId) : Prop :=
  ∃ (source : HasVar Γ name (.commitment owner payload))
    (var : HasVar Γ published (.publication payload)),
    config.revelations source = .revealed var

/-- The commitment variable `name` is revealed into the publication variable `published`
at the current configuration of a program point. -/
def ProtocolState.RevealedInto {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program) (owner : Player)
    (payload : L.Ty) (name published : VarId) : Prop :=
  (ProtocolState.currentConfig program state).2.RevealedInto owner payload name published

/-- If a program point is regular for a player, then so is its current configuration. -/
theorem ProtocolState.regularFor_currentConfig {who : Player} : ∀ {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) {state : ProtocolState program},
    RegularFor who program state →
      ∃ unresolved, (currentConfig program state).2.RegularFor who unresolved
  | _, _, .ret _, _, abstract => ⟨∅, abstract⟩
  | _, _, .sample _ _ _ next, state, abstract | _, _, .commit _ _ _ _ next, state, abstract
  | _, _, .reveal _ _ _ _ _ _ next, state, abstract => by
      cases state with
      | inl _ => exact ⟨_, abstract⟩
      | inr rest => exact regularFor_currentConfig next abstract

section VarLookup

variable [DecidableEq (VarTy Player L)]

/-- A lookup at a program point is a lookup in its current configuration. -/
theorem ProtocolState.lookup?_eq_currentConfig (name : VarId) (kind : VarTy Player L) :
    ∀ {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
      (state : ProtocolState program),
      lookup? program state name kind = State.lookup? (currentConfig program state).2.state name
          kind
  | _, _, .ret _, _ => rfl
  | _, _, .sample _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact lookup?_eq_currentConfig name kind next rest
  | _, _, .commit _ _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact lookup?_eq_currentConfig name kind next rest
  | _, _, .reveal _ _ _ _ _ _ next, state => by
      cases state with
      | inl _ => rfl
      | inr rest => exact lookup?_eq_currentConfig name kind next rest

omit [IExpr.ResultTypes L] [DecidableEq (VarTy Player L)] in
/-- Equal observations of one player agree on every variable visible to that player. -/
private theorem get_eq_of_sourceObserve {who : Player} {Γ : SourceCtx Player L}
    {left right : State L Γ} (same : sourceObserve who left = sourceObserve who right)
    {name : VarId} {kind : VarTy Player L} (visible : (varField kind).VisibleTo who)
    (source : HasVar Γ name kind) : left.get source = right.get source := by
  have var := congrArg (fun observation => observation.vars name kind source) same
  cases kind with
  | publicData _ => exact var
  | publication _ => exact var
  | commitment owner _ =>
      have mine : owner = who := visible
      subst mine
      simp only [sourceObserve_commitment, ↓reduceIte] at var
      exact Option.some.inj var
  | privateInput owner _ =>
      have mine : owner = who := visible
      subst mine
      simp only [sourceObserve_privateInput, ↓reduceIte] at var
      exact Option.some.inj var

omit [IExpr.ResultTypes L] in
/-- Equal observations of one player give equal lookups of every variable visible
to that player. -/
theorem State.lookup?_eq_of_sourceObserve {who : Player} {name : VarId}
    {kind : VarTy Player L} (visible : (varField kind).VisibleTo who)
    {Γ : SourceCtx Player L} {left right : State L Γ}
    (same : sourceObserve who left = sourceObserve who right) :
    State.lookup? left name kind = State.lookup? right name kind :=
  lookup?_eq_of_get_eq fun source => get_eq_of_sourceObserve same visible source

/-- Equal observations of one player give equal lookups, at the two program
points, of every variable visible to that player. -/
theorem ProtocolState.lookup?_eq_of_observe {who : Player} {name : VarId}
    {kind : VarTy Player L} (visible : (varField kind).VisibleTo who) :
    ∀ {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
      {first second : ProtocolState program},
      observe who program first = observe who program second →
        lookup? program first name kind = lookup? program second name kind
  | _, _, .ret _, _, _, same =>
      State.lookup?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
  | _, _, .sample _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
      · exact State.lookup?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
      · exact lookup?_eq_of_observe visible next same
  | _, _, .commit _ _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
      · exact State.lookup?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
      · exact lookup?_eq_of_observe visible next same
  | _, _, .reveal _ _ _ _ _ _ next, first, second, same => by
      cases first <;> cases second <;> simp only [observe, Sum.elim_inl, Sum.elim_inr,
        reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at same
      · exact State.lookup?_eq_of_sourceObserve visible (congrArg DecisionView.observation same)
      · exact lookup?_eq_of_observe visible next same

/-- **The commitments of a player who follows the rules hold values.** -/
theorem ProtocolState.lookup?_commitment_success {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program} {owner : Player}
    (regular : RegularFor owner program state) {name : VarId} {payload : L.Ty}
    {found : PublicationResult (L.Val payload)}
    (lookup : lookup? program state name (.commitment owner payload) = some found) :
    ∃ value, found = .success value := by
  rw [lookup?_eq_currentConfig] at lookup
  obtain ⟨_, current⟩ := regularFor_currentConfig program regular
  obtain ⟨source, rfl⟩ := State.exists_hasVar_of_lookup?_eq_some lookup
  exact current.bound source

/-- **What a player who follows the rules reveals is published.** -/
theorem ProtocolState.lookup?_eq_of_revealedInto {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program} {owner : Player}
    (regular : RegularFor owner program state) {payload : L.Ty} {name published : VarId}
    (revealed : RevealedInto program state owner payload name published) :
    lookup? program state name (.commitment owner payload) =
      lookup? program state published (.publication payload) := by
  obtain ⟨_, current⟩ := regularFor_currentConfig program regular
  obtain ⟨source, var, recorded⟩ := revealed
  have publishes : ((currentConfig program state).2.revelations source).result _ = _ :=
    current.publishes source (by simp only [recorded, Revelation.isRevealed])
  rw [recorded] at publishes
  rw [lookup?_eq_currentConfig, lookup?_eq_currentConfig,
    State.lookup?_eq_of_hasVar source current.unique, State.lookup?_eq_of_hasVar var current.unique]
  exact congrArg some publishes.symm

end VarLookup

end Vegas.SourceProgram

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [DecidableEq (VarTy Player L)]

/-- **Indistinguishable points agree on visible variables.** At two program points
one player observes alike, every variable visible to that player has the same
lookup. -/
theorem visibleVarsAgree_of_observe {p q : ProtocolState setup.program} {who : Player}
    (sameView : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program q)
    (name : VarId) {kind : VarTy Player L} (visible : (varField kind).VisibleTo who) :
    ProtocolState.lookup? setup.program p name kind =
      ProtocolState.lookup? setup.program q name kind :=
  ProtocolState.lookup?_eq_of_observe visible setup.program sameView

end Vegas
