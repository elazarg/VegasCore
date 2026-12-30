module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.VisibleVars
public import Vegas.Source.Protocol.PublicState

@[expose] public section

/-! # The public part of a program point and its public variables

Two program points at the same instruction, with the same record of failures, have the same public
part exactly if their public variables have the same values
(`Vegas.SourceProgram.ProtocolState.lookup?_eq_of_shown`,
`Vegas.SourceProgram.ProtocolState.shown_eq_of_vars`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] in
/-- The public environment has the values of all public variables. -/
theorem get_eq_of_sourcePublicEnv : ∀ {Γ : SourceCtx Player L} {left right : State L Γ},
    sourcePublicEnv left = sourcePublicEnv right → ∀ {name : VarId} {kind : VarTy Player L},
      (varField kind).IsPublic → ∀ source : HasVar Γ name kind,
        left.get source = right.get source
  | (_, head) :: Γ, left, right, same, name, kind, isPublic, source => by
      have rest : sourcePublicEnv (Γ := Γ) (fun _ _ h => left.get (HasVar.there h)) =
          sourcePublicEnv (Γ := Γ) (fun _ _ h => right.get (HasVar.there h)) := by
        cases head with
        | publicData | publication =>
            exact funext fun _ => funext fun _ => funext fun member =>
              congrArg (fun env => env.get (.there member)) same
        | commitment | privateInput => exact same
      cases source with
      | there source => exact get_eq_of_sourcePublicEnv rest isPublic source
      | here =>
          cases head with
          | publicData => exact congrArg (fun env => env.get .here) same
          | publication payload =>
              exact (IExpr.ResultTypes.valueEquiv payload).symm.injective
                (congrArg (fun env => env.get .here) same)
          | commitment | privateInput => exact isPublic.elim

section Vars

variable [DecidableEq (VarTy Player L)]

/-- Points with the same public part have the same public variables. -/
theorem ProtocolState.lookup?_eq_of_shown {name : VarId} {kind : VarTy Player L}
    (isPublic : (varField kind).IsPublic) {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {p q : ProtocolState program}
    (same : shown program p = shown program q) :
    lookup? program p name kind = lookup? program q name kind := by
  have entry {Γ : SourceCtx Player L} {first second : Config Player L Γ}
      (same : first.shown = second.shown) :
      State.lookup? first.state name kind = State.lookup? second.state name kind :=
    lookup?_eq_of_get_eq (get_eq_of_sourcePublicEnv (congrArg Prod.fst same) isPublic)
  induction program with
  | ret => exact entry same
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases p <;> cases q
      · exact entry (Sum.inl.inj same)
      · cases same
      · cases same
      · exact ih (Sum.inr.inj same)

/-- **The public part of a point can be read from its public variables.** -/
theorem ProtocolState.shown_eq_of_vars {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} (distinct : (Γ.map Prod.fst).Nodup)
    {p q : ProtocolState program} (position : remaining program p = remaining program q)
    (fails : disqualifications program p = disqualifications program q)
    (old : ∀ {name kind}, HasVar Γ name kind → (varField kind).IsPublic →
      lookup? program p name kind = lookup? program q name kind)
    (new : ∀ event : Fin (eventCount program), (varField (eventVar program event).2).IsPublic →
      lookup? program p (eventVar program event).1 (eventVar program event).2 =
        lookup? program q (eventVar program event).1 (eventVar program event).2) :
    shown program p = shown program q := by
  have entry {Γ : SourceCtx Player L} (distinct : (Γ.map Prod.fst).Nodup)
      {first second : Config Player L Γ} (fails : first.disqualifications =
        second.disqualifications)
      (old : ∀ {name kind}, HasVar Γ name kind → (varField kind).IsPublic →
        State.lookup? first.state name kind = State.lookup? second.state name kind) :
      first.shown = second.shown := by
    have vars {name kind} (source : HasVar Γ name kind) (isPublic : (varField kind).IsPublic) :
        first.state.get source = second.state.get source := by
      have same := old source isPublic
      rw [State.lookup?_eq_of_hasVar source distinct,
        State.lookup?_eq_of_hasVar source distinct] at same
      exact Option.some.inj same
    exact Prod.ext (sourcePublicEnv_congr _ _ (fun source => vars source trivial)
      fun source => vars source trivial) fails
  induction program with
  | ret => exact entry distinct fails old
  | sample _ fresh _ next ih | commit _ _ fresh _ next ih | reveal _ _ _ fresh _ _ next ih =>
      cases p with
      | inl first =>
          cases q with
          | inl second => exact congrArg Sum.inl (entry distinct fails old)
          | inr rest =>
              have bound := remaining_le next rest
              change instructionCount next + 1 = remaining next rest at position
              omega
      | inr first =>
          cases q with
          | inl _ =>
              have bound := remaining_le next first
              change remaining next first = instructionCount next + 1 at position
              omega
          | inr second =>
              refine congrArg Sum.inr (ih (List.nodup_cons.mpr ⟨fresh, distinct⟩) position fails
                (fun source isPublic => ?_) fun event => new event.succ)
              cases source with
              | here => exact new ⟨0, Nat.succ_pos _⟩ isPublic
              | there source => exact old source isPublic

end Vars

end Vegas.SourceProgram
