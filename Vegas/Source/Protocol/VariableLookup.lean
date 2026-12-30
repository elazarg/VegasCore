module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.Basic

@[expose] public section

/-! # Looking up a variable by name and kind

A program point holds the variables written so far. A variable can be looked up by its name and
kind, in a state (`Vegas.SourceProgram.State.lookup?`) and at a program point
(`Vegas.SourceProgram.ProtocolState.lookup?`). If the names of the context are distinct, then the
lookup finds the value of the variable (`Vegas.SourceProgram.State.lookup?_eq_of_hasVar`). A step of
the program adds a variable under a fresh name, so it keeps every variable that was found before
(`Vegas.SourceProgram.ProtocolState.lookup?_step`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  [DecidableEq (VarTy Player L)]

/-- The value of the first variable of a state with this name and kind. -/
def State.lookup? :
    {Γ : SourceCtx Player L} → State L Γ → VarId → (kind : VarTy Player L) →
      Option (VarVal L kind)
  | [], _, _, _ => none
  | (current, currentKind) :: _, vars, name, kind =>
      if same : current = name ∧ currentKind = kind then
        some (same.2 ▸ vars current currentKind .here)
      else State.lookup? (fun other otherKind source => vars other otherKind (.there source))
        name kind

/-- The value of a variable of a program point, by name and kind. -/
def ProtocolState.lookup? :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → VarId →
      (kind : VarTy Player L) → Option (VarVal L kind)
  | _, _, .ret _ => fun current => State.lookup? current.state
  | _, _, .sample _ _ _ next => Sum.elim (fun current => State.lookup? current.state)
      (ProtocolState.lookup? next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun current => State.lookup? current.state)
      (ProtocolState.lookup? next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.elim (fun current => State.lookup? current.state)
      (ProtocolState.lookup? next)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Looking up the newest variable by its own name and kind finds its value. -/
theorem State.lookup?_cons_self {Γ : SourceCtx Player L} {x : VarId}
    {kind : VarTy Player L} (value : VarVal L kind) (vars : State L Γ) :
    State.lookup? (Env.cons (x := x) value vars : State L ((x, kind) :: Γ)) x kind =
      some value := by
  rw [State.lookup?.eq_2]
  split_ifs with same
  · rfl
  · exact (same ⟨rfl, rfl⟩).elim

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Adding a variable under another name does not change a lookup. -/
theorem State.lookup?_cons_of_ne {Γ : SourceCtx Player L} {x name : VarId}
    {head : VarTy Player L} (value : VarVal L head) (vars : State L Γ) (other : x ≠ name)
    (kind : VarTy Player L) :
    State.lookup? (Env.cons (x := x) value vars : State L ((x, head) :: Γ)) name kind =
      State.lookup? vars name kind := by
  rw [State.lookup?.eq_2]
  split_ifs with same
  · exact (other same.1).elim
  · rfl

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A found variable is named in the context. -/
theorem State.mem_of_lookup?_eq_some {name : VarId} {kind : VarTy Player L}
    {value : VarVal L kind} :
    ∀ {Γ : SourceCtx Player L} {vars : State L Γ},
      State.lookup? vars name kind = some value → name ∈ Γ.map Prod.fst
  | [], _, found => by simp [State.lookup?] at found
  | (current, currentKind) :: Γ, vars, found => by
      unfold State.lookup? at found
      split_ifs at found with same
      · simp [same.1]
      · exact List.mem_cons_of_mem _ (State.mem_of_lookup?_eq_some found)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- **Lookup at distinct names.** When the names of the context are distinct,
the lookup of a variable by name and kind finds its value. -/
theorem State.lookup?_eq_of_hasVar {Γ : SourceCtx Player L} {name : VarId}
    {kind : VarTy Player L} (source : HasVar Γ name kind) :
    (Γ.map Prod.fst).Nodup → ∀ vars : State L Γ,
      State.lookup? vars name kind = some (vars name kind source) := by
  induction source with
  | here =>
      intro _ vars
      exact State.lookup?_cons_self _ _
  | @there Γ name other kind otherKind source ih =>
      intro distinct vars
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
      have different : other ≠ name := fun same => fresh (same ▸ source.mem_map_fst)
      rw [State.lookup?.eq_2]
      split_ifs with same
      · exact (different same.1).elim
      · exact ih distinct _

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A found variable is the value at a witness of it. -/
theorem State.exists_hasVar_of_lookup?_eq_some {name : VarId} {kind : VarTy Player L}
    {value : VarVal L kind} :
    ∀ {Γ : SourceCtx Player L} {vars : State L Γ},
      State.lookup? vars name kind = some value →
        ∃ source : HasVar Γ name kind, vars.get source = value
  | [], _, found => by simp [State.lookup?] at found
  | (current, currentKind) :: Γ, vars, found => by
      unfold State.lookup? at found
      split_ifs at found with same
      · obtain ⟨rfl, rfl⟩ := same
        exact ⟨.here, Option.some.inj found⟩
      · obtain ⟨source, equal⟩ := State.exists_hasVar_of_lookup?_eq_some found
        exact ⟨.there source, equal⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- States agreeing at every witness of a variable agree on its lookup. -/
theorem lookup?_eq_of_get_eq {name : VarId} {kind : VarTy Player L} :
    ∀ {Γ : SourceCtx Player L} {left right : State L Γ},
      (∀ source : HasVar Γ name kind, left.get source = right.get source) →
        State.lookup? left name kind = State.lookup? right name kind
  | [], _, _, _ => rfl
  | (current, currentKind) :: Γ, left, right, agree => by
      rw [State.lookup?.eq_2, State.lookup?.eq_2]
      split_ifs with found
      · obtain ⟨rfl, rfl⟩ := found
        exact congrArg some (agree .here)
      · exact lookup?_eq_of_get_eq fun source => agree (.there source)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A variable found in a state is found in the state with a fresh variable added. -/
private theorem State.lookup?_cons_of_found {Γ : SourceCtx Player L} {x name : VarId}
    {head : VarTy Player L} (fresh : x ∉ Γ.map Prod.fst) (headValue : VarVal L head)
    {vars : State L Γ} {kind : VarTy Player L} {value : VarVal L kind}
    (found : State.lookup? vars name kind = some value) :
    State.lookup? (Env.cons (x := x) headValue vars : State L ((x, head) :: Γ)) name kind =
      some value := by
  rw [State.lookup?_cons_of_ne _ _ fun same : x = name =>
    fresh (by rw [same]; exact State.mem_of_lookup?_eq_some found)]
  exact found

/-- An entry point finds the variables of its configuration. -/
theorem ProtocolState.lookup?_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) (name : VarId)
    (kind : VarTy Player L) :
    ProtocolState.lookup? program (ProtocolState.entry program config) name kind =
      State.lookup? config.state name kind := by
  cases program <;> rfl

/-- **Variables persist along a step.** A source step keeps every variable it finds,
with its value. -/
theorem ProtocolState.lookup?_step {name : VarId} {kind : VarTy Player L}
    {value : VarVal L kind} : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → {before after : ProtocolState program} →
    {joint : Player → Option (OwnAction Player L)} →
    after ∈ (ProtocolState.step program before joint).support →
    ProtocolState.lookup? program before name kind = some value →
    ProtocolState.lookup? program after name kind = some value
  | _, _, .ret _, _, _, _, reached, found => by
      rw [(PMF.mem_support_pure_iff _ _).mp reached]
      exact found
  | _, _, .sample _ fresh _ next, before, _, _, reached, found => by
      cases before with
      | inl config =>
          simp only [ProtocolState.step, Sum.elim_inl, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, _, rfl⟩ := reached
          change ProtocolState.lookup? next (ProtocolState.entry next _) name kind = some value
          rw [ProtocolState.lookup?_entry]
          exact State.lookup?_cons_of_found fresh _ found
      | inr rest =>
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, inner, rfl⟩ := reached
          exact ProtocolState.lookup?_step next inner found
  | _, _, .commit _ _ fresh _ next, before, _, _, reached, found => by
      cases before with
      | inl config =>
          simp only [ProtocolState.step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          change ProtocolState.lookup? next (ProtocolState.entry next _) name kind = some value
          rw [ProtocolState.lookup?_entry]
          exact State.lookup?_cons_of_found fresh _ found
      | inr rest =>
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, inner, rfl⟩ := reached
          exact ProtocolState.lookup?_step next inner found
  | _, _, .reveal _ _ _ fresh _ _ next, before, _, _, reached, found => by
      cases before with
      | inl config =>
          simp only [ProtocolState.step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          change ProtocolState.lookup? next (ProtocolState.entry next _) name kind = some value
          rw [ProtocolState.lookup?_entry]
          exact State.lookup?_cons_of_found fresh _ found
      | inr rest =>
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, inner, rfl⟩ := reached
          exact ProtocolState.lookup?_step next inner found

end Vegas.SourceProgram
