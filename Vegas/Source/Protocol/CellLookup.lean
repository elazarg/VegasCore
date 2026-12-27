module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.Basic

@[expose] public section

/-! # Looking up a cell by name and kind

A program point holds the cells written so far. A cell can be looked up by its name and kind, in
a state (`Vegas.SourceProgram.State.cell?`) and at a program point
(`Vegas.SourceProgram.ProtocolState.cell?`). If the names of the context are distinct, then the
lookup finds the value of the cell (`Vegas.SourceProgram.State.cell?_eq_of_hasVar`). A step of the
program adds a cell under a fresh name, so it keeps every cell that was found before
(`Vegas.SourceProgram.ProtocolState.cell?_step`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  [DecidableEq (CellTy Player L)]

/-- The value of the first cell of a state with this name and kind. -/
def State.cell? :
    {Γ : SourceCtx Player L} → State L Γ → VarId → (kind : CellTy Player L) →
      Option (CellVal L kind)
  | [], _, _, _ => none
  | (current, currentKind) :: _, cells, name, kind =>
      if same : current = name ∧ currentKind = kind then
        some (same.2 ▸ cells current currentKind .here)
      else State.cell? (fun other otherKind source => cells other otherKind (.there source))
        name kind

/-- The value of a cell of a program point, by name and kind. -/
def ProtocolState.cell? :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → VarId →
      (kind : CellTy Player L) → Option (CellVal L kind)
  | _, _, .ret _ => fun current => State.cell? current.state
  | _, _, .sample _ _ _ next => Sum.elim (fun current => State.cell? current.state)
      (ProtocolState.cell? next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun current => State.cell? current.state)
      (ProtocolState.cell? next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.elim (fun current => State.cell? current.state)
      (ProtocolState.cell? next)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Looking up the newest cell by its own name and kind finds its value. -/
theorem State.cell?_cons_self {Γ : SourceCtx Player L} {x : VarId}
    {kind : CellTy Player L} (value : CellVal L kind) (cells : State L Γ) :
    State.cell? (Env.cons (x := x) value cells : State L ((x, kind) :: Γ)) x kind =
      some value := by
  rw [State.cell?.eq_2]
  split_ifs with same
  · rfl
  · exact (same ⟨rfl, rfl⟩).elim

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- Adding a cell under another name does not change a lookup. -/
theorem State.cell?_cons_of_ne {Γ : SourceCtx Player L} {x name : VarId}
    {head : CellTy Player L} (value : CellVal L head) (cells : State L Γ) (other : x ≠ name)
    (kind : CellTy Player L) :
    State.cell? (Env.cons (x := x) value cells : State L ((x, head) :: Γ)) name kind =
      State.cell? cells name kind := by
  rw [State.cell?.eq_2]
  split_ifs with same
  · exact (other same.1).elim
  · rfl

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A found cell is named in the context. -/
theorem State.mem_of_cell?_eq_some {name : VarId} {kind : CellTy Player L}
    {value : CellVal L kind} :
    ∀ {Γ : SourceCtx Player L} {cells : State L Γ},
      State.cell? cells name kind = some value → name ∈ Γ.map Prod.fst
  | [], _, found => by simp [State.cell?] at found
  | (current, currentKind) :: Γ, cells, found => by
      unfold State.cell? at found
      split_ifs at found with same
      · simp [same.1]
      · exact List.mem_cons_of_mem _ (State.mem_of_cell?_eq_some found)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- **Lookup at distinct names.** When the names of the context are distinct,
the lookup of a cell by name and kind finds its value. -/
theorem State.cell?_eq_of_hasVar {Γ : SourceCtx Player L} {name : VarId}
    {kind : CellTy Player L} (source : HasVar Γ name kind) :
    (Γ.map Prod.fst).Nodup → ∀ cells : State L Γ,
      State.cell? cells name kind = some (cells name kind source) := by
  induction source with
  | here =>
      intro _ cells
      exact State.cell?_cons_self _ _
  | @there Γ name other kind otherKind source ih =>
      intro distinct cells
      obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp distinct
      have different : other ≠ name := fun same => fresh (same ▸ source.mem_map_fst)
      rw [State.cell?.eq_2]
      split_ifs with same
      · exact (different same.1).elim
      · exact ih distinct _

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A found cell is the value at a witness of it. -/
theorem State.exists_hasVar_of_cell?_eq_some {name : VarId} {kind : CellTy Player L}
    {value : CellVal L kind} :
    ∀ {Γ : SourceCtx Player L} {cells : State L Γ},
      State.cell? cells name kind = some value →
        ∃ source : HasVar Γ name kind, cells.get source = value
  | [], _, found => by simp [State.cell?] at found
  | (current, currentKind) :: Γ, cells, found => by
      unfold State.cell? at found
      split_ifs at found with same
      · obtain ⟨rfl, rfl⟩ := same
        exact ⟨.here, Option.some.inj found⟩
      · obtain ⟨source, equal⟩ := State.exists_hasVar_of_cell?_eq_some found
        exact ⟨.there source, equal⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- States agreeing at every witness of a cell agree on its lookup. -/
theorem cell?_eq_of_get_eq {name : VarId} {kind : CellTy Player L} :
    ∀ {Γ : SourceCtx Player L} {left right : State L Γ},
      (∀ source : HasVar Γ name kind, left.get source = right.get source) →
        State.cell? left name kind = State.cell? right name kind
  | [], _, _, _ => rfl
  | (current, currentKind) :: Γ, left, right, agree => by
      rw [State.cell?.eq_2, State.cell?.eq_2]
      split_ifs with found
      · obtain ⟨rfl, rfl⟩ := found
        exact congrArg some (agree .here)
      · exact cell?_eq_of_get_eq fun source => agree (.there source)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A cell found in a state is found in the state with a fresh cell added. -/
private theorem State.cell?_cons_of_found {Γ : SourceCtx Player L} {x name : VarId}
    {head : CellTy Player L} (fresh : x ∉ Γ.map Prod.fst) (headValue : CellVal L head)
    {cells : State L Γ} {kind : CellTy Player L} {value : CellVal L kind}
    (found : State.cell? cells name kind = some value) :
    State.cell? (Env.cons (x := x) headValue cells : State L ((x, head) :: Γ)) name kind =
      some value := by
  rw [State.cell?_cons_of_ne _ _ fun same : x = name =>
    fresh (by rw [same]; exact State.mem_of_cell?_eq_some found)]
  exact found

/-- An entry point finds the cells of its configuration. -/
theorem ProtocolState.cell?_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) (name : VarId)
    (kind : CellTy Player L) :
    ProtocolState.cell? program (ProtocolState.entry program config) name kind =
      State.cell? config.state name kind := by
  cases program <;> rfl

/-- **Cells persist along a step.** A source step keeps every cell it finds,
with its value. -/
theorem ProtocolState.cell?_step {name : VarId} {kind : CellTy Player L}
    {value : CellVal L kind} : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → {before after : ProtocolState program} →
    {joint : Player → Option (OwnAction Player L)} →
    after ∈ (ProtocolState.step program before joint).support →
    ProtocolState.cell? program before name kind = some value →
    ProtocolState.cell? program after name kind = some value
  | _, _, .ret _, _, _, _, reached, found => by
      rw [(PMF.mem_support_pure_iff _ _).mp reached]
      exact found
  | _, _, .sample _ fresh _ next, before, _, _, reached, found => by
      cases before with
      | inl config =>
          simp only [ProtocolState.step, Sum.elim_inl, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, _, rfl⟩ := reached
          change ProtocolState.cell? next (ProtocolState.entry next _) name kind = some value
          rw [ProtocolState.cell?_entry]
          exact State.cell?_cons_of_found fresh _ found
      | inr rest =>
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, inner, rfl⟩ := reached
          exact ProtocolState.cell?_step next inner found
  | _, _, .commit _ _ fresh _ next, before, _, _, reached, found => by
      cases before with
      | inl config =>
          simp only [ProtocolState.step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          change ProtocolState.cell? next (ProtocolState.entry next _) name kind = some value
          rw [ProtocolState.cell?_entry]
          exact State.cell?_cons_of_found fresh _ found
      | inr rest =>
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, inner, rfl⟩ := reached
          exact ProtocolState.cell?_step next inner found
  | _, _, .reveal _ _ _ fresh _ _ next, before, _, _, reached, found => by
      cases before with
      | inl config =>
          simp only [ProtocolState.step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          change ProtocolState.cell? next (ProtocolState.entry next _) name kind = some value
          rw [ProtocolState.cell?_entry]
          exact State.cell?_cons_of_found fresh _ found
      | inr rest =>
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image]
            at reached
          obtain ⟨_, inner, rfl⟩ := reached
          exact ProtocolState.cell?_step next inner found

end Vegas.SourceProgram
