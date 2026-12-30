module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.Guard

@[expose] public section

/-! # Failure-aware source language

The source context distinguishes public data, persistent private inputs,
commitments, and publication results. The `Open` index tracks commitments:
each receives one resolution, and `ret` requires no outstanding commitment.
Private inputs are ordinary immutable values supplied at setup. They carry no
publication obligation and have no direct guard or public-expression reads.

A guard is declared at its subject's commitment, where it constrains the
committing player: it reads public variables and that player's own commitments.
It is a list of clauses. Each clause is checked once, at the reveal that
publishes the last of its own inputs, and a failed input discharges only the
clauses that read it.
`Revelations` records statically where each commitment has been resolved.
-/

namespace Vegas

inductive VarTy (Player : Type) (L : IExpr) where
  | publicData (payload : L.Ty)
  | privateInput (owner : Player) (payload : L.Ty)
  | commitment (owner : Player) (payload : L.Ty)
  | publication (payload : L.Ty)

abbrev SourceCtx (Player : Type) (L : IExpr) := Ctx (VarTy Player L)

/-- Private inputs hold ordinary values. Commitments retain the result their
owner's attempt would publish; a `.failure` binding is unopenable. -/
abbrev VarVal {Player : Type} (L : IExpr) : VarTy Player L → Type
  | .publicData τ => L.Val τ
  | .privateInput _ τ => L.Val τ
  | .commitment _ τ => PublicationResult (L.Val τ)
  | .publication τ => PublicationResult (L.Val τ)

abbrev State {Player : Type} (L : IExpr) (Γ : SourceCtx Player L) :=
  Env (VarVal (Player := Player) L) Γ

/-- Where a private variable's result is public: nowhere yet, or in a publication
variable of the context. -/
inductive Revelation {Player : Type} {L : IExpr} (Γ : SourceCtx Player L)
    (payload : L.Ty) where
  | unrevealed
  | revealed {name : VarId} (var : HasVar Γ name (.publication payload))

namespace Revelation

variable {Player : Type} {L : IExpr} {Γ : SourceCtx Player L} {payload : L.Ty}

def isRevealed : Revelation Γ payload → Bool
  | .unrevealed => false
  | .revealed _ => true

/-- The published result. An unrevealed variable reads as failure only to keep this
function total: a guard is checked only once all of its inputs are revealed. -/
def result (state : State L Γ) : Revelation Γ payload → PublicationResult (L.Val payload)
  | .unrevealed => .failure
  | .revealed var => state.get var

def weaken {name : VarId} {kind : VarTy Player L} :
    Revelation Γ payload → Revelation ((name, kind) :: Γ) payload
  | .unrevealed => .unrevealed
  | .revealed published => .revealed (.there published)

@[simp] theorem isRevealed_weaken {name : VarId} {kind : VarTy Player L}
    (revelation : Revelation Γ payload) :
    (revelation.weaken (name := name) (kind := kind)).isRevealed = revelation.isRevealed := by
  cases revelation <;> rfl

@[simp] theorem result_weaken {name : VarId} {kind : VarTy Player L}
    (revelation : Revelation Γ payload) (head : VarVal L kind) (state : State L Γ) :
    (revelation.weaken (name := name)).result (Env.cons head state) =
      revelation.result state := by
  cases revelation <;> rfl

end Revelation

/-- The static publication status of every commitment in scope. -/
abbrev Revelations {Player : Type} {L : IExpr} (Γ : SourceCtx Player L) :=
  ∀ {owner : Player} {payload : L.Ty} {name : VarId},
    HasVar Γ name (.commitment owner payload) → Revelation Γ payload

namespace Revelations

variable {Player : Type} {L : IExpr} {Γ : SourceCtx Player L}

/-- No initial commitment is revealed. -/
def initial (Γ : SourceCtx Player L) : Revelations Γ := fun _ => .unrevealed

/-- Extend across a new variable. A new commitment is unrevealed. -/
def weaken {name : VarId} {kind : VarTy Player L} (revelations : Revelations Γ) :
    Revelations ((name, kind) :: Γ) :=
  fun h =>
    match h.tail? with
    | none => .unrevealed
    | some h => (revelations h).weaken

/-- Reveal `source` into the publication variable at the head of the context. -/
def reveal {owner : Player} {payload : L.Ty} {name published : VarId}
    (revelations : Revelations Γ) (source : HasVar Γ name (.commitment owner payload)) :
    Revelations ((published, .publication payload) :: Γ) :=
  fun h =>
    match h.tail? with
    | none => .unrevealed
    | some h =>
        match h.sameVar? source with
        | some same => (VarTy.commitment.inj same.down.2).2 ▸ .revealed .here
        | none => (revelations h).weaken

@[simp] theorem weaken_there {name : VarId} {kind : VarTy Player L}
    (revelations : Revelations Γ) {owner : Player} {payload : L.Ty} {private_ : VarId}
    (h : HasVar Γ private_ (.commitment owner payload)) :
    revelations.weaken (name := name) (kind := kind) (.there h) = (revelations h).weaken :=
  rfl

@[simp] theorem reveal_source {owner : Player} {payload : L.Ty} {name published : VarId}
    (revelations : Revelations Γ) (source : HasVar Γ name (.commitment owner payload)) :
    revelations.reveal (published := published) source (.there source) = .revealed .here := by
  simp only [reveal, HasVar.tail?_there, HasVar.sameVar?_self]

theorem reveal_of_ne {owner : Player} {payload : L.Ty} {name published : VarId}
    (revelations : Revelations Γ) (source : HasVar Γ name (.commitment owner payload))
    {readOwner : Player} {readPayload : L.Ty} {readName : VarId}
    (h : HasVar Γ readName (.commitment readOwner readPayload)) (different : readName ≠ name) :
    revelations.reveal (published := published) source (.there h) = (revelations h).weaken := by
  simp only [reveal, HasVar.tail?_there, HasVar.sameVar?_eq_none_of_ne h source different]

end Revelations

/-- A guard input is ordinary public data, a publication result, or the eventual
publication of the guard author's own commitment. It cannot read private inputs
or raw commitment bindings. -/
inductive SourceGuardRead {Player : Type} {L : IExpr} (Γ : SourceCtx Player L)
    (author : Player) :
    L.Ty → Type where
  | publicData {x τ} (h : HasVar Γ x (.publicData τ)) : SourceGuardRead Γ author τ
  | commitment {x τ} (h : HasVar Γ x (.commitment author τ)) : SourceGuardRead Γ author τ
  | publication {x τ} (h : HasVar Γ x (.publication τ)) : SourceGuardRead Γ author τ

namespace SourceGuardRead

variable {Player : Type} {L : IExpr} {Γ : SourceCtx Player L} {author : Player} {τ : L.Ty}

def revealed (revelations : Revelations Γ) : SourceGuardRead Γ author τ → Bool
  | .publicData _ | .publication _ => true
  | .commitment h => (revelations h).isRevealed

def result (revelations : Revelations Γ) (state : State L Γ) :
    SourceGuardRead Γ author τ → PublicationResult (L.Val τ)
  | .publicData h => .success (state.get h)
  | .commitment h => (revelations h).result state
  | .publication h => state.get h

def weaken {x : VarId} {kind : VarTy Player L} :
    SourceGuardRead Γ author τ → SourceGuardRead ((x, kind) :: Γ) author τ
  | .publicData h => .publicData (.there h)
  | .commitment h => .commitment (.there h)
  | .publication h => .publication (.there h)

@[simp] theorem revealed_weaken {x : VarId} {kind : VarTy Player L}
    (read : SourceGuardRead Γ author τ) (revelations : Revelations Γ) :
    (read.weaken (x := x) (kind := kind)).revealed revelations.weaken =
      read.revealed revelations := by
  cases read <;> simp [revealed, weaken]

@[simp] theorem result_weaken {x : VarId} {kind : VarTy Player L}
    (read : SourceGuardRead Γ author τ) (revelations : Revelations Γ)
    (head : VarVal L kind) (state : State L Γ) :
    (read.weaken (x := x)).result revelations.weaken (Env.cons head state) =
      read.result revelations state := by
  cases read <;> simp [result, weaken]

end SourceGuardRead

/-- One condition on a committed value: its code and where each input is read. -/
structure SourceClause {Player : Type} (L : IExpr) (Γ : SourceCtx Player L)
    (author : Player) (subject : VarId) (payload : L.Ty)
    extends GuardCode L subject payload where
  reads : ∀ {x τ}, HasVar schema x τ → SourceGuardRead Γ author τ

namespace SourceClause

variable {Player : Type} {L : IExpr} {Γ : SourceCtx Player L}
variable {author : Player} {subject : VarId} {payload : L.Ty}

/-- Whether every input read by the code is published. The subject is tracked
by the obligation that retains the clause. -/
def readsRevealed (clause : SourceClause L Γ author subject payload)
    (revelations : Revelations Γ) : Bool :=
  clause.allReads fun h => (clause.reads h).revealed revelations

/-- Decide the clause on its subject's result and its inputs' published results. -/
def accepts (clause : SourceClause L Γ author subject payload)
    (subjectResult : PublicationResult (L.Val payload)) (revelations : Revelations Γ)
    (state : State L Γ) : Bool :=
  clause.toGuardCode.accepts subjectResult fun h _ => (clause.reads h).result revelations state

/-- Extend a clause across a newly introduced source variable. -/
def weaken {name : VarId} {kind : VarTy Player L}
    (clause : SourceClause L Γ author subject payload) :
    SourceClause L ((name, kind) :: Γ) author subject payload where
  toGuardCode := clause.toGuardCode
  reads := fun h => (clause.reads h).weaken

@[simp] theorem readsRevealed_weaken {name : VarId} {kind : VarTy Player L}
    (clause : SourceClause L Γ author subject payload) (revelations : Revelations Γ) :
    (clause.weaken (name := name) (kind := kind)).readsRevealed revelations.weaken =
      clause.readsRevealed revelations := by
  simp only [readsRevealed, weaken, SourceGuardRead.revealed_weaken]

end SourceClause

/-- The guard of a commitment: the clauses that its value must all satisfy. Each clause has its
own completing reveal, and a failed input discharges only the clauses that read it. -/
structure SourceGuard {Player : Type} (L : IExpr) (Γ : SourceCtx Player L)
    (author : Player) (subject : VarId) (payload : L.Ty) where
  clauses : List (SourceClause L Γ author subject payload)

namespace SourceGuard

variable {Player : Type} {L : IExpr} {Γ : SourceCtx Player L}
variable {author : Player} {subject : VarId} {payload : L.Ty}

/-- A guard with one clause. -/
def single (clause : SourceClause L Γ author subject payload) :
    SourceGuard L Γ author subject payload := ⟨[clause]⟩

end SourceGuard

def SourcePublicCtx {Player : Type} (L : IExpr) [R : IExpr.ResultTypes L] :
    SourceCtx Player L → Ctx L.Ty
  | [] => []
  | (x, .publicData τ) :: Γ => (x, τ) :: SourcePublicCtx L Γ
  | (_, .commitment _ _) :: Γ => SourcePublicCtx L Γ
  | (_, .privateInput _ _) :: Γ => SourcePublicCtx L Γ
  | (x, .publication τ) :: Γ => (x, R.result τ) :: SourcePublicCtx L Γ

/-- Straight-line source syntax with structural publication accounting. -/
inductive SourceProgram (Player : Type) [DecidableEq Player] (L : IExpr)
    [IExpr.ResultTypes L] : SourceCtx Player L → Finset VarId → Type where
  | ret {Γ} (payoffs : List (Player × L.Expr (SourcePublicCtx L Γ) L.int)) :
      SourceProgram Player L Γ ∅
  | sample {Γ Open} (name : VarId) {payload : L.Ty}
      (fresh : name ∉ Γ.map Prod.fst) (law : L.DistExpr (SourcePublicCtx L Γ) payload)
      (next : SourceProgram Player L ((name, .publicData payload) :: Γ) Open) :
      SourceProgram Player L Γ Open
  | commit {Γ Open} (name : VarId) (owner : Player) {payload : L.Ty}
      (fresh : name ∉ Γ.map Prod.fst) (guard : SourceGuard L Γ owner name payload)
      (next : SourceProgram Player L ((name, .commitment owner payload) :: Γ)
        (insert name Open)) : SourceProgram Player L Γ Open
  | reveal {Γ Open} (published : VarId) (owner : Player) (name : VarId) {payload : L.Ty}
      (fresh : published ∉ Γ.map Prod.fst)
      (source : HasVar Γ name (.commitment owner payload))
      (unresolved : name ∈ Open)
      (next : SourceProgram Player L ((published, .publication payload) :: Γ)
        (Open.erase name)) : SourceProgram Player L Γ Open

namespace SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Initial commitments that require resolution. Private inputs are excluded. -/
def commitmentNames : SourceCtx Player L → Finset VarId
  | [] => ∅
  | (name, .commitment _ _) :: Γ => insert name (commitmentNames Γ)
  | (_, .privateInput _ _) :: Γ => commitmentNames Γ
  | (_, .publicData _) :: Γ | (_, .publication _) :: Γ => commitmentNames Γ

end SourceProgram

end Vegas
