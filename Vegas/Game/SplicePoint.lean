module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.VisibleCells

@[expose] public section

/-! # Splicing two source points for a player

The splice of two program points `mine` and `others` for a player `who`
(`Vegas.SourceProgram.ProtocolState.splicePoint`) is `mine` with every cell that
is not hidden for `who` (`Vegas.CellTy.hiddenOwner?`) swapped to the value
`others` holds there: it keeps `who`'s private inputs and commitments from
`mine` and takes every other player's from `others`.

With at most two players, the splice of two points the other player observes
alike finds every initial cell of `mine`
(`Vegas.initialCellsAt_splicePoint_of_two_players`): a cell is hidden for `who`,
or the other player sees it.
-/

noncomputable section

namespace Vegas

/-- The player whose hidden initial cell a cell of this type is: the owner of a
private input or of a commitment, and nobody for public cells. -/
def CellTy.hiddenOwner? {Player : Type} {L : IExpr} : CellTy Player L → Option Player
  | .privateInput owner _ => some owner
  | .commitment owner _ => some owner
  | .publicData _ | .publication _ => none

end Vegas

namespace Vegas.SourceProgram

section Swap

variable {Player : Type} {L : IExpr}

variable (Player L) in
/-- **A cell swap.** An involution on cell values, by name and kind. -/
structure CellSwap where
  /-- The swap of the value of a cell with this name and kind. -/
  cell : VarId → (kind : CellTy Player L) → CellVal L kind → CellVal L kind
  cell_involutive : ∀ name kind, Function.Involutive (cell name kind)

namespace CellSwap

variable (swap : CellSwap Player L)

/-- The swap of a typed source state, cell by cell. -/
def state {Γ : SourceCtx Player L} (cells : State L Γ) : State L Γ :=
  fun name kind source => swap.cell name kind (cells name kind source)

/-- The swap of an own action: a commitment's choice is swapped under its name. -/
def action : OwnAction Player L → OwnAction Player L
  | .commit owner name payload choice =>
      .commit owner name payload (choice.map (swap.cell name (.commitment owner payload)))
  | .reveal owner name disclose => .reveal owner name disclose

/-- The swap of every player's action list. -/
def history (actions : History Player L) : History Player L :=
  fun who => (actions who).map swap.action

variable [IExpr.ResultTypes L]

/-- The swap of a configuration: of its cells and its action lists. -/
def config {Γ : SourceCtx Player L} (current : Config Player L Γ) : Config Player L Γ :=
  ⟨swap.state current.state, current.registry, current.revelations, swap.history current.history,
    current.defaults⟩

variable [DecidableEq Player]

/-- **The swap of a program point.** -/
def protocolState : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → ProtocolState program
  | _, _, .ret _ => swap.config
  | _, _, .sample _ _ _ next => Sum.map swap.config (protocolState next)
  | _, _, .commit _ _ _ _ next => Sum.map swap.config (protocolState next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.map swap.config (protocolState next)

end CellSwap

open Classical in
/-- The transposition of two found values; the identity unless both are found. -/
noncomputable def swapFound {α : Type*} : Option α → Option α → α → α
  | some left, some right => Equiv.swap left right
  | _, _ => id

theorem swapFound_involutive {α : Type*} (left right : Option α) :
    Function.Involutive (swapFound left right) := by
  classical
  cases left <;> cases right <;> first
    | exact fun _ => rfl
    | exact fun value => Equiv.swap_apply_self _ _ value

end Swap

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable [DecidableEq (CellTy Player L)]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A swapped state finds the swap of the value found before. -/
theorem State.cell?_swap (swap : CellSwap Player L) (name : VarId) (kind : CellTy Player L) :
    ∀ {Γ : SourceCtx Player L} (cells : State L Γ),
      State.cell? (swap.state cells) name kind =
        (State.cell? cells name kind).map (swap.cell name kind)
  | [], _ => rfl
  | (current, currentKind) :: _, cells => by
      rw [State.cell?.eq_2, State.cell?.eq_2]
      split_ifs with same
      · obtain ⟨rfl, rfl⟩ := same
        rfl
      · exact State.cell?_swap swap name kind
          (fun other otherKind source => cells other otherKind (.there source))

/-- **Swapping commutes with lookup.** A swapped program point finds the swap of
the value found before. -/
theorem ProtocolState.cell?_swap (swap : CellSwap Player L) (name : VarId)
    (kind : CellTy Player L) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
      ProtocolState.cell? program (swap.protocolState program state) name kind =
        (ProtocolState.cell? program state name kind).map (swap.cell name kind)
  | _, _, .ret _, config => State.cell?_swap swap name kind config.state
  | _, _, .sample _ _ _ next, state => by
      cases state with
      | inl config => exact State.cell?_swap swap name kind config.state
      | inr rest => exact ProtocolState.cell?_swap swap name kind next rest
  | _, _, .commit _ _ _ _ next, state => by
      cases state with
      | inl config => exact State.cell?_swap swap name kind config.state
      | inr rest => exact ProtocolState.cell?_swap swap name kind next rest
  | _, _, .reveal _ _ _ _ _ _ next, state => by
      cases state with
      | inl config => exact State.cell?_swap swap name kind config.state
      | inr rest => exact ProtocolState.cell?_swap swap name kind next rest

/-- **The swap between two points outside a player's hidden cells**: the swap
between the two points, except on the cells hidden for `who`. -/
noncomputable def CellSwap.betweenOthers {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (who : Player)
    (first second : ProtocolState program) : CellSwap Player L where
  cell name kind := if kind.hiddenOwner? = some who then id
    else swapFound (ProtocolState.cell? program first name kind)
      (ProtocolState.cell? program second name kind)
  cell_involutive name kind := by
    by_cases hidden : kind.hiddenOwner? = some who
    · simp only [hidden, ↓reduceIte]
      exact fun _ => rfl
    · simp only [hidden, ↓reduceIte]
      exact swapFound_involutive _ _

namespace ProtocolState

/-- **The splice of two points for a player**: `mine`, with every cell not hidden
for `who` swapped to the value `others` holds there. -/
noncomputable def splicePoint {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (who : Player) (mine others : ProtocolState program) :
    ProtocolState program :=
  (CellSwap.betweenOthers program who mine others).protocolState program mine

variable {Γ : SourceCtx Player L} {O : Finset VarId} {program : SourceProgram Player L Γ O}
  {who : Player} {mine others : ProtocolState program} {name : VarId} {kind : CellTy Player L}

/-- The splice keeps a cell hidden for the player. -/
theorem cell?_splicePoint_of_hidden (hidden : kind.hiddenOwner? = some who) :
    cell? program (splicePoint program who mine others) name kind =
      cell? program mine name kind := by
  rw [splicePoint, cell?_swap]
  simp only [CellSwap.betweenOthers, hidden, ↓reduceIte]
  cases cell? program mine name kind <;> rfl

/-- The splice keeps every cell holding the same lookup at both points. -/
theorem cell?_splicePoint_of_eq
    (same : cell? program mine name kind = cell? program others name kind) :
    cell? program (splicePoint program who mine others) name kind =
      cell? program mine name kind := by
  rw [splicePoint, cell?_swap]
  cases mineFound : cell? program mine name kind with
  | none => rfl
  | some left =>
      simp only [CellSwap.betweenOthers, Option.map_some, ← same, mineFound]
      split_ifs
      · rfl
      · simp [swapFound]

end ProtocolState

end Vegas.SourceProgram

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [DecidableEq (CellTy Player L)]

/-- A program point finds every cell of a setup draw with its value. -/
def InitialCellsAt (initial : State L setup.context) (point : ProtocolState setup.program) :
    Prop :=
  ∀ {name : VarId} {kind : CellTy Player L} (source : HasVar setup.context name kind),
    ProtocolState.cell? setup.program point name kind = some (initial.get source)

/-- With at most two players, a responder repair keeps the first point's
initial draw whenever the other player's observations agree. -/
theorem initialCellsAt_splicePoint_of_two_players [Fintype Player]
    (players : Fintype.card Player ≤ 2) {p w : ProtocolState setup.program}
    {r who : Player} (different : r ≠ who)
    (sameView : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program w)
    {initial : State L setup.context} (cells : InitialCellsAt initial p) :
    InitialCellsAt initial (ProtocolState.splicePoint setup.program r p w) := by
  have pair : ({r, who} : Finset Player) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa [different] using players)
  have otherOwner (owner : Player) (foreign : owner ≠ r) : owner = who := by
    have member : owner ∈ ({r, who} : Finset Player) := pair ▸ Finset.mem_univ _
    simpa [foreign] using member
  intro name kind source
  apply Eq.trans _ (cells source)
  by_cases hidden : kind.hiddenOwner? = some r
  · exact ProtocolState.cell?_splicePoint_of_hidden hidden
  · have visible : (cellField kind).VisibleTo who := by
      cases kind with
      | publicData | publication => trivial
      | privateInput owner _ | commitment owner _ =>
        exact otherOwner owner (fun eq => hidden (congrArg some eq))
    exact ProtocolState.cell?_splicePoint_of_eq
      (ProtocolState.cell?_eq_of_observe visible setup.program sameView)

end Vegas
