module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapInputs
public import Vegas.Game.SourceSwapAgreement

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

/-- The player whose hidden initial cell a cell of this type is: the owner of a
private input or of a commitment, and nobody for public cells. -/
def Vegas.CellTy.hiddenOwner? {Player : Type} {L : IExpr} : CellTy Player L → Option Player
  | .privateInput owner _ => some owner
  | .commitment owner _ => some owner
  | .publicData _ | .publication _ => none

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  [DecidableEq (CellTy Player L)]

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

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [DecidableEq (CellTy Player L)]
  {p w : ProtocolState setup.program} {r : Player}

/-- With at most two players, a responder repair keeps the first point's
initial draw whenever the other player's observations agree. -/
theorem initialCellsAt_splicePoint_of_two_players [Fintype Player]
    (players : Fintype.card Player ≤ 2)
    {who : Player} (different : r ≠ who)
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
