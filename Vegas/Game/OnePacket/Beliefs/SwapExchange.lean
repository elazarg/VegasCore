module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapGuardSite
public import Vegas.Game.OnePacket.Beliefs.SwapFibers

@[expose] public section

/-! # The swap between two points of an information site

Fix two intended points `p` and `q` one player `who` observes alike and a table
of accepted handles. The swap between `p` and `q` at the table does not depend on
the order of the points (`Vegas.hiddenSwap_between_comm`). When every accepted
handle belongs to the owner of its field, the swap fixes `who`
(`Vegas.fixes_between_of_visible`): `who` sees every field and every commitment of its own,
and these agree at the two points. At a state where `who` has a turn, every ready
reveal belongs to `who` (`Vegas.readyOwn_of_ownTurn`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- **At an own turn every ready reveal is own.** -/
theorem readyOwn_of_ownTurn (state : EventGraphRuntime.State setup.informationGraph) {who : Player}
    {turnEvent : setup.informationGraph.EventId} (turn : state.publicView.ownTurn? who = some
      turnEvent) :
    ∀ event, state.config.cut.Ready event →
      ∀ owner payload binding checks outputEq codeEq,
        nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq
          codeEq →
          owner = who := by
  intro event ready owner payload binding checks outputEq codeEq _
  obtain ⟨turnReady, turnActor⟩ := PublicView.ownTurn?_spec _ who turnEvent turn
  have same := (soleReady_of_ready setup state ready).2 turnEvent turnReady
  rw [same, nodeView_resolve_actor outputEq codeEq] at turnActor
  exact Option.some.inj turnActor

variable [DecidableEq (CellTy Player L)] {p q : ProtocolState setup.program}

theorem pairSwap_commitmentRawPair_comm (cell : VarId × CellTy Player L) :
    EventGraph.pairSwap (commitmentRawPair setup p q cell) =
      EventGraph.pairSwap (commitmentRawPair setup q p cell) := by
  rcases cell with ⟨name, kind⟩
  cases kind with
  | publicData | privateInput | publication => rfl
  | commitment owner payload =>
      simp only [commitmentRawPair]
      rcases ProtocolState.cell? setup.program p name (.commitment owner payload) with
        _ | _ | left <;>
      rcases ProtocolState.cell? setup.program q name (.commitment owner payload) with
        _ | _ | right
      all_goals try rfl
      by_cases same : left = right
      · subst same
        simp
      · have other : right ≠ left := fun equal => same equal.symm
        simp only [same, other, ↓reduceIte]
        exact EventGraph.pairSwap_comm _ _

/-- **The swap between two points does not depend on their order.** -/
theorem hiddenSwap_between_comm {publicAgree : PublicCellsAgree setup p q}
    {succeed : CommitmentCellsSucceed setup p q} {publicAgree' : PublicCellsAgree setup q p}
    {succeed' : CommitmentCellsSucceed setup q p} (table : AcceptedHandles setup.informationGraph) :
    HiddenSwap.ofPairs (betweenPairs publicAgree' succeed') (betweenHandlePairs setup q p table) =
      HiddenSwap.ofPairs (betweenPairs publicAgree succeed)
        (betweenHandlePairs setup p q table) := by
  have values := valueSwap_betweenPairs_comm (publicAgree := publicAgree') (succeed := succeed')
    (publicAgree' := publicAgree) (succeed' := succeed)
  have raws : (fun handle => EventGraph.pairSwap (betweenHandlePairs setup q p table handle)) =
      (fun handle => EventGraph.pairSwap (betweenHandlePairs setup p q table handle)) := by
    funext handle
    unfold betweenHandlePairs
    split_ifs
    · exact pairSwap_commitmentRawPair_comm _
    · rfl
  unfold HiddenSwap.ofPairs
  congr 1

end Vegas
