module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Invariant

@[expose] public section

/-! # Observations across private preparation and submission

Private preparation by another player preserves the viewer's contract
view, and equal views stay equal under the same private or submission
step. These are equalities of the actual contract projections, not
restrictions on what a deviator may inspect.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- The same outgoing commitment seals equal owner catalogues in the same way. -/
theorem submitStep_candidates_congr (left right : State graph) (who : Player)
    (packet : Payload graph)
    (same : (fun slot => left.candidates.lookup (who, slot)) =
      fun slot => right.candidates.lookup (who, slot)) :
    (fun slot => (submitStep left who packet).candidates.lookup (who, slot)) =
      fun slot => (submitStep right who packet).candidates.lookup (who, slot) := by
  funext slot
  cases packet with
  | commitment event candidate =>
      by_cases owned : candidate.1 = who
      · by_cases selected : (who, slot) = candidate
        · rw [show candidate = (who, slot) from selected.symm]
          simp only [submitStep, ↓reduceIte, CommitmentCandidates.lookup_freeze_self,
            congrFun same slot]
        · simp only [submitStep, owned, ↓reduceIte,
            CommitmentCandidates.lookup_freeze_other _ _ _ selected, congrFun same slot]
      · simpa only [submitStep, owned, ↓reduceIte] using congrFun same slot
  | opening event candidate raw | malformed raw => exact congrFun same slot

/-- Equal authenticated views remain equal after applying the same
private command of the viewer. Foreign candidate meanings are not compared. -/
theorem privateStep_viewer_playerView_congr
    (left right : State graph) (viewer : Player) (command : PrivateCommand graph)
    (publicEq : left.publicView = right.publicView)
    (observationEq : graph.playerObserve viewer left.config =
      graph.playerObserve viewer right.config)
    (candidatesEq : (fun slot => left.candidates.lookup (viewer, slot)) =
      fun slot => right.candidates.lookup (viewer, slot)) :
    (privateStep left viewer command).playerView viewer =
      (privateStep right viewer command).playerView viewer := by
  cases command with
  | prepare serial raw =>
      unfold State.playerView
      congr 1
      funext slot
      by_cases same : (viewer, slot) = (viewer, Slot.prepared serial)
      · have slotEq : slot = Slot.prepared serial := congrArg Prod.snd same
        subst slot
        simp only [privateStep, CommitmentCandidates.lookup_prepare_self]
        rw [congrFun candidatesEq (Slot.prepared serial)]
      · simp only [privateStep]
        rw [left.candidates.lookup_prepare_other viewer (.prepared serial) raw
            (viewer, slot) same,
          right.candidates.lookup_prepare_other viewer (.prepared serial) raw
            (viewer, slot) same,
          congrFun candidatesEq slot]

end Vegas.Ledger
