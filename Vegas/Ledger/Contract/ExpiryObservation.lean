module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.HandleObservation

@[expose] public section

/-! # Deadline expiry introduces no private-data-dependent observation -/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- Expiry is determined by public readiness and clock metadata. Its failure
completion is independent of hidden candidates. -/
theorem environmentStep_expire_playerView_congr
    (deadlines : EventDeadlines graph) (viewer : Player) (event : graph.EventId)
    (left right leftNext rightNext : State graph)
    (publicEq : left.publicView = right.publicView)
    (observationEq : graph.playerObserve viewer left.config =
      graph.playerObserve viewer right.config)
    (candidatesEq : (fun slot => left.candidates.lookup (viewer, slot)) =
      fun slot => right.candidates.lookup (viewer, slot))
    (leftSupported : leftNext ∈ (environmentStep deadlines left (.expire event)).support)
    (rightSupported : rightNext ∈ (environmentStep deadlines right (.expire event)).support) :
    leftNext.playerView viewer = rightNext.playerView viewer := by
  have views : left.playerView viewer = right.playerView viewer := by
    unfold State.playerView
    congr 1
  have statusEq : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observationEq
  have cuts := cut_eq_of_completionOrder_eq left.config right.config
    (congrArg EventPlayerObservation.completionOrder observationEq)
  have clockEq : left.clock = right.clock := congrArg PublicView.clock publicEq
  have readySinceEq : left.readySince = right.readySince :=
    congrArg PublicView.readySince publicEq
  by_cases leftReady : left.config.cut.Ready event
  · have rightReady : right.config.cut.Ready event := by rw [← cuts]; exact leftReady
    cases leftSince : left.readySince event with
    | none =>
        have rightSince : right.readySince event = none := by
          rw [← readySinceEq]; exact leftSince
        rw [environmentStep_expire_of_readySince_none deadlines left event leftReady leftSince,
          PMF.mem_support_pure_iff _ _] at leftSupported
        rw [environmentStep_expire_of_readySince_none deadlines right event rightReady rightSince,
          PMF.mem_support_pure_iff _ _] at rightSupported
        subst leftNext
        subst rightNext
        exact views
    | some entered =>
        have rightSince : right.readySince event = some entered := by
          rw [← readySinceEq]; exact leftSince
        by_cases due : deadlines.duration event ≤ left.clock - entered
        · have rightDue : deadlines.duration event ≤ right.clock - entered := by
            rw [← clockEq]; exact due
          cases view : nodeView graph event with
          | sample payload law outputEq codeEq =>
              rw [environmentStep_expire_sample_eq deadlines left event leftReady entered
                leftSince due payload law outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at leftSupported
              rw [environmentStep_expire_sample_eq deadlines right event rightReady entered
                rightSince rightDue payload law outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at rightSupported
              subst leftNext
              subst rightNext
              exact views
          | bind owner payload outputEq codeEq =>
              rw [environmentStep_expire_bind_eq deadlines left event leftReady entered
                leftSince due owner payload outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at leftSupported
              rw [environmentStep_expire_bind_eq deadlines right event rightReady entered
                rightSince rightDue owner payload outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at rightSupported
              subst leftNext
              subst rightNext
              exact State.complete_playerView_congr left right viewer publicEq observationEq
                candidatesEq event leftReady rightReady _ _ _ _
                (fun _ => rfl) (fun _ => rfl) (by
                  rw [left.config.completion_bind_none_newlyDisqualified event owner payload
                    outputEq codeEq, right.config.completion_bind_none_newlyDisqualified event
                    owner payload outputEq codeEq, statusEq])
          | resolve owner payload binding checks outputEq codeEq =>
              rw [environmentStep_expire_resolve_eq deadlines left event leftReady entered
                leftSince due owner payload binding checks outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at leftSupported
              rw [environmentStep_expire_resolve_eq deadlines right event rightReady entered
                rightSince rightDue owner payload binding checks outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at rightSupported
              subst leftNext
              subst rightNext
              exact State.complete_playerView_congr left right viewer publicEq observationEq
                candidatesEq event leftReady rightReady _ _ _ _
                (fun _ => rfl) (fun _ => rfl) (by
                  rw [left.config.completion_resolve_newlyDisqualified event owner payload binding
                    checks outputEq codeEq, right.config.completion_resolve_newlyDisqualified event
                    owner payload binding checks outputEq codeEq, statusEq])
        · have rightNotDue : ¬deadlines.duration event ≤ right.clock - entered := by
            rw [← clockEq]; exact due
          rw [environmentStep_expire_of_not_due deadlines left event leftReady entered leftSince
            due, PMF.mem_support_pure_iff _ _] at leftSupported
          rw [environmentStep_expire_of_not_due deadlines right event rightReady entered
            rightSince rightNotDue, PMF.mem_support_pure_iff _ _] at rightSupported
          subst leftNext
          subst rightNext
          exact views
  · have rightNotReady : ¬right.config.cut.Ready event := by rw [← cuts]; exact leftReady
    rw [environmentStep_expire_of_not_ready deadlines left event leftReady,
      PMF.mem_support_pure_iff _ _] at leftSupported
    rw [environmentStep_expire_of_not_ready deadlines right event rightNotReady,
      PMF.mem_support_pure_iff _ _] at rightSupported
    subst leftNext
    subst rightNext
    exact views

end Vegas.Ledger
