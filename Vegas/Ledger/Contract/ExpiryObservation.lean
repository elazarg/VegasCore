module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.HandleObservation

@[expose] public section

/-! # Deadline expiry introduces no private-data-dependent observation -/

noncomputable section

namespace Vegas.EventGraphRuntime

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- Expiry is determined by public readiness and clock metadata. Its failure
completion is independent of hidden candidates. -/
theorem environmentStep_expire_playerView_congr
    (timeouts : EventTimeouts graph) (focal : Player) (event : graph.EventId)
    (left right leftNext rightNext : State graph)
    (publicEq : left.publicView = right.publicView)
    (observationEq : graph.playerObserve focal left.config =
      graph.playerObserve focal right.config)
    (candidatesEq : (fun slot => left.candidates.lookup (focal, slot)) =
      fun slot => right.candidates.lookup (focal, slot))
    (leftSupported : leftNext ∈ (environmentStep timeouts left (.expire event)).support)
    (rightSupported : rightNext ∈ (environmentStep timeouts right (.expire event)).support) :
    leftNext.playerView focal = rightNext.playerView focal := by
  have views : left.playerView focal = right.playerView focal := by
    unfold State.playerView
    congr 1
  have statusEq : left.config.disqualified = right.config.disqualified :=
    congrArg EventPlayerObservation.disqualified observationEq
  have cuts := cut_eq_of_completionOrder_eq left.config right.config
    (congrArg EventPlayerObservation.completionOrder observationEq)
  have clockEq : left.clock = right.clock := congrArg PublicView.clock publicEq
  have activatedEq : left.activatedAt = right.activatedAt :=
    congrArg PublicView.activatedAt publicEq
  by_cases leftReady : left.config.cut.Ready event
  · have rightReady : right.config.cut.Ready event := by rw [← cuts]; exact leftReady
    cases leftActivated : left.activatedAt event with
    | none =>
        have rightActivated : right.activatedAt event = none := by
          rw [← activatedEq]; exact leftActivated
        rw [environmentStep_expire_of_not_activated timeouts left event leftReady leftActivated,
          PMF.mem_support_pure_iff _ _] at leftSupported
        rw [environmentStep_expire_of_not_activated timeouts right event rightReady rightActivated,
          PMF.mem_support_pure_iff _ _] at rightSupported
        subst leftNext
        subst rightNext
        exact views
    | some entered =>
        have rightActivated : right.activatedAt event = some entered := by
          rw [← activatedEq]; exact leftActivated
        by_cases due : timeouts.duration event ≤ left.clock - entered
        · have rightDue : timeouts.duration event ≤ right.clock - entered := by
            rw [← clockEq]; exact due
          cases view : nodeView graph event with
          | sample payload law outputEq codeEq =>
              rw [environmentStep_expire_sample_eq timeouts left event leftReady entered
                leftActivated due payload law outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at leftSupported
              rw [environmentStep_expire_sample_eq timeouts right event rightReady entered
                rightActivated rightDue payload law outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at rightSupported
              subst leftNext
              subst rightNext
              exact views
          | bind owner payload outputEq codeEq =>
              rw [environmentStep_expire_bind_eq timeouts left event leftReady entered
                leftActivated due owner payload outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at leftSupported
              rw [environmentStep_expire_bind_eq timeouts right event rightReady entered
                rightActivated rightDue owner payload outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at rightSupported
              subst leftNext
              subst rightNext
              exact State.complete_playerView_congr left right focal publicEq observationEq
                candidatesEq event leftReady rightReady _ _ _ _
                (fun _ => rfl) (fun _ => rfl) (by
                  rw [left.config.completion_bind_none_newlyDisqualified event owner payload
                    outputEq codeEq, right.config.completion_bind_none_newlyDisqualified event
                    owner payload outputEq codeEq, statusEq])
          | resolve owner payload binding checks outputEq codeEq =>
              rw [environmentStep_expire_resolve_eq timeouts left event leftReady entered
                leftActivated due owner payload binding checks outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at leftSupported
              rw [environmentStep_expire_resolve_eq timeouts right event rightReady entered
                rightActivated rightDue owner payload binding checks outputEq codeEq view,
                PMF.mem_support_pure_iff _ _] at rightSupported
              subst leftNext
              subst rightNext
              exact State.complete_playerView_congr left right focal publicEq observationEq
                candidatesEq event leftReady rightReady _ _ _ _
                (fun _ => rfl) (fun _ => rfl) (by
                  rw [left.config.completion_resolve_newlyDisqualified event owner payload binding
                    checks outputEq codeEq, right.config.completion_resolve_newlyDisqualified event
                    owner payload binding checks outputEq codeEq, statusEq])
        · have rightNotDue : ¬timeouts.duration event ≤ right.clock - entered := by
            rw [← clockEq]; exact due
          rw [environmentStep_expire_of_not_due timeouts left event leftReady entered leftActivated
            due, PMF.mem_support_pure_iff _ _] at leftSupported
          rw [environmentStep_expire_of_not_due timeouts right event rightReady entered
            rightActivated rightNotDue, PMF.mem_support_pure_iff _ _] at rightSupported
          subst leftNext
          subst rightNext
          exact views
  · have rightNotReady : ¬right.config.cut.Ready event := by rw [← cuts]; exact leftReady
    rw [environmentStep_expire_of_not_ready timeouts left event leftReady,
      PMF.mem_support_pure_iff _ _] at leftSupported
    rw [environmentStep_expire_of_not_ready timeouts right event rightNotReady,
      PMF.mem_support_pure_iff _ _] at rightSupported
    subst leftNext
    subst rightNext
    exact views

end Vegas.EventGraphRuntime
