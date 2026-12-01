module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.EventSuccess
public import Vegas.Pending.RecordedCall
public import GameTheoryExtensions.Protocol.TracePrefix

@[expose] public section

/-! # Exact canonical response results under native settlement

A settled canonical response retains the action and typed result certified at submission.
The result may be failure; guards are evaluated by the native handler.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- A settled canonical response writes exactly its certified action and typed result. -/
theorem canonical_firstResponse_result_of_settles
    (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler)
    (bound : setup.informationGraph.EventId → Nat)
    {remaining : Nat} {who : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, some who, execution⟩))
    (event : setup.informationGraph.EventId)
    (turn : execution.application.publicView.ownTurn? who = some event)
    (fits : execution.application.publicView.InclusionFitsDeadline timeouts bound event)
    (action : setup.informationGraph.Action event) (material : (application setup timeouts
      leaks).Submission)
    (submits : ((canonicalServiceDecision timeouts) leaks who (execution.logs who)
      (execution.observe (application setup timeouts leaks) who) event action).transmission = some
        material)
    (after : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some ⟨remaining, none,
        execution.respond (application setup timeouts leaks) who
          ((canonicalServiceDecision timeouts) leaks who (execution.logs who)
            (execution.observe (application setup timeouts leaks) who) event action)⟩))
    (control : (application setup timeouts leaks).Control)
    (target : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control)) (isPrefix : TracePrefix after target)
    (next : (application setup timeouts leaks).Execution) (nextExecution : control.execution = next)
    (settles : SettlesFreshCalls timeouts leaks who event bound next) :
    ∃ output, AcceptanceWitness event (sentEnvelope timeouts leaks execution who material)
      execution.application.config action output next.application ∧
      (event ∈ next.application.config.cut.completed →
        next.application.config.outputs event = some output ∧
          ∃ defaultEvent, (⟨event, some action, defaultEvent⟩ : setup.informationGraph.Completion) ∈
            next.application.config.history) := by
  obtain ⟨output, invariant⟩ := acceptanceInvariant_respond (timeouts := timeouts) bounds horizon
    scheduler trace event turn action material submits after
  have transports : ∀ {state}
      {later : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace state}, TracePrefix after later →
      AcceptanceInvariant setup timeouts leaks bounds horizon scheduler who
        (respondEntry timeouts leaks execution who ((canonicalServiceDecision timeouts)
          leaks who
          (execution.logs who) (execution.observe (application setup timeouts leaks) who) event
            action))
        (sentEnvelope timeouts leaks execution who material) event
          execution.application.config
        action output state := by
    intro state later earlier
    induction earlier with
    | refl => exact invariant
    | extend previous joint legal realized ih =>
        exact acceptanceInvariant_transition (timeouts := timeouts) bounds horizon scheduler who _ _
          event _ action output _ _ joint legal ih realized
  have finalInvariant := transports isPrefix
  obtain ⟨_, records, _emitted, _, finalWitness, _, accepted⟩ := finalInvariant
  have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
    horizon scheduler trace
  have call := canonical_freshCall rawTrace bound who event turn fits action material submits
  obtain ⟨earlier, later, split⟩ := records
  have member : (sentEnvelope timeouts leaks execution who material) ∈
      (application setup timeouts leaks).outputs (control.execution.logs who) :=
    List.mem_filterMap.mpr ⟨respondEntry timeouts leaks execution who
      ((canonicalServiceDecision timeouts) leaks who (execution.logs who)
        (execution.observe (application setup timeouts leaks) who) event action),
      by rw [split]; simp, _emitted⟩
  rw [respondEntry_of_transmission (timeouts := timeouts) execution who _ material submits] at split
  have sole : ∀ other ∈ earlier ++ later,
      ¬ EmitsOtherFor timeouts leaks other event
        (sentEnvelope timeouts leaks execution who material).id := by
    intro other present
    exact onePacket_not_emitsOtherFor (timeouts := timeouts) bounds target who event _ member
      call.addressed other
      (by
        rw [split]
        rcases List.mem_append.mp present with first | last
        · exact List.mem_append_left _ first
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ last))
  rw [nextExecution] at split finalWitness
  refine ⟨output, finalWitness, ?_⟩
  intro completed
  have receipt := (settles earlier _ later _ split call sole).1 completed
  rw [← nextExecution] at receipt ⊢
  exact accepted receipt


end Vegas
