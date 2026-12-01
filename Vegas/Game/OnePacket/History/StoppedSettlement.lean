module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.CountedService
public import Vegas.Game.OnePacket.Choice.FirstActivation
public import Vegas.Pending.ExclusionStoppedBoundary

@[expose] public section

/-! # Fresh-call settlement on actual stopped native continuations -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  (bounds : MessageBounds setup.informationGraph)
  {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
  {bound : setup.informationGraph.EventId → Nat}
  (inclusion : ∀ control : (application setup timeouts leaks).Control,
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control) →
    control.execution.application.config.defaulted = ∅ →
    ProtectedInclusionAt timeouts leaks control.execution bound)

local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "protocol" =>
  ReactiveApplication.ResponseMenu.protocol menu (initialDistribution setup)
  horizon scheduler
local notation "model" =>
  ReactiveApplication.ResponseMenu.information menu (initialDistribution setup)
  horizon scheduler
local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup timeouts leaks)
    (fun state : EventGraphRuntime.State setup.informationGraph =>
      EventGraph.Config.defaulted (EventGraphRuntime.State.config state) = ∅)

include inclusion in
/-- Counted native inclusion settles recorded fresh one-packet calls at every
native continuation endpoint stopped at public exclusion or an earlier condition.
Settlement is asserted only on these supported stops, including the first exit. -/
theorem counted_stopped_freshCall_receipt
    (certificate : (protocol).WellFoundedHistories)
    (profile : ∀ who, (model).BehavioralPolicy who)
    (extraStop : (protocol).History → Prop)
    (start : (protocol).History) (current : (application setup timeouts leaks).Control)
    (state : start.state = some current)
    (clear : current.execution.application.config.defaulted = ∅)
    (who : Player) (event : setup.informationGraph.EventId)
    (owned : setup.informationGraph.actor? event = some who)
    (entry : (application setup timeouts leaks).PlayerEntry)
    (message : Message Player (WitnessedPacket setup.informationGraph))
    (call : FreshCall timeouts leaks who event bound entry message) :
    ∀ stopped ∈ ((model).runBehavioralUntil certificate profile
        (fun history => ¬ Clear history.state ∨ extraStop history) start).support,
      ∀ final, stopped.state = some final → RecordsEntry setup timeouts leaks who entry (some
        final) →
        event ∈ final.execution.application.config.cut.completed →
          (message.id, true) ∈ final.execution.receipts := by
  intro stopped supported final finalState records done
  have endpoint := responseMenu_stopped_exclusion_boundary timeouts leaks
    (initialDistribution setup) horizon scheduler menu certificate profile extraStop start current
    state clear stopped supported
  have trace := finalState ▸ stopped.trace
  obtain ⟨earlier, later, split⟩ := records
  have member : message ∈ (application setup timeouts leaks).outputs (final.execution.logs who)
    := by
    rw [split]
    exact List.mem_filterMap.mpr ⟨entry, by simp, call.emitted⟩
  have sole : ∀ other ∈ earlier ++ later,
      ¬ EmitsOtherFor timeouts leaks other event message.id := by
    intro other present
    apply onePacket_not_emitsOtherFor (timeouts := timeouts) bounds trace who event message member
      call.addressed other
    rw [split]
    rcases List.mem_append.mp present with first | last
    · exact List.mem_append_left _ first
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ last)
  rcases endpoint with clearStop | boundary
  · have finalClear : final.execution.application.config.defaulted = ∅ := by
      simpa only [finalState, ReactiveApplication.stateInvariant] using clearStop
    exact (prescribed_packet_counted_clear_settles setup timeouts leaks bounds horizon scheduler
      bound
      inclusion final
      trace finalClear event who owned earlier later entry message split call sole).2 done
  · obtain ⟨remaining, execution, prior, command, next, priorClear, _continuing, _chosen,
        moved, target,
        _fromStart, _prefix⟩ := boundary
    have same := Option.some.inj (finalState.symm.trans target)
    cases same
    have settled := settlesFreshCalls_counted_clear_environment setup timeouts leaks bounds horizon
      scheduler bound inclusion who event owned remaining execution prior priorClear command
        next moved
    exact (settled earlier entry later message split call sole).1 done

end Vegas
