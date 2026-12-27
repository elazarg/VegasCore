module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphPrefixReadout
public import Vegas.Game.SourceServiceTurnPolicy
public import Vegas.EventGraph.PrefixPolicy
public import Vegas.Compile.EventGraphSourceResidual
public import Vegas.Pending.ExclusionCompletion
public import Vegas.Pending.ExecutionFacts
public import Vegas.Game.RevealService
public import Vegas.Source.SetupProtocolEvaluation
public import Vegas.Game.RevealServicePayoffs
public import Vegas.Pending.ActivationRecall
public import Vegas.Pending.PrefixBoundary
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.Pending.ReactiveAsyncContract
public import Vegas.Pending.CanonicalOutcomePublication
public import Vegas.Pending.ReactiveStateInvariant
public import Vegas.EventGraph.CanonicalStep
public import Vegas.EventGraph.BarrierBlocks
public import Interaction.ReactiveRoundReachability
public import Interaction.ReactiveRawRoundTrace
public import Interaction.ReactiveStopping
public import Interaction.ReactiveRecallInvariant
public import Vegas.Pending.UntouchedEvents
public import Vegas.Pending.TerminalRuns

@[expose] public section

/-! # Completed prefixes and completion boundaries

On the sequentialized graph one event is ready at a time. A native command
can complete several events through automatic completion. Every complete
round extends the completed prefix while preserving its starting bound on
recorded ready-event views. Stopping at an event's completion retains the
actual later prefix rank.

A completion boundary combines a completed prefix, untouched later events
and actual complete-round reachability. Its continuation law uses the sole
source decoder and evaluator from that current endpoint.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Ranked

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

section

variable {setup leaks}

end

end Ranked

section Sequential

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

/-- **A reached boundary.** The execution of a legal history at a scheduler
boundary, whose configuration is a prefix at `rank`, with every event from
`rank` on untouched and every own submission made at its author's turn. -/
structure ReachedBoundary (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (rank : Nat) (execution : (application setup timeouts leaks).Execution) : Prop where
  trace : Nonempty (((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace (some ⟨horizon - execution.environmentRecall.length, none, execution⟩))
  bounded : execution.environmentRecall.length ≤ horizon
  ordered : execution.application.config.cut.IsPrefix rank
  untouched : ∀ event : setup.informationGraph.EventId, rank ≤ event.val →
    Untouched event execution
  turns : ∀ who, OwnSubmissionsAtTurn timeouts leaks execution who

end Sequential

section

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- Every initialized raw native history has a residual of the same source evaluator. -/
theorem SourceResidual.of_rawTrace (profile : BehavioralProfile setup.program)
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler) :
    ∀ {state} (_trace : ((application setup timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).Trace state) (control : (application setup timeouts leaks).Control),
      state = some control →
      ∃ rank,
        Nonempty (SourceResidual setup profile rank control.execution.application.config) := by
  intro state trace
  induction trace with
  | start => intro _ initialized; cases initialized
  | @extend before after prior joint _ realized ih =>
      intro control current
      subst current
      cases before with
      | none =>
          change some control ∈ ((initialDistribution setup).map fun state =>
            some ⟨horizon, none, ReactiveApplication.Execution.initial
              (application setup timeouts leaks) state⟩).support at realized
          obtain ⟨state, supported, same⟩ := PMF.support_map .. ▸ realized
          cases Option.some.inj same
          obtain ⟨initial, _, rfl⟩ := mem_serviceInitialDistribution.mp supported
          exact ⟨0, ⟨SourceResidual.initial setup profile initial⟩⟩
      | some previous =>
          obtain ⟨rank, ⟨residual⟩⟩ := ih previous rfl
          exact residual.path (reactive_protocol_graph_steps timeouts leaks
            (initialDistribution setup) horizon scheduler previous control joint realized)

end

section

open EventGraph

/-- Canonical graph play and the initialized service continuation use the same input law. -/
theorem service_play_outcomeDistribution (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (profile : (serviceGraph setup deps).BehavioralProfile) {Outcome : Type*}
    (read : (serviceGraph setup deps).Config → Outcome) :
    (((serviceGraph setup deps).gameForm (setup.initialDistribution.map setup.eventInputs)
        (serviceGraph setup deps).canonicalScheduler).play profile).map
        (fun outcome => read outcome.1) =
      (serviceInitialDistribution setup deps).bind fun state =>
        outcomeDistribution profile read state.config := by
  change ((setup.initialDistribution.map (fun initial => setup.eventInputs initial)).bind
      (fun inputs => (serviceGraph setup deps).terminalOutcomes
        (serviceGraph setup deps).canonicalScheduler profile inputs)).map _ = _
  rw [PMF.map_bind, PMF.bind_map, serviceInitialDistribution, PMF.bind_map, PMF.bind_map]
  apply bind_congr_on_support _
  intro initial _
  simp only [Function.comp_apply]
  change ((serviceGraph setup deps).terminalOutcomes _ profile
    (setup.eventInputs initial)).map (read ∘ Subtype.val) = _
  rw [← PMF.map_comp, terminalOutcomes_map_val]
  have initialRemaining : (EventGraph.Config.initial (setup.eventInputs initial) :
      (serviceGraph setup deps).Config).remaining =
        (serviceGraph setup deps).order.eventCount := by
    simp [EventGraph.Config.remaining, EventGraph.Config.initial, EventOrder.Cut.empty]
  unfold outcomeDistribution EventGraph.runPolicies EventGraph.run
  change _ = ((serviceGraph setup deps).runPlan _
    (EventGraph.Config.initial (setup.eventInputs initial) :
      (serviceGraph setup deps).Config).remaining _).map read
  rw [initialRemaining]
  rfl

end

end Vegas
