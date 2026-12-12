module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.BoundaryWaiting
public import Vegas.Game.SourceTerminalReadout
public import Vegas.Game.OnePacket.History.DecodedActor
public import Vegas.Game.OnePacket.Incentives.ChanceStoppedDistribution
public import Vegas.Game.OnePacket.Beliefs.DistributionApproximation
public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound

@[expose] public section

/-! # Honest source continuation under counted native service -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph}
  {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {delay bound : setup.informationGraph.EventId → Nat}
  (opportunity : ∀ control : (application setup timeouts leaks).Control,
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
    control.execution.application.config.defaulted = ∅ →
    OpportunityAt timeouts leaks control.execution delay)
  (inclusion : ∀ control : (application setup timeouts leaks).Control,
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
    control.execution.application.config.defaulted = ∅ →
    ProtectedInclusionAt timeouts leaks control.execution bound)
  (timely : (AsyncTimely timeouts) delay bound)
  (completes : ∀ control : (application setup timeouts leaks).Control,
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
    control.execution.application.config.defaulted = ∅ →
    (application setup timeouts leaks).terminal (some control) →
    control.execution.application.config.cut.Terminal)

local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler
local notation "E" =>
  ReactiveApplication.ResponseMenu.protocol menu (initialDistribution setup) horizon
  scheduler
local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup timeouts leaks)
    (fun native : EventGraphRuntime.State setup.informationGraph =>
      EventGraph.Config.defaulted (EventGraphRuntime.State.config native) = ∅)

include opportunity inclusion timely completes in
/-- Honest finite-menu play from an intended source boundary has the source
continuation law under counted native service and completion. -/
theorem counted_honest_boundary_readout_distribution
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (source : setup.intendedModel.BehavioralAssessment)
    (certificate : (E).WellFoundedHistories) :
    ∀ rank (start : (E).History) (execution : (application setup timeouts leaks).Execution),
      start.state = some ⟨horizon - execution.environmentRecall.length, none, execution⟩ →
      ReachedBoundary setup timeouts leaks horizon scheduler rank execution →
      ∀ point, sourceServicePrefix? setup rank execution.application.config = some point →
        ProtocolState.Intended setup.program point →
      ((N).runBehavioralTerminalFrom certificate
        (honestProfile setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          source)
          start).map
          (fun final => sourceReadout setup timeouts leaks final.state) =
        sourceContinuation setup (setup.intendedOpeningProfile source.strategy) rank
          execution.application.config := by
  classical
  let players := honestProfile setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler
    source
  let profile := setup.intendedOpeningProfile source.strategy
  let continuation := fun state : Option (ProtocolState setup.program) =>
    (setup.continuationDistribution profile state).map some
  suffices remaining : ∀ gap rank (start : (E).History)
      (execution : (application setup timeouts leaks).Execution),
      setup.informationGraph.order.eventCount - rank = gap →
      start.state = some ⟨horizon - execution.environmentRecall.length, none, execution⟩ →
      ReachedBoundary setup timeouts leaks horizon scheduler rank execution →
      ∀ point, sourceServicePrefix? setup rank execution.application.config = some point →
        ProtocolState.Intended setup.program point →
      ((N).runBehavioralTerminalFrom certificate players start).map
          (fun final => sourceReadout setup timeouts leaks final.state) =
        sourceContinuation setup profile rank execution.application.config by
    intro rank start execution state boundary point decoded intended
    exact remaining _ rank start execution rfl state boundary point decoded intended
  intro gap
  induction gap with
  | zero =>
      intro rank start execution gapEq state boundary point decoded intended
      have rankEq : rank = setup.informationGraph.order.eventCount := by
        have within := boundary.ordered.1
        change rank ≤ setup.informationGraph.order.eventCount at within
        omega
      subst rank
      exact terminalPrefix_readout_distribution (timeouts := timeouts) (menu)
        (initialDistribution setup) horizon
        scheduler certificate players start _ state boundary.ordered.terminal profile
  | succ gap ih =>
      intro rank start execution gapEq state boundary point decoded intended
      have inside : rank < setup.informationGraph.order.eventCount := by omega
      let event : setup.informationGraph.EventId := ⟨rank, inside⟩
      have ready := (ready_iff_rank setup _ rank boundary.ordered event).mpr rfl
      have trace : (E).Trace
          (some ⟨horizon - execution.environmentRecall.length, none, execution⟩) :=
        state ▸ start.trace
      have clear := defaulted_eq_empty_of_decodedIntended
        ((decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded) intended
      cases owned : setup.informationGraph.actor? event with
      | none =>
          obtain ⟨found, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts) profile
            (menu) horizon scheduler
            start.trace _ state
          have rankEq := EventOrder.Cut.IsPrefix.unique residual.checkpoint.ordered boundary.ordered
          subst found
          let action := (setup.informationGraph.nodes event).actionOfActorNone owned
          let stopping := fun history : (E).History =>
            LateStopped setup timeouts leaks bounds horizon scheduler rank history ∨
              ¬ Clear history.state
          have configLaw := counted_chance_stopped_configDistribution
            (timeouts := timeouts) completes
            certificate players start state boundary.ordered event ready owned action decoded
            intended
          rw [(N).runBehavioralTerminalFrom_eq_bind_runBehavioralUntil certificate players stopping,
            PMF.map_bind]
          calc
            _ = ((N).runBehavioralUntil certificate players stopping start).bind
                (fun final => continuation (nativeDecodedState setup timeouts leaks final.state))
                  := by
              refine bind_congr_on_support _ fun final supported => ?_
              have mapped : final.state.map (fun next => next.execution.application.config) ∈
                  ((execution.application.config.step event ready action).map some).support := by
                rw [← configLaw, PMF.mem_support_map_iff]
                exact ⟨final, supported, rfl⟩
              obtain ⟨nextConfig, compiled, sameConfig⟩ :=
                (PMF.mem_support_map_iff _ _ _).mp mapped
              cases finalState : final.state with
              | none =>
                  rw [finalState] at sameConfig
                  cases sameConfig
              | some control =>
                  rw [finalState] at sameConfig
                  have configEq : nextConfig = control.execution.application.config :=
                    Option.some.inj sameConfig
                  have compiledAt : control.execution.application.config ∈
                      (execution.application.config.step event ready action).support :=
                    by rw [← configEq]; exact compiled
                  obtain ⟨before, target, beforeDecoded, afterDecoded, stepped⟩ :=
                    decodedPoint_step residual event ready action _ compiledAt
                  have decodedHere : decodedPoint setup execution.application.config = some point :=
                    (decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded
                  rw [decodedHere] at beforeDecoded
                  cases Option.some.inj beforeDecoded
                  have actors : ∀ player, ProtocolView.actor player setup.program
                      (ProtocolState.observe player setup.program point) = none :=
                    fun player => by
                      rw [decodedPoint_actor player ready decodedHere, owned]
                      rfl
                  have targetIntended : ProtocolState.Intended setup.program target := by
                    refine ProtocolState.intended_step_of_actors setup.program point _ target
                      intended (fun player active => ?_) stepped
                    rw [actors player] at active
                    cases active
                  have decodedFinal : nativeDecodedState setup timeouts leaks final.state = some
                    target := by
                    rw [finalState]
                    exact afterDecoded
                  obtain ⟨successor, successorState, _clear, _completed, nextDecoded,
                      nextBoundary⟩ :=
                    counted_stopped_boundary_of_intended (timeouts := timeouts) completes
                      certificate
                      players start state boundary.ordered event ready final supported decodedFinal
                      targetIntended
                  have continued := ih (rank + 1) final successor (by omega) successorState
                    nextBoundary target nextDecoded targetIntended
                  refine continued.trans ?_
                  change continuation (sourceServicePrefix? setup (rank + 1)
                    successor.application.config) = continuation
                      (nativeDecodedState setup timeouts leaks (some control))
                  exact (congrArg continuation nextDecoded).trans
                    (congrArg continuation afterDecoded).symm
            _ = sourceContinuation setup profile rank execution.application.config :=
              counted_chance_stopped_sourceContinuation (timeouts := timeouts) completes certificate
                players start state event owned profile residual rfl decoded intended
      | some owner =>
          let waiting := fun history : (E).History =>
            (application setup timeouts leaks).actor history.state = some owner
          rw [(N).runBehavioralTerminalFrom_eq_bind_runBehavioralUntil certificate players waiting,
            PMF.map_bind]
          calc
            _ = ((N).runBehavioralUntil certificate players waiting start).bind
                (fun _ => sourceContinuation setup profile rank execution.application.config) := by
              refine bind_congr_on_support _ fun callback supported => ?_
              obtain ⟨remaining, anchor, current, same, callbackClear, recalledEq, pending,
                  never⟩ :=
                counted_boundary_firstActivation (timeouts := timeouts) opportunity timely completes
                  certificate players start state boundary clear decoded intended owner event rfl
                  owned callback supported
              let stopping := fun history : (E).History =>
                LateStopped setup timeouts leaks bounds horizon scheduler rank history ∨
                  ¬ Clear history.state
              have installed : Profile.update (sig := (N).behavioralSignature) players owner
                  ((players owner).withLaw ((N).infoOf owner callback.trace)
                    (honestChoice setup timeouts leaks bounds
                      (initialDistribution setup) horizon scheduler
                      source
                      owner ((N).infoOf owner callback.trace))) = players := by
                change Profile.update (sig := (N).behavioralSignature) players owner
                  ((players owner).withLaw ((N).infoOf owner callback.trace)
                    (players owner ((N).infoOf owner callback.trace))) = players
                rw [BehavioralPolicy.withLaw_eq_self, Profile.update_eq_self]
              have sourceDistribution := counted_firstActivation_honest_sourceDistribution
                (timeouts := timeouts)
                opportunity
                inclusion timely completes covers capacity source
                certificate
                players callback current callbackClear event pending never (same ▸ boundary.ordered)
                (same ▸ decoded) intended _ rfl
              rw [installed] at sourceDistribution
              rw [(N).runBehavioralTerminalFrom_eq_bind_runBehavioralUntil certificate players
                stopping, PMF.map_bind]
              calc
                _ = ((N).runBehavioralUntil certificate players stopping callback).bind
                    (fun final => continuation (nativeDecodedState setup timeouts leaks
                      final.state)) := by
                  refine bind_congr_on_support _ fun final reached => ?_
                  have supportedInstalled : final ∈ ((N).runBehavioralUntil certificate
                      (Profile.update (sig := (N).behavioralSignature) players owner
                        ((players owner).withLaw ((N).infoOf owner callback.trace)
                          (honestChoice setup timeouts leaks bounds
                            (initialDistribution setup) horizon
                            scheduler
                            source owner ((N).infoOf owner callback.trace))))
                      stopping callback).support := by
                    rw [installed]
                    exact reached
                  obtain ⟨target, successor, _step, targetIntended, finalState, _clear, _completed,
                      nextDecoded, nextBoundary⟩ :=
                    counted_firstActivation_honest_successorBoundary (timeouts := timeouts)
                      completes
                      opportunity inclusion timely covers capacity source certificate
                      players callback current callbackClear event pending never
                      (same ▸ boundary.ordered) (same ▸ decoded) intended _ rfl final
                      supportedInstalled
                  have continued := ih (rank + 1) final successor (by omega) finalState nextBoundary
                    target nextDecoded targetIntended
                  refine continued.trans ?_
                  have decodedFinal : nativeDecodedState setup timeouts leaks final.state = some
                    target := by
                    rw [finalState]
                    exact (decodedPoint_eq_of_isPrefix nextBoundary.ordered).trans nextDecoded
                  change continuation (sourceServicePrefix? setup (rank + 1)
                    successor.application.config) = continuation
                      (nativeDecodedState setup timeouts leaks final.state)
                  exact (congrArg continuation nextDecoded).trans
                    (congrArg continuation decodedFinal).symm
                _ = ((ProtocolState.behavioralStateStep setup.program profile point).map
                    some).bind continuation := by
                  rw [← sourceDistribution, PMF.bind_map]
                  rfl
                _ = sourceContinuation setup profile rank execution.application.config := by
                  rw [PMF.bind_map]
                  change (ProtocolState.behavioralStateStep setup.program profile point).bind
                    (fun next => (ProtocolState.continuationDistribution setup.program profile
                      next).map
                      some) = sourceContinuation setup profile rank execution.application.config
                  rw [← PMF.map_bind, ProtocolState.behavioralStateStep_continuation]
                  change continuation (some point) = continuation
                    (sourceServicePrefix? setup rank execution.application.config)
                  exact (congrArg continuation decoded).symm
            _ = _ := PMF.bind_const _ _

end Vegas
