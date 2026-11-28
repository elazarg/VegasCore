module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.TimedDelivery
public import Vegas.Pending.CountReportObservation
public import Vegas.Pending.ReactiveGraphSteps

@[expose] public section

/-! # Timing and authenticity of received ledger packets -/

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Protocol ReactiveApplication

variable {Player Recipient : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

local notation "app" => reactiveApplication timeouts leaks

/-- A watcher can detect a sender's count violation from its delivered
archive once the sender's stream has arrived. Other senders may still have
undelivered packets. -/
theorem deliveredArchive_reports_sender (initial : PMF (State graph)) (horizon : Nat)
    (scheduler : (app).Scheduler) (control : (app).Control)
    (trace : ((app).protocol initial horizon scheduler).Trace (some control))
    (delay : Recipient → Message Player (WitnessedPacket graph) → Nat) (watcher : Recipient)
    (sender : Player)
    (timely : ∀ record ∈ (app).executionTraffic control.execution,
      record.envelope.sender = sender →
      record.observation.clock + delay watcher record.envelope ≤
        control.execution.application.clock) :
    let seen := control.execution.deliveredArchive (app) PublicView.clock delay watcher
    ((observedCountReports seen).find? (fun message => message.sender == sender)).isSome ↔
      ∃ message ∈ control.execution.network.inputs, message.sender = sender ∧
        countPermits control.execution.network.inputs message = false := by
  intro seen
  apply observedCountReports_sender_history timeouts leaks initial horizon scheduler control trace
  · exact (app).deliveredArchive_subset_inputs PublicView.clock delay watcher initial horizon
      scheduler control trace
  · intro message member authored
    have inputs := (app).stateTraffic_inputs initial horizon scheduler trace
    change ((app).executionTraffic control.execution).map TrafficRecord.envelope =
      control.execution.network.inputs at inputs
    rw [← inputs] at member
    obtain ⟨record, recorded, rfl⟩ := List.mem_map.mp member
    exact ((app).mem_deliveredPackets PublicView.clock delay watcher _ _ _).mpr
      ⟨record, recorded, rfl, timely record recorded authored⟩

private theorem trafficStep_token (initial : PMF (State graph)) (horizon : Nat)
    (scheduler : (app).Scheduler) (before after : (app).ProtocolState)
    (joint : Player → Option (app).Action)
    (reached : after ∈ ((app).transition initial horizon scheduler before joint).support)
    (record : (app).TrafficRecord) (sent : record ∈ (app).trafficStep before after) :
    record.envelope.payload.token = record.observation.tokenFor record.envelope.payload.call := by
  cases before with
  | none => simp [ReactiveApplication.trafficStep] at sent
  | some control =>
    rcases control with ⟨remaining, actor, execution⟩
    cases actor with
    | none =>
      cases remaining with
      | zero =>
        cases (PMF.mem_support_pure_iff _ _).mp reached
        simp [ReactiveApplication.trafficStep] at sent
      | succ remaining =>
        obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
        obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
        rw [(app).trafficStep_environment execution next command supported remaining] at sent
        exact (List.not_mem_nil sent).elim
    | some who =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      rcases selected : (joint who).getD ⟨none⟩ with ⟨transmission⟩
      cases transmission with
      | none => simp [ReactiveApplication.trafficStep, Execution.respond, selected] at sent
      | some material =>
        simp only [ReactiveApplication.trafficStep, selected, Execution.respond,
          MessageNetwork.submit, List.drop_left, List.map_cons, List.map_nil,
          List.mem_singleton] at sent
        subst record
        exact reactiveApplication_packet_token timeouts leaks execution.application who
          (execution.network.known who) material

/-- If a valid envelope has been emitted, its event's predecessors are still
complete at the current execution. This applies on legal raw histories. -/
theorem completed_of_valid_traffic (initial : PMF (State graph)) (horizon : Nat)
    (scheduler : (app).Scheduler) :
    ∀ {state} (trace : ((app).protocol initial horizon scheduler).Trace state)
      (control : (app).Control), state = some control →
      ∀ record ∈ (app).trafficAudit initial horizon scheduler trace,
      ∀ event, record.envelope.payload.call.event? graph = some event →
      record.envelope.payload.tokenValid = true →
      ∀ prior ∈ graph.order.predecessors event,
        prior ∈ control.execution.application.config.cut.completed := by
  intro state trace
  induction trace with
  | start => intro control same; cases same
  | @extend before after trace joint legal reached ih =>
    intro control same record sent event named valid prior predecessor
    subst after
    rw [ReactiveApplication.trafficAudit, List.mem_append] at sent
    cases before with
    | none =>
      have empty : (app).trafficAudit initial horizon scheduler trace = [] :=
        (app).trafficAudit_eq_stateTraffic initial horizon scheduler trace
      simp [empty, ReactiveApplication.trafficStep] at sent
    | some previous =>
      have path := reactive_protocol_graph_steps timeouts leaks initial horizon scheduler
        previous control joint reached
      apply EventGraph.Config.Step.path_completed_mono path
      rcases sent with earlier | new
      · exact ih previous rfl record earlier event named valid prior predecessor
      · have token := trafficStep_token timeouts leaks initial horizon scheduler
          (some previous) (some control) joint reached record new
        obtain ⟨candidate, call, issued⟩ := (WitnessedPacket.tokenValid_iff _).mp valid
        cases Option.some.inj (call.symm.trans named)
        rw [token] at issued
        unfold PublicView.tokenFor at issued
        rw [call, Option.bind_some] at issued
        have completed := ((PublicView.readinessToken?_eq_some_iff _ _ _).mp issued).2
        have observation : record.observation = previous.execution.application.publicView := by
          obtain ⟨_, _, shape⟩ := List.mem_map.mp new
          exact (congrArg ReactiveApplication.TrafficRecord.observation shape).symm
        rw [observation] at completed
        exact (previous.execution.application.config.history_exact prior).mp
          (completed prior predecessor)

/-- Clock-dependent delivery cannot expose a token-valid packet before any
of its event's prerequisites is complete. -/
theorem completed_of_valid_delivered (initial : PMF (State graph)) (horizon : Nat)
    (scheduler : (app).Scheduler) (control : (app).Control)
    (trace : ((app).protocol initial horizon scheduler).Trace (some control))
    (delay : Recipient → Message Player (WitnessedPacket graph) → Nat) (recipient : Recipient)
    (message : Message Player (WitnessedPacket graph))
    (seen : message ∈ control.execution.deliveredArchive (app) PublicView.clock delay recipient)
    (event : graph.EventId) (named : message.payload.call.event? graph = some event)
    (valid : message.payload.tokenValid = true) (prior : graph.EventId)
    (predecessor : prior ∈ graph.order.predecessors event) :
    prior ∈ control.execution.application.config.cut.completed := by
  obtain ⟨record, sent, rfl, _⟩ :=
    ((app).mem_deliveredPackets PublicView.clock delay recipient _ _ _).mp seen
  apply completed_of_valid_traffic timeouts leaks initial horizon scheduler trace control rfl
    record _ event named valid prior predecessor
  rwa [(app).trafficAudit_eq_stateTraffic initial horizon scheduler trace]

end Vegas.EventGraphRuntime
