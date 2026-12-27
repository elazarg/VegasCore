module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Audit.TimedDelivery
public import Vegas.Ledger.Audit.ReportObservation
public import Vegas.Ledger.Execution.GraphSteps

@[expose] public section

/-! # Timing and authenticity of received ledger packets -/

namespace Vegas.Ledger

open Interaction GameTheory.Protocol ReactiveApplication

variable {Player Recipient : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

local notation "app" => reactiveApplication deadlines leaks

private theorem trafficStep_credential (initial : PMF (State graph)) (horizon : Nat)
    (builder : (app).Builder) (before after : (app).ProtocolState)
    (joint : Player → Option (app).Action)
    (reached : after ∈ ((app).transition initial horizon builder before joint).support)
    (record : (app).TrafficRecord) (sent : record ∈ (app).trafficStep before after) :
    record.envelope.payload.credential = record.observation.credentialFor
      record.envelope.payload.packet := by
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
        exact reactiveApplication_packet_credential deadlines leaks execution.application who
          (execution.network.known who) material

/-- If a valid envelope has been emitted, its event's predecessors are still
complete at the current execution. This applies on legal raw histories. -/
theorem completed_of_valid_traffic (initial : PMF (State graph)) (horizon : Nat)
    (builder : (app).Builder) :
    ∀ {state} (trace : ((app).protocol initial horizon builder).Trace state)
      (control : (app).Control), state = some control →
      ∀ record ∈ (app).trafficAudit initial horizon builder trace,
      ∀ event, record.envelope.payload.packet.event? graph = some event →
      record.envelope.payload.credentialValid = true →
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
      have empty : (app).trafficAudit initial horizon builder trace = [] :=
        (app).trafficAudit_eq_stateTraffic initial horizon builder trace
      simp [empty, ReactiveApplication.trafficStep] at sent
    | some previous =>
      have path := reactive_protocol_graph_steps deadlines leaks initial horizon builder
        previous control joint reached
      apply EventGraph.Config.Step.path_completed_mono path
      rcases sent with earlier | new
      · exact ih previous rfl record earlier event named valid prior predecessor
      · have credential := trafficStep_credential deadlines leaks initial horizon builder
          (some previous) (some control) joint reached record new
        obtain ⟨candidate, packet, issued⟩ := (EnvelopeContent.credentialValid_iff _).mp valid
        cases Option.some.inj (packet.symm.trans named)
        rw [credential] at issued
        unfold PublicView.credentialFor at issued
        rw [packet, Option.bind_some] at issued
        have completed := ((PublicView.readinessCredential?_eq_some_iff _ _ _).mp issued).2
        have observation : record.observation = previous.execution.application.publicView := by
          obtain ⟨_, _, shape⟩ := List.mem_map.mp new
          exact (congrArg ReactiveApplication.TrafficRecord.observation shape).symm
        rw [observation] at completed
        exact (previous.execution.application.config.history_exact prior).mp
          (completed prior predecessor)

/-- Clock-dependent delivery cannot expose a credential-valid packet before any
of its event's prerequisites is complete. -/
theorem completed_of_valid_delivered (initial : PMF (State graph)) (horizon : Nat)
    (builder : (app).Builder) (control : (app).Control)
    (trace : ((app).protocol initial horizon builder).Trace (some control))
    (delay : Recipient → Message Player (EnvelopeContent graph) → Nat) (recipient : Recipient)
    (message : Message Player (EnvelopeContent graph))
    (seen : message ∈ control.execution.deliveredArchive (app) PublicView.clock delay recipient)
    (event : graph.EventId) (named : message.payload.packet.event? graph = some event)
    (valid : message.payload.credentialValid = true) (prior : graph.EventId)
    (predecessor : prior ∈ graph.order.predecessors event) :
    prior ∈ control.execution.application.config.cut.completed := by
  obtain ⟨record, sent, rfl, _⟩ :=
    ((app).mem_deliveredPackets PublicView.clock delay recipient _ _ _).mp seen
  apply completed_of_valid_traffic deadlines leaks initial horizon builder trace control rfl
    record _ event named valid prior predecessor
  rwa [(app).trafficAudit_eq_stateTraffic initial horizon builder trace]

end Vegas.Ledger
