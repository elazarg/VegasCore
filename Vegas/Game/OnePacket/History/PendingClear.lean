module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.EventSuccess
public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound

@[expose] public section

/-! # Pending committed events retain public clarity -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "protocol" =>
  ReactiveApplication.ResponseMenu.protocol menu (initialDistribution setup)
  horizon scheduler
local notation "model" =>
  ReactiveApplication.ResponseMenu.information menu (initialDistribution setup)
  horizon scheduler

/-- From a clear configuration with the acceptance invariant, every actual
continuation remains publicly clear while the committed event is still pending.
This is independent of service, timing and the later response policies. -/
theorem pending_publicClear_of_acceptanceInvariant
    (certificate : (protocol).WellFoundedHistories)
    (profile : ∀ who, (model).BehavioralPolicy who) (stopped : (protocol).History → Prop)
    (who : Player) (entry : (application setup timeouts leaks).PlayerEntry)
    (message : Message Player (WitnessedPacket setup.informationGraph))
    (event : setup.informationGraph.EventId) (sent : setup.informationGraph.Config)
    (action : setup.informationGraph.Action event) (output : (setup.informationGraph.outputLayout
      event).Value)
    (start : (protocol).History) (current : (application setup timeouts leaks).Control)
    (state : start.state = some current)
    (clear : current.execution.application.config.defaulted = ∅)
    (invariant : AcceptanceInvariant setup timeouts leaks bounds horizon scheduler who entry
      message event
      sent action output (some current)) :
    ∀ final ∈ ((model).runBehavioralUntil certificate profile stopped start).support,
      ∀ control, final.state = some control →
        event ∉ control.execution.application.config.cut.completed →
          control.execution.application.config.defaulted = ∅ := by
  let property := fun state : (application setup timeouts leaks).ProtocolState =>
    AcceptanceInvariant setup timeouts leaks bounds horizon scheduler who entry message event sent
      action output state ∧
      match state with
      | none => False
      | some control => event ∉ control.execution.application.config.cut.completed →
          control.execution.application.config.defaulted = ∅
  have preserved : ∀ before joint (legal : (protocol).Legal before joint) after,
      property before → after ∈ ((protocol).step before ⟨joint, legal⟩).support → property after :=
      by
    intro before joint legal after holds reached
    have nextInvariant := acceptanceInvariant_transition (timeouts := timeouts) bounds horizon
      scheduler who entry
      message event sent action output before after joint legal holds.1 reached
    change after ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup) horizon
      scheduler
      before joint).support at reached
    cases before with
    | none => exact holds.1.elim
    | some current =>
      cases after with
      | none => exact nextInvariant.elim
      | some next =>
        refine ⟨nextInvariant, fun pending => ?_⟩
        have path := reactive_protocol_graph_steps timeouts leaks
          (initialDistribution setup) horizon
          scheduler current next joint reached
        have historyKept := EventGraph.Config.Step.path_history_prefix path
        have beforePending : event ∉ current.execution.application.config.cut.completed :=
          fun completed => pending
            (EventGraph.completed_subset_of_history_prefix _ _ historyKept completed)
        have beforeAt := holds.1.2.2.2.2.2.1 beforePending
        have nextAt := nextInvariant.2.2.2.2.2.1 pending
        rw [nextAt, ← beforeAt]
        exact holds.2 beforePending
  have initialProperty : property start.state := by
    rw [state]
    exact ⟨invariant, fun _ => clear⟩
  have remains := (model).runBehavioralUntil_support_closed certificate profile stopped property
    (fun history _ _ => preserved history.state) start initialProperty
  intro final supported control finalState pending
  have clearIfPending := (remains final supported).2
  rw [finalState] at clearIfPending
  exact clearIfPending pending

end Vegas
