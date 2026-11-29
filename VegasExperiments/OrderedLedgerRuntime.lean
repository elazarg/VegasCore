module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OrderedLedgerLane
public import VegasExperiments.AgeGossip
public import VegasExperiments.GossipLedgerCompiler
public import VegasExperiments.TimedStepAgreement

@[expose] public section

/-! # Ordered delivery and local building for typed event graphs

Player routes use authenticated identity and admission order. A reserved
route serves the event and owner lane before its builder cutoff. The driver
runs those delivery events and then consumes the builder's actual block.
System commands such as chance and expiry use the event calendar.
-/

noncomputable section

namespace VegasExperiments.OrderedLedgerRuntime

open Vegas Vegas.EventGraphRuntime Interaction RetainedQueueBackend
  GameTheory.Protocol GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player]

/-- A route uses only the recipient, authenticated identity and admission
position. The result is a transit delay, or no delivery on this route. -/
abbrev Route (Player : Type) := Player → MessageId Player → Nat → Option Nat

variable (route : Route Player) {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

def due (who : Player)
    (context : MessageNetwork.ObservationContext Player (WitnessedPacket graph.sequentialize)) :
    List (Packet graph) :=
  let ordered := AgeGossip.serviceOrderContext context
  ordered.pending.filter fun packet =>
    ((AgeGossip.emittedAt ordered packet.id).bind fun sent =>
      (route who packet.id sent).map (sent + ·)).any (· ≤ ordered.clock)

def observation : Observation graph := fun who context =>
  PMF.pure ((due route who context).map Message.id).toFinset

instance : (observation route (graph := graph)).FiniteSupport where
  support_finite _ _ := by simp [observation]

variable (calendar : Calendar graph)

def service : GossipLedger.Service graph where
  observation := observation route
  observationFinite := inferInstance
  calendar := calendar

abbrev runtime := app graph (observation route)
abbrev horizon := RetainedQueueBackend.horizon graph calendar
abbrev scheduler := GossipLedger.scheduler (service route calendar)

local notation "machine" => runtime route (graph := graph)
local notation "plan" => rosterPlan graph calendar.poll

/-- The packets arriving at this reader are replayed through the ordered
transport before reading its local inbox. -/
def receive (execution : (machine).Execution) (who : Player) : Finset (MessageId Player) :=
  let owed := due route who (execution.observationContext (machine))
  let arrived := OrderedLedgerLane.deliver (OrderedLedgerLane.ingress execution.network) who owed
  ((arrived.inbox who).map Message.id).toFinset

private theorem receive_eq (execution : (machine).Execution) (who : Player)
    (unique : execution.network.UniqueIds) :
    PMF.pure (receive route execution who) =
      observation route who (execution.observationContext (machine)) := by
  let owed := due route who (execution.observationContext (machine))
  have loc : OrderedLedgerLane.deliver (OrderedLedgerLane.ingress execution.network) who owed =
      { OrderedLedgerLane.ingress execution.network with inbox := fun recipient =>
        if recipient = who then owed else [] } := by
    rw [OrderedLedgerLane.deliver_eq (OrderedLedgerLane.ingress execution.network) who owed
      (fun packet member => OrderedLedgerLane.look_up_pending execution.network unique packet
        (List.mem_of_mem_filter member))]
    simp [OrderedLedgerLane.ingress]
  change PMF.pure (((OrderedLedgerLane.deliver _ _ owed).inbox who).map Message.id).toFinset =
    PMF.pure (owed.map Message.id).toFinset
  rw [loc]
  simp

def process (execution : (machine).Execution) (command : (machine).Command) :
    PMF ((machine).Command × (machine).Execution) :=
  match command with
  | .activate who =>
      PMF.pure (command, execution.sampledActivation (machine) who (receive route execution who))
  | _ => (execution.environmentStep (machine) command).map (Prod.mk command)

/-- The ordered service runs a local builder at a protected cutoff. The
calendar handles changes of the public clock, client reads and expiry. -/
def driver : TimedRuntime.Driver (machine) := fun execution =>
  match plan[execution.environmentRecall.length]? with
  | some (_, .includeLatest event owner) =>
      process route execution (OrderedLedgerLane.command (observation route) event owner
        execution.network)
  | _ => (scheduler route calendar execution.environmentRecall
      (execution.observeEnvironment (machine))).bind (process route execution)

private theorem process_eq (execution : (machine).Execution) (command : (machine).Command)
    (unique : execution.network.UniqueIds) :
    process route execution command =
      (execution.environmentStep (machine) command).map (Prod.mk command) := by
  cases command with
  | wait | «include» _ | application _ => rfl
  | activate who =>
      have supplied : (machine).observePending who (execution.observationContext (machine)) =
          PMF.pure (receive route execution who) := (receive_eq route execution who unique).symm
      simp only [process, Execution.activation_samples, supplied, PMF.pure_map]

/-- Authentic identities allow the two boundary semantics to be compared.
The projection is derived from the actual local delivery and cutoff rules. -/
theorem driver_eq (execution : (machine).Execution) (unique : execution.network.UniqueIds) :
    driver route calendar execution =
      TimedRuntime.drive (machine) (scheduler route calendar)
        (fun state command => state.environmentStep (machine) command) execution := by
  let history := execution.environmentRecall
  let view := execution.observeEnvironment (machine)
  have original : TimedRuntime.drive (machine) (scheduler route calendar)
      (fun state command => state.environmentStep (machine) command) execution =
      (scheduler route calendar history view).bind (process route execution) := by
    unfold TimedRuntime.drive
    apply bind_congr_on_support _
    intro command _
    exact (process_eq route execution command unique).symm
  rw [original]
  unfold driver
  cases entry : plan[history.length]? with
  | none => rfl
  | some tagged =>
      obtain ⟨event, instruction⟩ := tagged
      cases instruction <;> try rfl
      rename_i addressed owner
      have chosen : scheduler route calendar history view =
          PMF.pure (reactiveLatest (rosterTimeouts graph) (observation route)
            addressed owner view) := by
        have same := congrFun (congrFun
          (GossipLedger.scheduler_eq (service route calendar)) history) view
        change scheduler route calendar history view = readyRosterScheduler graph
          (observation route) calendar.poll (idleNetwork (rosterTimeouts graph) (observation route))
          history view at same
        rw [same]
        simp only [readyRosterScheduler, entry, rosterScheduler, interactionInstruction]
      rw [chosen, PMF.pure_bind]
      exact congrArg (process route execution)
        (OrderedLedgerLane.command_eq (observation route) addressed owner execution unique)

theorem transition_agrees (initial : PMF (machine).State) {state : (machine).ProtocolState}
    (trace : ((machine).protocol initial (horizon calendar) (scheduler route calendar)).Trace
      state) (joint : Player → Option (machine).Action) :
    (machine).transition initial (horizon calendar) (scheduler route calendar) state joint =
      TimedRuntime.transition (machine) (driver route calendar) initial (horizon calendar)
        (scheduler route calendar) state joint := by
  refine TimedRuntime.transition_eq_of_driver_agreement _ _ _ _ _ ?_ trace joint
  intro control prior
  have unique := (machine).uniqueIds_history (scheduler route calendar) initial
    (horizon calendar) control prior
  exact driver_eq route calendar control.execution unique

end VegasExperiments.OrderedLedgerRuntime
