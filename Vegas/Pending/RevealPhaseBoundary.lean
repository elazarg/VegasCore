module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.UntouchedEvents
public import Vegas.Pending.TerminalRuns
public import Vegas.Pending.RevealSubmissions
public import Vegas.Pending.CanonicalSlots
public import Vegas.Pending.OwnFreshCalls
public import Vegas.EventGraph.RevealRuns

@[expose] public section

/-! # Phase boundaries of a ledger run with concurrent reveals

A phase boundary at a rank is an execution reached by complete rounds within
the horizon in which every earlier event has completed, every later completed
event was completed automatically for a defaulted owner, and every recorded
response saw only earlier events ready. Rounds keep the bound on what responses
saw while only allowed events are ready, because a round that completes an
event records no response.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- **A phase boundary at a rank.** -/
structure PhaseBoundary (inputs : PMF graph.Inputs) (scheduler : (app).Scheduler)
    (players : Player → (app).Policy) (horizon : Nat)
    (rank : Nat) (execution : (app).Execution) :
    Prop where
  supported : execution ∈ ((app).roundsFrom
    (inputs.map State.initial) scheduler players
      execution.environmentRecall.length).support
  bounded : execution.environmentRecall.length ≤ horizon
  earlier : ∀ event : graph.EventId, event.val < rank →
    event ∈ execution.application.config.cut.completed
  later : ∀ event : graph.EventId, rank ≤ event.val →
    event ∈ execution.application.config.cut.completed →
      completionOf execution.application.config event = some ⟨event, none, none⟩ ∧
      execution.application.config.outputs event = failureOutput event ∧
      ∃ owner, graph.actor? event = some owner ∧
        owner ∈ execution.application.config.defaulted
  seen : SeenOnly (fun event : graph.EventId => event.val < rank) execution

/-- A run within the horizon keeps the execution supported and within the
horizon. -/
theorem runUntilHorizon_bounded {horizon : Nat}
    {scheduler : (app).Scheduler}
    {players : Player → (app).Policy}
    {stop : (app).Execution → Prop} [DecidablePred stop]
    {execution final : (app).Execution}
    (supported : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler players
        execution.environmentRecall.length).support)
    (bounded : execution.environmentRecall.length ≤ horizon)
    (reached : final ∈ ((app).runUntilHorizon scheduler players stop horizon execution).support) :
    final ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler players
        final.environmentRecall.length).support ∧
    final.environmentRecall.length ≤ horizon := by
  refine ⟨(app).roundsFrom_runUntil scheduler players (inputs.map State.initial) stop _
    execution final supported reached, ?_⟩
  obtain ⟨used, enough, _, lengths⟩ := (app).runUntil_runRounds scheduler players stop _
    execution final reached
  omega

/-- A phase boundary starts an unfinished run inside its interval. Any honest
submission for a reveal in that interval names an accepted opening. -/
theorem PhaseBoundary.reveal_start
    {scheduler : (app).Scheduler}
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile) (who : Player)
    (deviation : (app).Policy) {horizon : Nat}
    (relaxed : graph.RevealRelaxedOrdered) {start finish : Nat}
    (run : RevealRun graph start finish)
    {execution : (app).Execution}
    (boundary : PhaseBoundary inputs scheduler (Function.update
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference) who deviation)
      horizon start execution) :
    (¬ BlockDone finish execution.application.config →
      InBlock start finish execution.application.config) ∧
      HonestBlockSubmissions who start finish execution := by
  refine ⟨fun running => ⟨boundary.earlier, fun event late done =>
    running (run.done_of_later relaxed late done)⟩, ?_⟩
  exact honestBlockSubmissions_start who start finish execution
    (fun owner different => (canonicalSlots_roundsFrom timeouts leaks inputs
        (relaxed.actorSerial) scheduler _ owner
      firstTurnTiming reference (Function.update_of_ne different _ _)
      execution.environmentRecall.length execution boundary.supported).1)
    (fun event early _ => boundary.seen.untouched (by omega))

end Vegas
