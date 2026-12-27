module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.Turn
public import Vegas.EventGraph.PrefixPolicy
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Response.ActivationRecall
public import Vegas.Ledger.Event.Boundary
public import Vegas.Ledger.Execution.GraphSteps
public import Vegas.Ledger.Builder.Async
public import Vegas.Ledger.Outcome.Publication
public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.EventGraph.CanonicalStep
public import Vegas.EventGraph.BarrierBlocks
public import Interaction.ReactiveRoundReachability
public import Interaction.ReactiveRawRoundTrace
public import Interaction.ReactiveStopping
public import Interaction.ReactiveRecallInvariant

@[expose] public section

/-! # Runs that end by the horizon

The service completes every event by the horizon, and a terminal configuration never changes.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- **Runs end by the horizon.** Every final of a run stopped at `stop` satisfies
`stop` when every terminal configuration does, since the contract completes
every event by the horizon. -/
theorem runUntilHorizon_stop {horizon : Nat}
    {scheduler : (app).Scheduler}
    {delay bound : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
        (inputs.map State.initial) horizon scheduler delay bound)
    (players : Player → (app).Policy)
    (stop : (app).Execution → Prop) [DecidablePred stop]
    (terminalStops : ∀ execution : (app).Execution,
      execution.application.config.cut.Terminal → stop execution)
    (execution : (app).Execution)
    (supported : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler players
        execution.environmentRecall.length).support)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    ∀ final ∈ ((app).runUntilHorizon scheduler players
      stop horizon execution).support, stop final := by
  intro final reached
  let remaining := horizon - execution.environmentRecall.length
  change final ∈ ((app).runUntil scheduler players stop remaining execution).support at reached
  rcases (app).runUntil_stopped scheduler players stop remaining execution final reached
      with done | _
  · exact done
  obtain ⟨used, enough, rounds, _⟩ := (app).runUntil_runRounds scheduler players stop remaining
    execution final reached
  obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon
    scheduler
    players execution.environmentRecall.length bounded execution supported
  obtain ⟨finalTrace⟩ := (app).raw_trace_runRounds (inputs.map State.initial) horizon
    scheduler
    players (remaining - used) used execution final
    (by simpa only [Nat.sub_add_cancel enough] using trace) rounds
  apply terminalStops
  exact contract.completes _ finalTrace (by
    change remaining - used = 0 ∧ _
    exact ⟨by dsimp only [remaining] at *; omega, rfl⟩)

/-- A round from a terminal configuration keeps it. -/
theorem round_config_eq_of_terminal
    {scheduler : (app).Scheduler}
    {players : Player → (app).Policy}
    {execution next : (app).Execution}
    (terminal : execution.application.config.cut.Terminal)
    (reached : next ∈ ((app).round scheduler players execution).support) :
    next.application.config = execution.application.config := by
  exact EventGraph.Config.Step.path_eq_of_terminal
    (reactive_round_graph_steps timeouts leaks _ _ _ _ reached)
    terminal

/-- Rounds from a terminal configuration keep it. -/
theorem runRounds_config_eq_of_terminal
    (scheduler : (app).Scheduler)
    (players : Player → (app).Policy) :
    ∀ (count : Nat) (execution final : (app).Execution),
      execution.application.config.cut.Terminal →
      final ∈ ((app).runRounds scheduler players count execution).support →
      final.application.config = execution.application.config := by
  intro count
  induction count with
  | zero =>
      intro execution final _ reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      rfl
  | succ count ih =>
      intro execution final terminal reached
      simp only [ReactiveApplication.runRounds] at reached
      obtain ⟨next, moved, rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      have same := round_config_eq_of_terminal terminal moved
      rw [ih next final (same ▸ terminal) rest, same]

end Vegas
