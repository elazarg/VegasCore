module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.Traffic
public import Vegas.Compile.EventGraphCheckpoint
public import Vegas.Game.Ledger.Basic
public import Vegas.Game.Ledger.Observation
public import GameTheory.Math.Probability.Support

@[expose] public section

/-! # Initial source and ledger traffic factorization

The actual ledger initial traffic is determined by the deviating player's source
view, even when initial private inputs are correlated. The joint law retains
one source configuration with its complete record of disqualifications.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- Equal source views give the same observation of the deviating player at graph initialization. -/
private theorem source_initial_playerObservation_eq
    (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
    (deviator : Player) (left right : State L setup.context)
    (same : (Config.initial left).view deviator = (Config.initial right).view deviator) :
    (compiledGraph setup deps).playerObserve deviator
        (EventGraph.Config.initial (setup.eventInputs left)) =
      (compiledGraph setup deps).playerObserve deviator
        (EventGraph.Config.initial (setup.eventInputs right)) := by
  have first := SourceCheckpoint.initial (deps := deps) setup left
  have second := SourceCheckpoint.initial (deps := deps) setup right
  exact checkpoint_playerObservation_eq_of_order setup _ 0
    (ContextRefs.initial_coversPrefix setup.program) deviator _ _ _ _
    EventGraph.Config.Reachable.initial EventGraph.Config.Reachable.initial
    (by change deviator ∉ (∅ : Finset Player); simp)
    (by change deviator ∉ (∅ : Finset Player); simp)
    (by rfl) first.ordered second.ordered first.agrees second.agrees first.history
    second.history (by rfl) (by rfl) same

/-- Initial ledger traffic factors through the deviating source view for the
supplied initial law, without an independence assumption on private types. -/
theorem source_initial_traffic_factorization
    (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
    {duration : (compiledGraph setup deps).EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    (deviator : Player) :
    ∃ noise : DecisionView deviator setup.context → PMF _,
      setup.initialDistribution.map (fun initial =>
        (Config.initial initial,
          (bindingTraffic (ledgerTimeouts setup deps duration)) leaks deviator
            (ReactiveApplication.Execution.initial (ledgerApplication setup deps duration leaks)
              (Ledger.State.initial (graph := compiledGraph setup deps)
                (setup.eventInputs initial))))) =
      (setup.initialDistribution.map Config.initial).bind fun source =>
        (noise (source.view deviator)).map fun extra => (source, extra) := by
  exact initial_bindingTraffic_factorization_of_view (ledgerTimeouts setup deps duration)
    leaks deviator setup.initialDistribution setup.eventInputs Config.initial
      (fun config => config.view deviator)
    (fun left _ right _ same => source_initial_playerObservation_eq setup deviator left right same)

end Vegas
