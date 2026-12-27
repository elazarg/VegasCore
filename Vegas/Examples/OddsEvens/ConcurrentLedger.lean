module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.ConcurrentGraph
public import Vegas.Game.Concurrent.Correspondence
public import Vegas.Ledger.Periodic.Completion
public import Interaction.MessageNetworkObservation

@[expose] public section

noncomputable section

namespace Vegas.Examples.OddsEvensConcurrent

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability
open OddsEvens

/-- Select all pending identifiers at every activation. -/
abbrev leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph) :=
  MessageNetwork.ObservationRule.allPending

/-- Uniform six-tick relative deadlines for the concurrent application. -/
def duration : graph.EventId → Nat := fun _ => 6

abbrev ledgerHorizon := Periodic.horizon

/-- The periodic builder drains traffic, activates both players, expires events and ticks. -/
def ledgerBuilder : (ledgerApplication setup dependencies duration leaks).Builder :=
  Periodic.builder graph (Equiv.refl Bool) leaks

/-- The periodic builder meets the timeliness contract. -/
theorem builder_timely :
    TimelyBuilder (ledgerTimeouts setup dependencies duration) leaks
      (ledgerInitialDistribution setup dependencies) ledgerHorizon ledgerBuilder
      (fun _ => 3) (fun _ => 2) := by
  change TimelyBuilder (Periodic.timeouts graph) leaks
    (ledgerInitialDistribution setup dependencies) Periodic.horizon
    (Periodic.builder graph (Equiv.refl Bool) leaks) (fun _ => 3) (fun _ => 2)
  have supplied := Periodic.timely (graph := graph) (roster := Equiv.refl Bool)
    (leaks := leaks) (inputLaw := setup.initialDistribution.map setup.eventInputs)
    (by rw [event_count]) (by
      intro event
      obtain ⟨who, owned⟩ := all_owned event
      rw [owned]
      rfl)
  simpa only [duration, ledgerBuilder, ledgerTimeouts, ledgerHorizon,
    Periodic.timeouts, Periodic.initial, ledgerInitialDistribution,
    PMF.map_comp, Function.comp_def] using supplied

/-- Every owned move fits before its deadline. -/
theorem meets_deadlines :
    MeetsDeadlines (ledgerTimeouts setup dependencies duration)
      (fun _ => 3) (fun _ => 2) := Periodic.meets (graph := graph)

/-- The compiled fair clients act at their first event opportunity. -/
def clients : Player → (ledgerApplication setup dependencies duration leaks).Policy :=
  turnPolicy (ledgerTimeouts setup dependencies duration) leaks (fun _ => 2) 0
    firstTurnTiming (effectiveOpening graphClients)

/-- The compiled periodic application preserves the fair Nash equilibrium for the declared
payouts alone, with its full law. -/
theorem ledger_equilibrium :
    let app := ledgerApplication setup dependencies duration leaks
    let onLedger := app.roundsFrom (ledgerInitialDistribution setup dependencies) ledgerBuilder
      clients ledgerHorizon
    IsεNash (ledgerGame setup dependencies duration leaks ledgerBuilder ledgerHorizon)
      (setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility) 0 clients ∧
    (∀ final ∈ onLedger.support,
      final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
        ∃ terminal,
          rankedReadout setup dependencies duration leaks (app.finished final) =
            some terminal ∧ ∀ who,
              failedReveals program who (publicOutcome program terminal) = 0) ∧
    onLedger.map (fun final =>
      (rankedReadout setup dependencies duration leaks (app.finished final),
        setup.graphConfigPayoff dependencies (fun _ => ()) sourceUtility
          final.application.config)) = uniformJointDistribution ∧
    ∀ who, expect onLedger (fun final => setup.graphConfigPayoff dependencies (fun _ => ())
      sourceUtility final.application.config who) = 100 := by
  intro app onLedger
  obtain ⟨clean, law⟩ := ledger_compileIntendedExtension_payoff_distribution
    setup dependencies duration leaks ledgerBuilder (fun _ => 2) builder_timely relaxed
    wellFormed meets_deadlines (fun _ => ()) sourceUtility uniformAssessment.strategy target
    target_extends 0
  have nash := (ledger_compileIntendedExtension_isεNash_iff setup dependencies duration
    leaks ledgerBuilder (fun _ => 2) builder_timely relaxed wellFormed meets_deadlines
    (fun _ => ()) sourceUtility uniformAssessment.strategy target target_extends finiteBindingTypes
    utility_bounded failures_unprofitable 0 0).mp uniform_isNash
  have exactLaw := law.trans uniform_joint_distribution
  refine ⟨nash, fun final reached => clean final ?_, exactLaw, ?_⟩
  · -- Compare the laws, not the memberships, which would evaluate the concrete game.
    refine Eq.mp (congrArg (fun law => final ∈ PMF.support law) ?_) reached
    rfl
  intro who
  have expected := congrArg (fun law => expect law (fun observed => observed.2 who)) exactLaw
  rw [expect_map] at expected
  exact expected.trans (uniformJointDistribution_expected_payoff who)

end Vegas.Examples.OddsEvensConcurrent
