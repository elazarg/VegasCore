module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveOwnPlay
public import Vegas.Game.OnePacket.Delivery.Fidelity
public import Vegas.Game.OnePacket.Delivery.Payoffs

@[expose] public section

/-! # Sequential equilibria of a program are played with one packet

Every sequential equilibrium of the intended game is played by one of the one-packet game
(`Vegas.intended_onePacket_sequentialEquilibrium_preserved`), with the same decisions,
beliefs, results and payoffs. The one-packet game delivers the program
(`Vegas.delivery_laws`) for its stakes (`Vegas.delivery_stakes`), and delivery preserves
sequential equilibria
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [Finite setup.intendedProtocol.History]
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (excludedPayoff : Player → ℝ)

local notation "Initial" => initialDistribution setup
local notation "Menu" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler

/-- **Sequential equilibria of a program are played with one packet per event.** -/
theorem intended_onePacket_sequentialEquilibrium_preserved (wellFormed : setup.WellFormed)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon scheduler bound)
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (timely : AsyncTimely timeouts delay bound)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount) :
    ∃ native : (N).BehavioralAssessment,
      OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native ∧
      native.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon scheduler)
        (fun who site => native.truncatedContinuationContext site
          (fun final => exclusionBase setup timeouts parameter utility excludedPayoff leaks
            final.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((N).runBehavioral native.strategy (2 * horizon + 1)).support,
        ∀ control, final.state = some control →
          control.execution.application.config.defaulted = ∅) ∧
      ((N).runBehavioral native.strategy (2 * horizon + 1)).map
        (readoutExclusion setup timeouts leaks bounds Initial horizon scheduler parameter utility
          excludedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  classical
  have laws := delivery_laws (horizon := horizon) (scheduler := scheduler) wellFormed covers
    capacity opportunity inclusion completes timely
  have : Finite ((Menu).protocol Initial horizon scheduler).History :=
    (Menu).finite_history Initial horizon scheduler
  have bounded := (Menu).bounded Initial horizon scheduler
  obtain ⟨native, lottery, hidden, follows, optimal⟩ := laws.exists_sequentialEquilibrium
    (delivery_stakes parameter utility excludedPayoff wellFormed completes below)
    setup.intendedModel_decisionRecall ((Menu).decisionRecall Initial horizon scheduler)
    (fun who info => responseChoice setup timeouts leaks bounds Initial horizon scheduler who info
      ⟨none⟩) setup.intended_bounded.wellFoundedHistories bounded.wellFoundedHistories
    equilibrium
  obtain ⟨_, regular, -⟩ := equilibrium.2
  refine ⟨native, delivery_fidelity wellFormed completes laws follows fun who site =>
      (regular 0).1 who site,
    (BehavioralAssessment.isSequentialEquilibrium_iff_truncated_of_bounded _ native _
      bounded.wellFoundedHistories bounded _).mp optimal, ?_, ?_⟩
  · intro final member control current
    rw [← (N).runBehavioralTerminalFrom_initHistory bounded.wellFoundedHistories _ bounded]
      at member
    obtain ⟨y, r, placed⟩ := laws.terminal_placed _ follows.plays follows.prompt delivery_start
      rfl member
    obtain ⟨_, _, _, stands⟩ := place_eq_some wellFormed current placed
    exact stands.clear
  · rw [← (N).runBehavioralTerminalFrom_initHistory bounded.wellFoundedHistories _ bounded,
      ← setup.intendedModel.runBehavioralTerminalFrom_initHistory
        setup.intended_bounded.wellFoundedHistories _ setup.intended_bounded]
    refine laws.terminal_map _ _ follows.plays follows.prompt delivery_start rfl
      fun placed over => Prod.ext (delivery_readout wellFormed completes placed over)
        (funext fun who => ?_)
    exact (delivery_pays parameter utility excludedPayoff wellFormed completes placed over).trans
      (setup.intended_exclusionReadoutUtility wellFormed parameter utility excludedPayoff _
        who).symm

end Vegas
