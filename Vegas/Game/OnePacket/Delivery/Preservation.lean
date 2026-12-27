module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.OwnPlay
public import Vegas.Game.OnePacket.Delivery.Fidelity
public import Vegas.Game.OnePacket.Delivery.Payoffs

@[expose] public section

/-! # Sequential equilibria of a program are played with one packet

The one-packet game delivers a program (`Vegas.delivery_laws`) for its stakes
(`Vegas.delivery_stakes`), and delivery preserves sequential equilibria
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`). So every
sequential equilibrium of a program is played by one of the one-packet game, with the same
decisions, beliefs, results and payoffs. This holds for both kinds of program.

* If players may omit actions, then a player that omits one leaves with its exit payoff
  (`Vegas.offered_onePacket_sequentialEquilibrium_preserved`). An equilibrium in which players
  withhold is kept too. The private inputs have to be independent, and those of a player that has
  failed irrelevant for the payoffs of the others.
* If players may not omit actions, then the initial state may be drawn from any distribution, but
  the program has to pay at least the exit payoff
  (`Vegas.intended_onePacket_sequentialEquilibrium_preserved`). Then nobody is disqualified, and the
  packets and later results are kept too.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {builder : (application setup timeouts leaks).Builder}
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) builder]
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (disqualifiedPayoff : Player → ℝ)

local notation "Initial" => initialDistribution setup
local notation "Menu" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  builder

/-- **Clients have the results and payoffs of the program**, however their holes are filled. -/
theorem delivery_client_distribution [Finite (setup.offeredProtocol omits).History]
    (laws : (delivery O timeouts leaks bounds horizon builder).Laws)
    (completes : CompletesPlay timeouts leaks Initial horizon builder)
    (strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who)
    (late : (delivery O timeouts leaks bounds horizon builder).Key →
      PMF (Option (delivery O timeouts leaks bounds horizon builder).Way))
    (unplanned : (who : Player) → (N).BehavioralPolicy who) :
    ((N).runBehavioral ((delivery O timeouts leaks bounds horizon builder).client strategy late
        unplanned) (2 * horizon + 1)).map
      (readoutDisqualification setup timeouts leaks bounds Initial horizon builder parameter
        utility disqualifiedPayoff) =
      ((setup.offeredModel omits).runBehavioral strategy (instructionCount setup.program + 1)).map
        (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  classical
  have : Finite ((Menu).protocol Initial horizon builder).History :=
    (Menu).finite_history Initial horizon builder
  have bounded := (Menu).bounded Initial horizon builder
  rw [← (N).runBehavioralTerminalFrom_initHistory bounded.wellFoundedHistories _ bounded,
    ← (setup.offeredModel omits).runBehavioralTerminalFrom_initHistory
      (setup.offered_bounded omits).wellFoundedHistories _ (setup.offered_bounded omits)]
  exact laws.terminal_map _ _ Delivery.client_plays
    (fun _ _ first => Delivery.timing_of_first first) delivery_start rfl
    fun placed over => Prod.ext (delivery_readout completes placed over)
      (funext fun who => delivery_pays parameter utility disqualifiedPayoff completes placed over)

/-- If the ledger delivers the program, then every sequential equilibrium of the program is played
on it. The strategies of the program are followed, and the results and payoffs are the same. -/
theorem delivery_sequentialEquilibrium [Finite (setup.offeredProtocol omits).History]
    (laws : (delivery O timeouts leaks bounds horizon builder).Laws)
    (completes : CompletesPlay timeouts leaks Initial horizon builder)
    (irrelevant : omits = true → setup.FailedInputsIrrelevant parameter utility)
    (below : omits = false → ∀ (final : (setup.offeredProtocol omits).History),
      (setup.offeredProtocol omits).terminal final.state → ∀ who,
        disqualifiedPayoff who ≤ programPayoff parameter utility disqualifiedPayoff who final)
    {assessment : (setup.offeredModel omits).BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall omits).decisionInformationAntichain
      (setup.offered_bounded omits).wellFoundedHistories
      (programPayoff parameter utility disqualifiedPayoff)) :
    ∃ (onLedger : (N).BehavioralAssessment) (lottery : _) (hidden : _),
      Delivery.Follows _ laws assessment onLedger lottery hidden ∧
      onLedger.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon builder)
        (fun who site => onLedger.truncatedContinuationContext site
          (fun final => disqualificationBase setup timeouts parameter utility disqualifiedPayoff
            leaks
            final.state who) (2 * horizon + 1)) ∧
      ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).map
        (readoutDisqualification setup timeouts leaks bounds Initial horizon builder parameter
          utility
          disqualifiedPayoff) =
        ((setup.offeredModel omits).runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
            (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  classical
  have : Finite ((Menu).protocol Initial horizon builder).History :=
    (Menu).finite_history Initial horizon builder
  have bounded := (Menu).bounded Initial horizon builder
  obtain ⟨onLedger, lottery, hidden, follows, optimal⟩ := laws.exists_sequentialEquilibrium
    (delivery_stakes parameter utility disqualifiedPayoff completes irrelevant below)
    (setup.offeredModel_decisionRecall omits) ((Menu).decisionRecall Initial horizon builder)
    (setup.offered_bounded omits).wellFoundedHistories bounded.wellFoundedHistories equilibrium
  refine ⟨onLedger, lottery, hidden, follows,
    (BehavioralAssessment.isSequentialEquilibrium_iff_truncated_of_bounded _ onLedger _
      bounded.wellFoundedHistories bounded _).mp optimal, ?_⟩
  rw [follows.eq_client]
  exact delivery_client_distribution parameter utility disqualifiedPayoff laws completes _ _ _

/-- **Sequential equilibria of a program in which players may omit actions are played with one
packet per event**, by clients of the strategies and with the decisions and beliefs of the program.
A player that omits an action leaves with its exit payoff, in the program and on the ledger. -/
theorem offered_onePacket_sequentialEquilibrium_preserved
    [Finite (setup.offeredProtocol true).History] (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility)
    (finite : setup.program.FiniteBindingTypes) (wellFormed : setup.WellFormed)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon builder delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon builder bound)
    (completes : CompletesPlay timeouts leaks Initial horizon builder)
    (meets : MeetsDeadlines timeouts delay bound) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {assessment : (setup.offeredModel true).BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (setup.offered_bounded true).wellFoundedHistories
      (programPayoff parameter utility disqualifiedPayoff)) :
    ∃ onLedger : (N).BehavioralAssessment,
      (∃ late unplanned, onLedger.strategy =
        (delivery (.exits independent finite wellFormed) timeouts leaks bounds horizon
          builder).client assessment.strategy late unplanned) ∧
      AssessmentFidelity (.exits independent finite wellFormed) timeouts leaks bounds horizon
        builder (Menu) assessment onLedger ∧
      onLedger.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon builder)
        (fun who site => onLedger.truncatedContinuationContext site
          (fun final => disqualificationBase setup timeouts parameter utility disqualifiedPayoff
            leaks
            final.state who) (2 * horizon + 1)) ∧
      ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).map
        (readoutDisqualification setup timeouts leaks bounds Initial horizon builder parameter
          utility
          disqualifiedPayoff) =
        ((setup.offeredModel true).runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
            (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  have laws := delivery_laws (O := .exits independent finite wellFormed) covers capacity opportunity
    inclusion completes meets
  obtain ⟨onLedger, _, _, follows, optimal, same⟩ := delivery_sequentialEquilibrium parameter
      utility
    disqualifiedPayoff laws completes (fun _ => irrelevant) nofun equilibrium
  obtain ⟨_, regular, -⟩ := equilibrium.2
  exact ⟨onLedger, ⟨_, _, follows.eq_client⟩, delivery_fidelity covers capacity laws follows
    fun who site => (regular 0).1 who site, optimal, same⟩

/-- **Sequential equilibria of a program are played with one packet per event**, by clients of the
strategies. -/
theorem intended_onePacket_sequentialEquilibrium_preserved [Finite setup.intendedProtocol.History]
    (wellFormed : setup.WellFormed)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon builder delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon builder bound)
    (completes : CompletesPlay timeouts leaks Initial horizon builder)
    (meets : MeetsDeadlines timeouts delay bound)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount) :
    ∃ onLedger : (N).BehavioralAssessment,
      OnePacketAssessmentFidelity setup timeouts leaks bounds horizon builder intended onLedger ∧
      onLedger.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon builder)
        (fun who site => onLedger.truncatedContinuationContext site
          (fun final => disqualificationBase setup timeouts parameter utility disqualifiedPayoff
            leaks
            final.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) ∧
      ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).map
        (readoutDisqualification setup timeouts leaks bounds Initial horizon builder parameter
          utility
          disqualifiedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  classical
  have laws := delivery_laws (O := .whole wellFormed) covers capacity opportunity inclusion
    completes meets
  have pays : programPayoff parameter utility disqualifiedPayoff =
      fun who (final : setup.intendedProtocol.History) => (setup.protocolReadout final.state).elim 0
        fun terminal => utility (setup.parameterOutcome parameter terminal) who :=
    funext fun who => funext fun final =>
      setup.intended_disqualificationReadoutUtility wellFormed parameter utility disqualifiedPayoff
        final who
  obtain ⟨onLedger, _, _, follows, optimal, same⟩ := delivery_sequentialEquilibrium parameter
      utility
    disqualifiedPayoff laws completes nofun (fun _ final over who => by
      obtain ⟨terminal, read⟩ := setup.exists_protocolReadout_of_terminal
        (CommitmentInterface.values setup.program) over
      exact (below final terminal read who).trans_eq ((congrFun (congrFun pays who) final).trans
        (congrArg (fun readout => readout.elim 0 fun terminal =>
          utility (setup.parameterOutcome parameter terminal) who) read)).symm)
    (by rw [pays]; exact equilibrium)
  obtain ⟨_, regular, -⟩ := equilibrium.2
  refine ⟨onLedger, delivery_whole_fidelity completes covers capacity wellFormed laws follows
      fun who site => (regular 0).1 who site, optimal, fun final member control current => ?_, same⟩
  have : Finite ((Menu).protocol Initial horizon builder).History :=
    (Menu).finite_history Initial horizon builder
  have bounded := (Menu).bounded Initial horizon builder
  rw [← (N).runBehavioralTerminalFrom_initHistory bounded.wellFoundedHistories _ bounded]
    at member
  obtain ⟨y, r, placed⟩ := laws.terminal_placed _ follows.plays follows.prompt delivery_start
    rfl member
  obtain ⟨_, _, _, stands⟩ := place_eq_some current placed
  exact stands.clear (O := .whole wellFormed) rfl

end Vegas
