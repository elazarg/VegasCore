module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.OwnPlay
public import Vegas.Game.OnePacket.Delivery.Fidelity
public import Vegas.Game.OnePacket.Delivery.Payoffs
public import GameTheory.Analysis.Compilation.Delivery.Implementation

@[expose] public section

/-! # Sequential equilibria of a program are played with one packet

The one-packet game delivers a program (`Vegas.delivery_laws`) for its stakes
(`Vegas.delivery_stakes`), and delivery preserves sequential equilibria
(`GameTheory.Protocol.InformationModel.Delivery.Laws.preserves`). So every
sequential equilibrium of a program is played by one of the one-packet game, with the same
decisions, beliefs, results and payoffs. This holds for both kinds of program.

* If players may omit actions, then a player that omits one leaves with its disqualification utility
  (`Vegas.offered_onePacket_sequentialEquilibrium_preserved`). An equilibrium in which players
  withhold is kept too. The private inputs have to be independent, and those of a player that has
  failed irrelevant for the payoffs of the others.
* If players may not omit actions, then the initial state may be drawn from any distribution, but
  the program has to pay at least the disqualification utility
  (`Vegas.abstract_onePacket_sequentialEquilibrium_preserved`). Then nobody is disqualified, and the
  packets and later results are kept too.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  [(application setup deadlines leaks).FiniteNature (initialDistribution setup) builder]
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (disqualifiedPayoff : Player → ℝ)

local notation "Initial" => initialDistribution setup
local notation "Menu" => bounds.onePacketMenu deadlines leaks
local notation "N" => onePacketModel setup deadlines leaks bounds
    (initialDistribution setup) horizon
  builder

/-- **Clients have the results and payoffs of the program**, with any filling. -/
theorem delivery_client_distribution [Finite (setup.offeredProtocol omits).History]
    (laws : (delivery O deadlines leaks bounds horizon builder).Laws)
    (completes : CompletesPlay deadlines leaks Initial horizon builder)
    (strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who)
    (late : (delivery O deadlines leaks bounds horizon builder).Key →
      PMF (Option (delivery O deadlines leaks bounds horizon builder).Way))
    (unplanned : (who : Player) → (N).BehavioralPolicy who) :
    ((N).runBehavioral ((delivery O deadlines leaks bounds horizon builder).client strategy late
        unplanned) (2 * horizon + 1)).map
      (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter
        utility disqualifiedPayoff) =
      ((setup.offeredModel omits).runBehavioral strategy (instructionCount setup.program + 1)).map
        (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  classical
  have : Finite ((Menu).protocol Initial horizon builder).History :=
    (Menu).finite_history Initial horizon builder
  have bounded := (Menu).bounded Initial horizon builder
  rw [← (N).runBehavioralTerminalFrom_initHistory bounded.wellFoundedHistories _ bounded,
    ← (setup.offeredModel omits).runBehavioralTerminalFrom_initHistory
      (setup.offered_bounded omits).wellFoundedHistories _ (setup.offered_bounded omits)]
  exact laws.terminal_map _ _ Delivery.client_plays
    (fun _ _ first => Delivery.timing_of_first first) delivery_start rfl
    fun placed over => Prod.ext (delivery_terminalConfig completes placed over)
      (funext fun who => delivery_pays parameter utility disqualifiedPayoff completes placed over)

/-- If the ledger delivers the program, then every sequential equilibrium of the program is played
on it. The strategies of the program are followed, and the results and payoffs are the same. -/
theorem delivery_sequentialEquilibrium [Finite (setup.offeredProtocol omits).History]
    (laws : (delivery O deadlines leaks bounds horizon builder).Laws)
    (completes : CompletesPlay deadlines leaks Initial horizon builder)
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
          (fun final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
            leaks
            final.state who) (2 * horizon + 1)) ∧
      ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).map
        (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter
          utility
          disqualifiedPayoff) =
        ((setup.offeredModel omits).runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
            (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  classical
  have : Finite ((Menu).protocol Initial horizon builder).History :=
    (Menu).finite_history Initial horizon builder
  have bounded := (Menu).bounded Initial horizon builder
  obtain ⟨onLedger, ⟨lottery, hidden, follows⟩, same, optimal⟩ := laws.preserves
    (delivery_stakes parameter utility disqualifiedPayoff completes irrelevant below)
    (setup.offeredModel_decisionRecall omits) ((Menu).decisionRecall Initial horizon builder)
    (setup.offered_bounded omits).wellFoundedHistories bounded.wellFoundedHistories
    (PMF.pure ∘ programConfigAndPayoffs setup parameter utility disqualifiedPayoff)
    (PMF.pure ∘ ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder
      parameter utility disqualifiedPayoff)
    (fun placed over => congrArg PMF.pure (Prod.ext (delivery_terminalConfig completes placed over)
      (funext fun who => delivery_pays parameter utility disqualifiedPayoff completes placed over)))
    assessment equilibrium
  refine ⟨onLedger, lottery, hidden, follows,
    (BehavioralAssessment.isSequentialEquilibrium_iff_truncated_of_bounded _ onLedger _
      bounded.wellFoundedHistories bounded _).mp optimal, ?_⟩
  rw [← (N).runBehavioralTerminalFrom_initHistory bounded.wellFoundedHistories _ bounded,
    ← (setup.offeredModel omits).runBehavioralTerminalFrom_initHistory
      (setup.offered_bounded omits).wellFoundedHistories _ (setup.offered_bounded omits)]
  exact same

/-- **Sequential equilibria of a program in which players may omit actions are played with one
packet per event**, by clients of the strategies and with the decisions and beliefs of the program.
A player that omits an action leaves with its disqualification utility, in the program and on the
ledger. -/
theorem offered_onePacket_sequentialEquilibrium_preserved
    [Finite setup.omissionProtocol.History] (independent : setup.IndependentInputs)
    (irrelevant : setup.FailedInputsIrrelevant parameter utility)
    (finite : setup.program.FiniteBindingTypes) (wellFormed : setup.WellFormed)
    {delay bound : setup.programOrderGraph.EventId → Nat}
    (reaction : ReactionBound deadlines leaks Initial horizon builder delay)
    (inclusion : InclusionBound deadlines leaks Initial horizon builder bound)
    (completes : CompletesPlay deadlines leaks Initial horizon builder)
    (meets : MeetsDeadlines deadlines delay bound) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount)
    {assessment : setup.omissionModel.BehavioralAssessment}
    (equilibrium : assessment.IsSequentialEquilibrium
      (setup.offeredModel_decisionRecall true).decisionInformationAntichain
      (setup.offered_bounded true).wellFoundedHistories
      (programPayoff parameter utility disqualifiedPayoff)) :
    ∃ onLedger : (N).BehavioralAssessment,
      (∃ late unplanned, onLedger.strategy =
        (delivery (.omissions independent finite wellFormed) deadlines leaks bounds horizon
          builder).client assessment.strategy late unplanned) ∧
      AssessmentFidelity (.omissions independent finite wellFormed) deadlines leaks bounds horizon
        builder (Menu) assessment onLedger ∧
      onLedger.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon builder)
        (fun who site => onLedger.truncatedContinuationContext site
          (fun final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
            leaks
            final.state who) (2 * horizon + 1)) ∧
      ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).map
        (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter
          utility
          disqualifiedPayoff) =
        (setup.omissionModel.runBehavioral assessment.strategy
          (instructionCount setup.program + 1)).map
            (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  have laws := delivery_laws (O := .omissions independent finite wellFormed) covers capacity
    reaction inclusion completes meets
  obtain ⟨onLedger, _, _, follows, optimal, same⟩ := delivery_sequentialEquilibrium parameter
      utility
    disqualifiedPayoff laws completes (fun _ => irrelevant) nofun equilibrium
  obtain ⟨_, regular, -⟩ := equilibrium.2
  exact ⟨onLedger, ⟨_, _, follows.eq_client⟩, delivery_fidelity covers capacity laws follows
    fun who site => (regular 0).1 who site, optimal, same⟩

/-- **Sequential equilibria of a program are played with one packet per event**, by clients of the
strategies. -/
theorem abstract_onePacket_sequentialEquilibrium_preserved [Finite setup.abstractProtocol.History]
    (wellFormed : setup.WellFormed)
    {delay bound : setup.programOrderGraph.EventId → Nat}
    (reaction : ReactionBound deadlines leaks Initial horizon builder delay)
    (inclusion : InclusionBound deadlines leaks Initial horizon builder bound)
    (completes : CompletesPlay deadlines leaks Initial horizon builder)
    (meets : MeetsDeadlines deadlines delay bound)
    (below : ∀ (final : setup.abstractProtocol.History) terminal,
      setup.terminalConfig? final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount) :
    ∃ onLedger : (N).BehavioralAssessment,
      OnePacketAssessmentFidelity setup deadlines leaks bounds horizon builder abstract onLedger ∧
      onLedger.IsSequentialEquilibriumFor
        ((Menu).decisionInformationAntichain Initial horizon builder)
        (fun who site => onLedger.truncatedContinuationContext site
          (fun final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
            leaks
            final.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).support,
        ∀ control, final.state = some control →
          control.execution.application.config.disqualified = ∅) ∧
      ((N).runBehavioral onLedger.strategy (2 * horizon + 1)).map
        (ledgerConfigAndPayoffs setup deadlines leaks bounds Initial horizon builder parameter
          utility
          disqualifiedPayoff) =
        (setup.abstractModel.runBehavioral abstract.strategy
          (instructionCount setup.program + 1)).map
          (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  classical
  have laws := delivery_laws (O := .whole wellFormed) covers capacity reaction inclusion
    completes meets
  have pays : programPayoff parameter utility disqualifiedPayoff =
      fun who (final : setup.abstractProtocol.History) => (setup.terminalConfig? final.state).elim 0
        fun terminal => utility (setup.parameterOutcome parameter terminal) who :=
    funext fun who => funext fun final =>
      setup.abstract_disqualificationConfigUtility wellFormed parameter utility disqualifiedPayoff
        final who
  obtain ⟨onLedger, _, _, follows, optimal, same⟩ := delivery_sequentialEquilibrium parameter
      utility
    disqualifiedPayoff laws completes nofun (fun _ final over who => by
      obtain ⟨terminal, read⟩ := setup.exists_terminalConfig_of_terminal
        (AdmissionRules.values setup.program) over
      exact (below final terminal read who).trans_eq ((congrFun (congrFun pays who) final).trans
        (congrArg (fun decoded => decoded.elim 0 fun terminal =>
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
