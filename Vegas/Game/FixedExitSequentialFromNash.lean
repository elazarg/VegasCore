module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.NashFromStoppedPlay
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
public import Vegas.Game.NativeExitContinuation
public import Vegas.Game.SourceDebtContinuation
public import Interaction.ReactiveOwnPlay

@[expose] public section

/-! # A Nash route to sequential equilibrium in the fixed-exit runtime

Before an irrevocable exit, compare the reference and candidate opponents on
histories exposed by unilateral deviations. The deviator's continuation value
after exit or irrevocable source debt is fixed. For the candidate assessment,
only its zero-mass decisions require separate local optimality checks.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Finite Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  (source : BehavioralProfile setup.program)
  (menu : (application setup timeouts leaks).ResponseMenu)
  (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)

local notation "Initial" => initialDistribution setup
local notation "model" => menu.information Initial horizon scheduler
local notation "protocol" => menu.protocol Initial horizon scheduler
local notation "fuel" => (2 * horizon + 1)

/-- Either the player's exclusion is public or its decoded source history
already owes an irrevocable failure. Both fix the base payoff under services
that complete the game. -/
def OwnExitDetermined (who : Player) (state : (application setup timeouts leaks).ProtocolState) :
    Prop :=
  (∃ control, state = some control ∧ who ∈ control.execution.application.config.defaulted) ∨
    DecodedState setup timeouts leaks source (ProtocolState.OwesFailure who setup.program) state

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (exit : Player → ℝ)

local notation "payoff" =>
  (fun history => exclusionBase setup timeouts parameter utility exit leaks
    (ExecutionProtocol.History.state history))

/-- Once own exit is determined, this player's continuation value is fixed
under any continuation profile. Other players' values can still change. -/
theorem expect_fixedExit_of_ownExitDetermined
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (certificate : (protocol).WellFoundedHistories)
    (who : Player) (profile : Profile (model).behavioralSignature)
    (history : (protocol).History)
    (determined : OwnExitDetermined (timeouts := timeouts) (leaks := leaks)
      source who history.state) :
    expect ((model).runBehavioralTerminalFrom certificate profile history) (payoff · who) =
      exit who := by
  rcases determined with ⟨control, current, defaulted⟩ | debt
  · exact (exclusionBase_expect_of_defaulted parameter utility exit menu Initial horizon
      scheduler certificate profile history control current who defaulted).2
  · exact (exclusionBase_expect_of_owesFailure parameter utility exit menu horizon scheduler
      completes certificate profile who history debt).2

variable [Finite (menu.protocol (initialDistribution setup) horizon scheduler).History]

local notation "ownExit" => OwnExitDetermined (timeouts := timeouts) (leaks := leaks) source
local notation "bounded" => menu.bounded Initial horizon scheduler

/-- Compare two fixed-exit continuations by matching the active laws before
own exit or a chosen checkpoint. Own exit closes automatically. Every other
supported checkpoint needs an inequality for the actual continuation profiles. -/
theorem fixedExit_expect_le_of_agreement_until
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (who : Player) (candidate reference : Profile (model).behavioralSignature)
    (checkpoint : (protocol).History → Prop)
    (agree : ∀ elapsed history,
      history ∈ ((model).runBehavioral reference elapsed).support →
      ¬ ownExit who history.state → ¬ checkpoint history → ¬ (protocol).terminal history.state →
      ∀ other, (protocol).active history.state other →
        reference other ((model).infoOf other history.trace) =
          candidate other ((model).infoOf other history.trace))
    (compare : ∀ history ∈ ((model).runBehavioralUntil (bounded).wellFoundedHistories reference
        (fun history => ownExit who history.state ∨ checkpoint history)
        (protocol).initHistory).support,
      checkpoint history → ¬ ownExit who history.state →
        expect ((model).runBehavioralTerminalFrom (bounded).wellFoundedHistories candidate history)
            (payoff · who) ≤
          expect ((model).runBehavioralTerminalFrom (bounded).wellFoundedHistories
            reference history) (payoff · who)) :
    expect ((model).runBehavioral candidate fuel) (payoff · who) ≤
      expect ((model).runBehavioral reference fuel) (payoff · who) := by
  let certificate := (bounded).wellFoundedHistories
  let stopped := fun history : (protocol).History => ownExit who history.state ∨ checkpoint history
  have same : (model).runBehavioralUntil certificate reference stopped (protocol).initHistory =
      (model).runBehavioralUntil certificate candidate stopped (protocol).initHistory := by
    apply (model).runBehavioralUntil_congr_on_active_support
    intro elapsed history visited running nonterminal
    exact agree elapsed history visited (fun exited => running (.inl exited))
      (fun reached => running (.inr reached)) nonterminal
  rw [← (model).runBehavioralTerminalFrom_initHistory certificate _ bounded,
    ← (model).runBehavioralTerminalFrom_initHistory certificate _ bounded]
  apply (model).expect_runBehavioralTerminalFrom_le_of_stopped_law certificate candidate
    reference stopped (payoff · who) _ same.symm
  intro history visited halt
  by_cases exited : ownExit who history.state
  · rw [expect_fixedExit_of_ownExitDetermined source menu horizon scheduler parameter utility exit
        completes certificate who candidate history exited,
      expect_fixedExit_of_ownExitDetermined source menu horizon scheduler parameter utility exit
        completes certificate who reference history exited]
  · exact compare history visited (halt.resolve_left exited) exited

variable [∀ who, DecidableEq
  ((menu.information (initialDistribution setup) horizon scheduler).InfoState who)]

/-- A candidate fixed-exit assessment is a sequential equilibrium if its
root incentives can be checked against a reference Nash profile before the
deviator's irrevocable exit, and its consistent off-path beliefs justify the
remaining one-shot choices. The agreement ranges over unilateral reference
play, including histories of zero mass under the reference profile itself. -/
theorem fixedExit_sequentialEquilibrium_of_reference
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (reference : Profile (model).behavioralSignature)
    (assessment : (model).BehavioralAssessment)
    (referenceNash : IsNash ((model).toBehavioralGameForm fuel) (euPreference payoff) reference)
    (honest : ∀ who, expect ((model).runBehavioral reference fuel) (payoff · who) =
      expect ((model).runBehavioral assessment.strategy fuel) (payoff · who))
    (agree : ∀ who (replacement : (model).BehavioralPolicy who) elapsed history,
      history ∈ ((model).runBehavioral (Profile.update reference who replacement)
        elapsed).support →
      ¬ OwnExitDetermined (timeouts := timeouts) (leaks := leaks) source who history.state →
      ¬ (protocol).terminal history.state →
      ∀ other, other ≠ who → (protocol).active history.state other →
        reference other ((model).infoOf other history.trace) =
          assessment.strategy other ((model).infoOf other history.trace))
    (consistent : assessment.IsSequentiallyConsistent
      (menu.decisionRecall Initial horizon scheduler).decisionInformationAntichain)
    (unreached : ∀ who (site : (model).InformationSite who),
      (model).informationMass assessment.strategy who site = 0 →
      ∀ choice : (model).Choice who site.1,
        (assessment.truncatedContinuationContext site (payoff · who) fuel).value
            ((assessment.strategy who).withLaw site.1 (PMF.pure choice)) ≤
          (assessment.truncatedContinuationContext site (payoff · who) fuel).value
            (assessment.strategy who)) :
    assessment.IsSequentialEquilibriumFor
      (menu.decisionRecall Initial horizon scheduler).decisionInformationAntichain
      (fun who site => assessment.truncatedContinuationContext site (payoff · who) fuel) := by
  refine assessment.isSequentialEquilibriumFor_of_nash_comparisons model
    (menu.decisionRecall Initial horizon scheduler) bounded payoff
    (referenceGame := (model).toBehavioralGameForm fuel) reference payoff referenceNash
    (fun who => (honest who).le) ?_ consistent unreached
  intro who replacement
  refine ⟨replacement, ?_⟩
  let original := Profile.update (sig := (model).behavioralSignature) reference who replacement
  let deviating := Profile.update (sig := (model).behavioralSignature)
    assessment.strategy who replacement
  apply fixedExit_expect_le_of_agreement_until source menu horizon scheduler parameter utility exit
    completes who deviating original (fun _ => False)
  · intro elapsed history visited running _ nonterminal other active
    by_cases same : other = who
    · subst other
      simp only [original, deviating, Profile.update_same]
    · simp only [original, deviating, Profile.update_of_ne _ _ same]
      exact agree who replacement elapsed history visited running nonterminal other same active
  · intro _ _ impossible
    exact impossible.elim

end Vegas
