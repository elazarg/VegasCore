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
  [∀ who, DecidableEq ((menu.information (initialDistribution setup) horizon scheduler).InfoState
    who)]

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
  let bounded := menu.bounded Initial horizon scheduler
  let certificate := bounded.wellFoundedHistories
  let stopped := fun who (history : (protocol).History) =>
    OwnExitDetermined (timeouts := timeouts) (leaks := leaks) source who history.state
  have settled (who : Player) (profile : Profile (model).behavioralSignature)
      (history : (protocol).History) (determined : stopped who history) :
      expect ((model).runBehavioralTerminalFrom certificate profile history) (payoff · who) =
      exit who :=
    expect_fixedExit_of_ownExitDetermined source menu horizon scheduler parameter utility exit
      completes certificate who profile history determined
  refine assessment.isSequentialEquilibriumFor_of_nash_comparisons model
    (menu.decisionRecall Initial horizon scheduler) bounded payoff
    (referenceGame := (model).toBehavioralGameForm fuel) reference payoff referenceNash
    (fun who => (honest who).le) ?_ consistent unreached
  intro who replacement
  refine ⟨replacement, ?_⟩
  let original := Profile.update (sig := (model).behavioralSignature) reference who replacement
  let deviating := Profile.update (sig := (model).behavioralSignature)
    assessment.strategy who replacement
  have same : (model).runBehavioralUntil certificate original (stopped who)
      (protocol).initHistory =
    (model).runBehavioralUntil certificate deviating (stopped who) (protocol).initHistory := by
    apply (model).runBehavioralUntil_congr_on_support
    intro elapsed history visited running nonterminal
    have joint := (model).behavioralJoint_congr history.trace nonterminal
      (first := original) (second := deviating) (by
        intro other
        by_cases same : other = who
        · subst other
          simp only [original, deviating, Profile.update_same]
        · simp only [original, deviating, Profile.update_of_ne _ _ same]
          by_cases active : (protocol).active history.state other
          · exact agree who replacement elapsed history visited running nonterminal
              other same active
          · let _ := (model).subsingleton_choice_of_not_active history.trace active
            let decision := supportPoint (reference other ((model).infoOf other history.trace))
            exact (eq_pure_of_subsingleton _ decision).trans
              (eq_pure_of_subsingleton _ decision).symm)
    rw [(model).runBehavioralFrom_succ_of_not_terminal _ 0 nonterminal,
      (model).runBehavioralFrom_succ_of_not_terminal _ 0 nonterminal, joint]
    rfl
  change expect ((model).runBehavioral deviating fuel) (payoff · who) ≤
    expect ((model).runBehavioral original fuel) (payoff · who)
  rw [← (model).runBehavioralTerminalFrom_initHistory certificate _ bounded,
    ← (model).runBehavioralTerminalFrom_initHistory certificate _ bounded]
  exact ((model).expect_runBehavioralTerminalFrom_eq_of_stopped_law certificate original
    deviating (stopped who) (payoff · who) _ same (fun history halt =>
      (settled who original history halt).trans (settled who deviating history halt).symm)).ge

end Vegas
