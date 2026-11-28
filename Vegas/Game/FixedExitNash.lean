module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license. -/

public import Vegas.Game.AsyncServiceRawNash
public import Vegas.Game.IntendedNash
public import Vegas.Game.OnePacketExclusionPayoff
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # First-turn Nash preservation with the fixed-exit payoff

The first-turn Nash correspondence accepts the source exclusion utility.
A complete ledger readout preserves the default record, so this utility
coincides with the native fixed-exit payoff on terminal play.
-/

noncomputable section

namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (service : AsyncServiceSpec Player L)
  {Parameter : Type} (parameter : State L service.setup.context → Parameter)
  (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)
  (exit : Player → ℝ)

local notation "time" => (EventTimeouts.mk service.duration)
local notation "initial" => initialDistribution service.setup
local notation "model" => service.rawMenu.information initial service.horizon service.scheduler
local notation "admission" => CommitmentInterface.values service.setup.program
local notation "base" => exclusionBase service.setup time parameter utility exit service.leaks

/-- The intended Nash equilibrium supplies a first-turn raw reference profile
for the fixed-exit base payoff. The comparison covers every legal unilateral
policy of the bounded raw menu. -/
theorem intended_firstTurn_fixedExit_isεNash
    (wellFormed : service.setup.WellFormed)
    (below : ∀ (final : service.setup.intendedProtocol.History) terminal,
      service.setup.protocolReadout final.state = some terminal →
        ∀ who, exit who ≤ utility (service.setup.parameterOutcome parameter terminal) who)
    (intended : Profile service.setup.intendedModel.behavioralSignature)
    (source : Profile (service.sourceModel admission).behavioralSignature)
    (agrees : (service.setup.intendedRestriction admission).ExtendsProfile intended source)
    (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (service.setup.intendedModel.toBehavioralGameForm
      (instructionCount service.setup.program + 1))
      (fun final who => (service.setup.protocolReadout final.state).elim 0
        (fun state => utility (service.setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash (service.gameForm service.rawMenu) (fun final who => base final.state who) ε
      (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source) := by
  let excluded := exclusionUtility service.setup.program exit utility
  have sourceNash := (service.setup.intended_isεNash_preserved admission
    (sourceService_finiteBindingTypes service.setup service.bounds service.values)
    wellFormed parameter utility exit below intended source agrees ε equilibrium).1
  let sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies)) :=
    fun _ => PMF.pure []
  have authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual := by
    intro actual observed supported
    have empty : observed = [] := (PMF.mem_support_pure_iff _ _).mp supported
    subst observed
    exact List.nil_subset _
  have native := (service.isεNash_firstTurnClientProfile_iff admission parameter excluded sample
    authentic (fun _ => 0) (fun _ => le_rfl) turns ε source).2 sourceNash
  simp only [TerminalAudit.utility, mul_zero, sub_zero] at native
  have matching (policies : Profile (model).behavioralSignature)
      (final : (service.rawMenu.protocol initial service.horizon service.scheduler).History)
      (reached : final ∈ ((service.gameForm service.rawMenu).play policies).support)
      (who : Player) :
      base final.state who =
        serviceBaseUtility service.setup service.setup.informationDependencies service.duration
          service.leaks (fun result => excluded (service.setup.parameterOutcome parameter result))
            final.state who := by
    have bounded := service.rawMenu.bounded initial service.horizon service.scheduler
    have ended := (model).runBehavioralFrom_terminal_of_bound policies bounded _ final reached
    cases current : final.state with
    | none => rfl
    | some control =>
        have trace := service.rawMenu.toRawTrace initial service.horizon service.scheduler
          final.trace
        rw [current] at trace ended
        obtain ⟨result, read⟩ := serviceSourceReadout_exists_of_terminal service.setup
          service.setup.informationDependencies service.duration service.leaks control
          (service.completes control trace ended)
        exact exclusionBase_eq_readout_of_readout service.setup time parameter utility exit
          service.leaks _ result read who
  have : Finite (service.gameForm service.rawMenu).sig.Outcome :=
    service.rawMenu.finite_history initial service.horizon service.scheduler
  exact native.of_utility_le_on_support
    (fun who final reached => matching _ final reached who)
    (fun who _ final reached => (matching _ final reached who).le)
    (fun _ _ => hasExpectation_of_payoffIntegrable (payoffIntegrable_of_finite _ _))

end Vegas.AsyncServiceSpec
