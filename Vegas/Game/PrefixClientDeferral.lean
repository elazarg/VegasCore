module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.PrefixClientCorrespondence
public import Vegas.Game.ServiceTimingCoupling

@[expose] public section

/-! # Deferral of source-prefix clients on the concurrent ledger -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (deps : setup.dataflowGraph.Dependencies)
  (duration : (serviceGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
  {horizon turns : Nat} (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
  (bound : (serviceGraph setup deps).EventId → Nat)
  {delay : (serviceGraph setup deps).EventId → Nat}
  (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
    (serviceInitialDistribution setup deps) horizon scheduler delay bound)
  (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered)
  (wellFormed : setup.WellFormed) [Finite Player]
  (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (intended : Profile setup.intendedModel.behavioralSignature)
  (target : Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
  (agrees : (setup.intendedRestriction
    (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
  (timing : TurnTiming (serviceGraph setup deps) turns)

/-- The effective-opening clients of a source profile, deferring as `timing` prescribes. -/
abbrev deferringClients (source : Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature) :
    Player → (serviceApplication setup deps duration leaks).Policy :=
  turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
    (effectiveOpening (compilePrescribedProfile setup.program deps
      (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) source)))

include relaxed wellFormed contract timely agrees in
/-- Deferring clients keep the intended joint law of the ranked readout and declared payoffs
within the deferral error. No payoff condition is needed. -/
theorem native_compileIntendedExtension_payoff_withinTV :
    PMF.WithinTV timing.deferralError
      (((serviceApplication setup deps duration leaks).roundsFrom
        (serviceInitialDistribution setup deps) scheduler
          (deferringClients setup deps duration leaks bound timing target) horizon).map fun final =>
            (serviceRankedReadout setup deps duration leaks
              ((serviceApplication setup deps duration leaks).finished final),
              setup.graphConfigPayoff deps parameter utility final.application.config))
      (setup.intendedReadoutPayoffLaw parameter utility intended) := by
  have close := turnPolicy_roundsFrom_bind_within (serviceInitialDistribution setup deps) scheduler
    horizon bound timing (effectiveOpening (compilePrescribedProfile setup.program deps
      (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) target)))
        PMF.pure
  simp only [PMF.bind_pure] at close
  rw [← (native_compileIntendedExtension_payoff_distribution setup deps duration leaks scheduler
    bound contract relaxed wellFormed timely parameter utility intended target agrees turns).2]
  exact close.map _

variable (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
  (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)
  (low : Player → ℝ) (width : ℝ)
  (within : ∀ who config, setup.graphConfigPayoff deps parameter utility config who ∈
    Set.Icc (low who) (low who + width))

include relaxed wellFormed contract timely agrees finite bounded within in
/-- **Nash correspondence with deferral.** When each player's native payoffs lie in an interval
of the given width, the intended profile and its deferring clients have the same Nash error, in
both directions, up to twice the deferral error times the width. -/
theorem native_compileIntendedExtension_isεNash_approximate
    (unprofitable : setup.FailuresUnprofitable parameter utility) (ε : ℝ) :
    let error := timing.deferralError
    let clients := deferringClients setup deps duration leaks bound timing target
    let game := serviceGame setup deps duration leaks scheduler horizon
    let payoff := setup.graphConfigPayoff deps parameter utility
    let intendedNash := IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who))
    (intendedNash ε intended → IsεNash game payoff (ε + (error + error) * width) clients) ∧
      (IsεNash game payoff ε clients → intendedNash (ε + (error + error) * width) intended) := by
  intro error clients game payoff intendedNash
  let first := prefixClients setup deps duration leaks bound turns target
  let reference := effectiveOpening (compilePrescribedProfile setup.program deps
    (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) target))
  have correspondence := native_compileIntendedExtension_isεNash_iff setup deps duration leaks
    scheduler bound contract relaxed wellFormed timely parameter utility intended target agrees
    finite bounded unprofitable turns
  have honest := turnPolicy_roundsFrom_bind_within (serviceInitialDistribution setup deps) scheduler
    horizon bound timing reference PMF.pure
  have changed := fun who (replacement : (serviceApplication setup deps duration leaks).Policy) =>
    turnPolicy_update_roundsFrom_bind_within (serviceInitialDistribution setup deps) scheduler
      horizon bound timing reference who replacement PMF.pure
  simp only [PMF.bind_pure] at honest changed
  constructor
  · intro equilibrium
    apply GameForm.isεNash_of_readout_withinTV (form := game) (target := game)
      (profile := first) id id payoff low width error error within
      ((correspondence ε).mp equilibrium)
    · simp only [PMF.map_id]
      exact honest.map (fun e => e.application.config)
    · intro who replacement
      refine ⟨replacement, ?_⟩
      simp only [PMF.map_id]
      exact (changed who replacement).map (fun e => e.application.config)
  · intro equilibrium
    apply (correspondence _).mpr
    apply GameForm.isεNash_of_readout_withinTV (form := game) (target := game)
      (profile := clients) id id payoff low width error error within equilibrium
    · simp only [PMF.map_id]
      exact (honest.map (fun e => e.application.config)).symm
    · intro who replacement
      refine ⟨replacement, ?_⟩
      simp only [PMF.map_id]
      exact ((changed who replacement).map (fun e => e.application.config)).symm

omit bounded within in
include relaxed wellFormed contract timely agrees finite in
/-- With a forfeit covering the utility spread, deferring clients approximate the intended joint
readout and payoff law, and the Nash error grows by at most twice the deferral error times the
payoff width. -/
theorem native_compileIntendedExtension_approximates (forfeit : ℝ)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit)
    (within : ∀ who config,
      setup.graphForfeitConfigPayoff deps parameter utility forfeit config who ∈
        Set.Icc (low who) (low who + width)) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended) :
    (nativeNashProblem setup deps parameter (forfeitUtility setup.program forfeit utility) duration
      leaks scheduler horizon
        (ε + (timing.deferralError + timing.deferralError) * width)).Approximates
        (setup.intendedReadoutPayoffLaw parameter utility intended)
        (fun candidate => candidate = deferringClients setup deps duration leaks bound timing
          target)
        timing.deferralError := by
  have same := setup.forfeitUtility_of_intended_readout wellFormed parameter utility forfeit
  refine ⟨_, rfl, ?_, (native_compileIntendedExtension_isεNash_approximate setup deps duration leaks
    scheduler bound contract relaxed wellFormed timely parameter _ intended target agrees timing
    finite (setup.forfeitUtility_bounded range) low width within
    (setup.failuresUnprofitable_of_forfeit parameter range) ε).1 (same ▸ equilibrium)⟩
  have close := native_compileIntendedExtension_payoff_withinTV setup deps duration leaks scheduler
    bound contract relaxed wellFormed timely parameter
    (forfeitUtility setup.program forfeit utility) intended target agrees timing
  exact intendedReadoutPayoffLaw_forfeit setup wellFormed parameter utility intended forfeit ▸ close

end Vegas
