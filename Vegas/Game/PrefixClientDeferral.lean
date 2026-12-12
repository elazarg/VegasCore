module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.PrefixClientNash
public import Vegas.Game.ServiceTimingCoupling
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Deferral of source-prefix clients on the concurrent ledger -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- With per-event randomized deferral, the concurrent ledger approximates the intended
joint readout and payoff law. If each player's native payoffs lie in an interval of width
`width`, the Nash error grows by at most twice that width times the deferral error. -/
theorem native_compileIntendedExtension_approximates
    (setup : Setup (Player := Player) (L := L)) [Finite Player]
    (deps : setup.dataflowGraph.Dependencies)
    (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target)
    (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    {horizon turns : Nat}
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat)
    {delay : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)
    (timing : TurnTiming setup turns deps) (low : Player → ℝ) (width : ℝ)
    (bounded : ∀ who config,
      setup.graphForfeitConfigPayoff deps parameter utility forfeit config who ∈
        Set.Icc (low who) (low who + width)) :
    let source := setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
      target
    let reference := effectiveOpening (compilePrescribedProfile setup.program deps source)
    let clients := turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
      reference
    let error := timing.deferralError
    (nativeForfeitNashProblem setup deps parameter utility forfeit duration leaks scheduler horizon
      (ε + (error + error) * width)).Approximates
        (setup.intendedReadoutPayoffLaw parameter utility intended)
        (fun candidate => candidate = clients) error := by
  intro source reference clients error
  let initial := serviceInitialDistribution setup deps
  let first := turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
    (firstTurnTiming setup turns deps) reference
  let game := serviceGame setup deps duration leaks scheduler horizon
  let pay := setup.graphForfeitConfigPayoff deps parameter utility forfeit
  obtain ⟨_, ⟨rfl, _⟩, exactLaw, nash⟩ :=
    native_compileIntendedExtension_implements (turns := turns) setup deps relaxed finite
      wellFormed parameter utility forfeit range intended target agrees ε equilibrium duration leaks
      scheduler bound contract timely
  have honest := turnPolicy_roundsFrom_bind_within initial scheduler horizon bound timing
    reference PMF.pure
  simp only [PMF.bind_pure] at honest
  refine ⟨clients, rfl, ?_, ?_⟩
  · rw [← exactLaw]
    simpa only [nativeForfeitNashProblem] using honest.map
      (fun final => (serviceRankedReadout setup deps duration leaks
        ((serviceApplication setup deps duration leaks).finished final),
        pay final.application.config))
  · change IsεNash game pay (ε + (error + error) * width) clients
    apply GameForm.isεNash_of_readout_withinTV (form := game) (target := game)
      (profile := first) id id pay low width error error bounded nash
    · simp only [PMF.map_id]
      exact honest.map (fun e => e.application.config)
    · intro who replacement
      refine ⟨replacement, ?_⟩
      have changed := turnPolicy_update_roundsFrom_bind_within initial scheduler horizon bound
        timing reference who replacement PMF.pure
      simp only [PMF.bind_pure] at changed
      simp only [PMF.map_id]
      exact changed.map (fun e => e.application.config)

end Vegas
