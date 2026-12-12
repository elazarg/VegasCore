module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ClientImplementation
public import Vegas.Game.ObservedComponentEquilibrium

@[expose] public section

/-! # Strategic implementation across a shared initial signal -/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory.Protocol

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}

namespace SourceProgram.Setup

/-- With common evidence and deposits, the component compilations implement every intended
equilibrium in the global ledger game and have clean supported play. -/
theorem SharesInitialSignal.preservesImplementation {Signal : Type*}
    {signal : State L setup.context → Signal} (common : setup.SharesInitialSignal signal)
    (supported : ∀ key, key ∈ (setup.initialDistribution.map signal).support)
    (spec : ∀ key, ClientSpec (setup.conditionInitial signal key) timeouts leaks bounds horizon
      scheduler parameter utility excludedPayoff) (baseKey : Signal)
    (audit : ∀ key, (spec key).game.evidenceService = (spec baseKey).game.evidenceService)
    (deposits : ∀ key, (spec key).game.deposit = (spec baseKey).game.deposit) :
    let game : ClientGame setup timeouts leaks bounds horizon scheduler
      parameter utility excludedPayoff :=
      ⟨(spec baseKey).game.evidenceService, (spec baseKey).game.deposit⟩
    (setup.intendedImplementationProblem parameter utility excludedPayoff).Preserves
      game.implementationProblem (fun _ => game.Clean) := by
  intro game intended equilibrium
  let fibers := fun k => common.sourceFiber k (supported k)
  let reader := nativeInitialSignal (setup := setup) (timeouts := timeouts) (leaks := leaks) signal
  let assessment := compiledComponentAssessment signal supported fibers spec intended equilibrium
    baseKey reader common.native
  obtain ⟨sequential, law⟩ := compileComponent_sequentialEquilibrium signal supported fibers spec
    intended equilibrium baseKey reader common.native audit deposits
  have clean := compiledComponent_clean signal supported fibers spec intended equilibrium
    baseKey reader common.native audit
  have observation : (spec baseKey).game.observation = game.observation := by
    funext state
    simp only [ClientGame.observation, ClientGame.settlement,
      conditionInitial_exclusionBase, game]
    rfl
  have payoff : (spec baseKey).game.payoff = game.payoff := by
    funext who state
    simp only [ClientGame.payoff, conditionInitial_exclusionBase, game]
  refine ⟨assessment, clean, ?_, ?_⟩
  · rw [ClientGame.implementationProblem_law]
    simpa only [intendedImplementationProblem, observation] using law
  · simpa only [ClientGame.implementationProblem, InformationModel.sequentialProblem,
      payoff] using sequential

end SourceProgram.Setup

end Vegas
