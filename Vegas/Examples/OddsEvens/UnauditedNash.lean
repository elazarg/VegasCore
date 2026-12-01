module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Unaudited
public import Vegas.Game.FirstTurnOnPath
public import Vegas.Game.UnauditedIntendedNash

@[expose] public section

/-! # Fair play against unrestricted deviations without deposits -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw

open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "one" => OddsEvens.bounds.onePacketMenu rt leaks
local notation "wire" => OddsEvensService.scheduler
local notation "pay" => exclusionBase setup rt (fun _ => ()) sourceUtility (fun _ => 0) leaks

private theorem coversBindings : OddsEvens.bounds.CoversBindingValues := by
  intro event
  have values := outputValues event
  cases eq : compiled.outputLayout event <;> first | trivial | simpa only [eq] using values

/-- The catalogue in the comparison proof is internal. The concrete physical game
uses the original periodic scheduler, clock, population and observation rule. -/
def physicalService : AsyncServiceSpec Bool simpleExpr where
  setup := OddsEvens.setup
  duration := (rt).duration
  leaks := OddsEvensService.leaks
  bounds := { OddsEvens.bounds with candidateCount := 4 }
  values := by exact coversBindings
  initialValues := by
    intro state supported handle value found
    exact candidateValues_initial (setup := setup) inputValues state supported handle value found
  capacity := by decide
  horizon := OddsEvensService.horizon
  scheduler := wire
  delay := fun _ => 3
  bound := fun _ => 2
  contract := OddsEvensService.contract
  timely := specification.timely
  initialFinite := inferInstance
  leaksFinite := inferInstance
  schedulerFinite := specification.finiteNature.scheduler_finite

/-- The first-turn clients form an unaudited Nash equilibrium even against policies
with unbounded response support. The same profile has the exact fair joint law. -/
theorem fair_unaudited_physical_nash :
    ∃ profile : Profile physicalService.physicalGame.sig,
      IsεNash physicalService.physicalGame (pay) 0 profile ∧
      (physicalService.physicalGame.play profile).map
        (fun final => (sourceReadout setup rt leaks final, pay final)) =
        uniformJointDistribution := by
  let admission := CommitmentInterface.values program
  let source := setup.intendedSourceProfile admission uniformAssessment.strategy
  let players := physicalService.physicalClients admission horizon source
  have sequential : setup.IntendedSequentialEquilibrium (fun _ => ()) sourceUtility
      uniformAssessment := uniformAssessment_equilibrium
  have root := sequential.isNash
  rw [isNash_iff_isεNash_zero] at root
  refine ⟨players, physicalService.intended_unaudited_physicalNash (fun _ => ()) sourceUtility
    wellFormed specification.exitBelow uniformAssessment.strategy horizon 0 root, ?_⟩
  let := specification.finiteNature
  obtain ⟨target, fidelity, _, _, law⟩ :=
    intended_onePacket_sequentialEquilibrium_preserved (timeouts := rt) (fun _ => ()) sourceUtility
      (fun _ => 0) wellFormed specification.prior contract.opportunity contract.inclusion
      contract.completes specification.timely specification.exitBelow uniformAssessment
      uniformAssessment_equilibrium outputValues inputValues candidateCapacity
  have histories := fidelity.firstTurn_run specification horizon (2 * horizon + 1)
  have physical := physicalService.admissible_physical_run (one) players
    (onePacketMenu_admits_client coversBindings (candidateValues_initial (setup := setup)
      inputValues) candidateCapacity _ _)
  have mapped := congrArg (PMF.map (readoutExclusion setup rt leaks OddsEvens.bounds
    initial horizon wire (fun _ => ()) sourceUtility (fun _ => 0))) histories
  let reference := firstTurnOnePacketProfile (timeouts := rt) (leaks := leaks)
    (bounds := OddsEvens.bounds) (horizon := horizon) (scheduler := wire)
    specification.bound horizon uniformAssessment.strategy
  have same : (fun who => (one).restrictPolicy initial horizon wire who (players who)) =
      reference := rfl
  have carried : ((one).run initial horizon wire reference).map
      (readoutExclusion setup rt leaks OddsEvens.bounds initial horizon wire (fun _ => ())
        sourceUtility (fun _ => 0)) = uniformJointDistribution :=
    mapped.trans (law.trans uniform_source_joint_distribution)
  rw [← same] at carried
  rw [← physical, PMF.map_comp]
  exact carried

end Vegas.Examples.OddsEvensRaw
