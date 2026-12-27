module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Unaudited
public import Vegas.Game.Nash.OnPath
public import Vegas.Game.Nash.Unaudited

@[expose] public section

/-! # Fair play against unrestricted deviations without deposits -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw

open SourceProgram Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens OddsEvensLedger

local notation "rt" => OddsEvensLedger.timeouts
local notation "one" => OddsEvens.bounds.onePacketMenu rt leaks
local notation "wire" => OddsEvensLedger.builder
local notation "pay" => disqualificationBase setup rt (fun _ => ()) sourceUtility (fun _ => 0) leaks

private theorem coversBindings : OddsEvens.bounds.CoversBindingValues := by
  intro event
  have values := outputValues event
  cases eq : compiled.outputLayout event <;> first | trivial | simpa only [eq] using values

/-- The catalogue in the comparison proof is internal. The concrete ledger game
uses the original periodic builder, clock, population and observation rule. -/
def unauditedLedger : LedgerSetup Bool simpleExpr where
  setup := OddsEvens.setup
  duration := (rt).duration
  leaks := OddsEvensLedger.leaks
  bounds := { OddsEvens.bounds with candidateCount := 4 }
  values := by exact coversBindings
  initialValues := by
    intro state supported handle value found
    exact candidateValues_initial (setup := setup) inputValues state supported handle value found
  capacity := by decide
  horizon := OddsEvensLedger.horizon
  builder := wire
  delay := fun _ => 3
  bound := fun _ => 2
  timely := OddsEvensLedger.timely
  meets := specification.meets
  initialFinite := inferInstance
  leaksFinite := inferInstance
  schedulerFinite := specification.finiteNature.builder_finite

/-- The first-turn clients form an unaudited Nash equilibrium even against policies
with unbounded response support. The same profile has the exact fair joint law. -/
theorem fair_unaudited_nash :
    ∃ profile : Profile unauditedLedger.unrestrictedGame.sig,
      IsεNash unauditedLedger.unrestrictedGame (pay) 0 profile ∧
      (unauditedLedger.unrestrictedGame.play profile).map
        (fun final => (sourceReadout setup rt leaks final, pay final)) =
        uniformJointDistribution := by
  let admission := CommitmentInterface.values program
  let source := setup.intendedSourceProfile admission uniformAssessment.strategy
  let players := unauditedLedger.unrestrictedClients admission horizon source
  have sequential : setup.IntendedSequentialEquilibrium (fun _ => ()) sourceUtility
      uniformAssessment := uniformAssessment_equilibrium
  have root := sequential.isNash
  rw [isNash_iff_isεNash_zero] at root
  refine ⟨players, unauditedLedger.intended_unaudited_nash (fun _ => ()) sourceUtility
    wellFormed specification.exitBelow uniformAssessment.strategy horizon 0 root, ?_⟩
  let := specification.finiteNature
  obtain ⟨target, fidelity, _, _, law⟩ :=
    intended_onePacket_sequentialEquilibrium_preserved (timeouts := rt) (fun _ => ()) sourceUtility
      (fun _ => 0) wellFormed timely.opportunity timely.inclusion
      timely.completes specification.meets specification.exitBelow uniformAssessment
      uniformAssessment_equilibrium outputValues candidateCapacity
  have histories := fidelity.firstTurn_run specification horizon (2 * horizon + 1)
  have onLedger := unauditedLedger.admissible_ledger_run (one) players
    (onePacketMenu_admits_client coversBindings (candidateValues_initial (setup := setup)
      inputValues) candidateCapacity _ _)
  have mapped := congrArg (PMF.map (readoutDisqualification setup rt leaks OddsEvens.bounds
    initial horizon wire (fun _ => ()) sourceUtility (fun _ => 0))) histories
  let reference := firstTurnOnePacketProfile (timeouts := rt) (leaks := leaks)
    (bounds := OddsEvens.bounds) (horizon := horizon) (builder := wire)
    specification.bound horizon uniformAssessment.strategy
  have same : (fun who => (one).restrictPolicy initial horizon wire who (players who)) =
      reference := rfl
  have carried : ((one).run initial horizon wire reference).map
      (readoutDisqualification setup rt leaks OddsEvens.bounds initial horizon wire (fun _ => ())
        sourceUtility (fun _ => 0)) = uniformJointDistribution :=
    mapped.trans (law.trans uniform_source_joint_distribution)
  rw [← same] at carried
  rw [← onLedger, PMF.map_comp]
  exact carried

end Vegas.Examples.OddsEvensRaw
