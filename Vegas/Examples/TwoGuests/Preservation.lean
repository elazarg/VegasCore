module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.TwoGuests.WellFormed
public import Vegas.Game.FixedExitNash
public import Vegas.Game.IntendedEquilibriumExistence
public import Vegas.Game.IntendedSourceProfile
public import Vegas.Game.PrefixClientCorrespondence
public import Vegas.Pending.ReadyRosterService

@[expose] public section

/-! # The compiled clients keep an equilibrium of the two-guest game -/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

instance : Finite (setup 3).intendedProtocol.History :=
  (setup 3).intended_finite_history (finiteBindingTypes 3)

/-- A player that defaults receives its exit transfer of zero, and nobody receives less. -/
theorem failures_unprofitable : (setup 3).FailuresUnprofitable (fun _ => ()) utility := by
  intro failing completing _ who defaulted _ _
  have exit : utility ((setup 3).parameterOutcome (fun _ => ()) failing) who = 0 :=
    (ite_eq_left defaulted).trans Int.cast_zero
  exact exit.trans_le (utility_bounds _ who).1

/-- The clients compiled from an intended profile, for a choice of dependencies. -/
abbrev clients (deps : (setup 3).dataflowGraph.Dependencies)
    (duration : (serviceGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph (setup 3) deps)))
    (bound : (serviceGraph (setup 3) deps).EventId → Nat)
    (intended : Profile (setup 3).intendedModel.behavioralSignature) :
    Player → (serviceApplication (setup 3) deps duration leaks).Policy :=
  turnPolicy (serviceTimeouts (setup 3) deps duration) leaks bound 0
    (firstTurnTiming (setup 3) 0 deps)
    (effectiveOpening (compilePrescribedProfile (setup 3).program deps
      ((setup 3).decodeBehavioralProfile (CommitmentInterface.forfeiture (setup 3).program)
        ((setup 3).intendedSourceProfile (CommitmentInterface.forfeiture (setup 3).program)
          intended))))

/-- The compiled clients of `intended` are a Nash equilibrium of the ledger for the money received,
nobody defaults when all of them play, and outcomes and payoffs have their intended law. -/
def Preserved (deps : (setup 3).dataflowGraph.Dependencies)
    (duration : (serviceGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph (setup 3) deps)))
    (horizon : Nat) (scheduler : (serviceApplication (setup 3) deps duration leaks).Scheduler)
    (bound : (serviceGraph (setup 3) deps).EventId → Nat)
    (intended : Profile (setup 3).intendedModel.behavioralSignature) : Prop :=
  let app := serviceApplication (setup 3) deps duration leaks
  let players := clients deps duration leaks bound intended
  let native := app.roundsFrom (serviceInitialDistribution (setup 3) deps) scheduler players horizon
  let payoff := (setup 3).graphConfigPayoff deps (fun _ => ()) utility
  IsεNash (serviceGame (setup 3) deps duration leaks scheduler horizon) payoff 0 players ∧
    (∀ final ∈ native.support, final.application.config.cut.Terminal ∧
      final.application.config.defaulted = ∅) ∧
    native.map (fun final =>
      (serviceRankedReadout (setup 3) deps duration leaks (app.finished final),
        payoff final.application.config)) =
      ((setup 3).intendedModel.runBehavioral intended
        (instructionCount (setup 3).program + 1)).map (fun final =>
          ((setup 3).protocolReadout final.state, fun who =>
            ((setup 3).protocolReadout final.state).elim 0 (fun state =>
              utility ((setup 3).parameterOutcome (fun _ => ()) state) who)))

theorem preserved_of_contract (deps : (setup 3).dataflowGraph.Dependencies)
    (relaxed : (serviceGraph (setup 3) deps).RevealRelaxedOrdered)
    (duration : (serviceGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph (setup 3) deps)))
    {horizon : Nat} {scheduler : (serviceApplication (setup 3) deps duration leaks).Scheduler}
    {delay bound : (serviceGraph (setup 3) deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts (setup 3) deps duration) leaks
      (serviceInitialDistribution (setup 3) deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts (setup 3) deps duration) delay bound)
    {intended : (setup 3).intendedModel.BehavioralAssessment}
    (equilibrium : (setup 3).IntendedSequentialEquilibrium (fun _ => ()) utility intended) :
    Preserved deps duration leaks horizon scheduler bound intended.strategy := by
  have nash := isNash_iff_isεNash_zero _ _ |>.mp equilibrium.isNash
  have agrees := (setup 3).intendedSourceProfile_extends
    (CommitmentInterface.forfeiture (setup 3).program) intended.strategy
  obtain ⟨clean, law⟩ := native_compileIntendedExtension_payoff_distribution (setup 3) deps
    duration leaks scheduler bound contract relaxed wellFormed timely (fun _ => ()) utility
    intended.strategy _ agrees 0
  have preserved := (native_compileIntendedExtension_isεNash_iff (setup 3) deps duration leaks
    scheduler bound contract relaxed wellFormed timely (fun _ => ()) utility intended.strategy _
    agrees (finiteBindingTypes 3) utility_bounded failures_unprofitable 0 0).mp nash
  exact ⟨preserved, fun final reached => ⟨(clean final reached).1, (clean final reached).2.1⟩, law⟩

/-- One builder for the source-order graph: it wakes the owner of the current event, includes
its packet and moves on. -/
def rosterBuilder (leaks : MessageNetwork.ObservationRule Player
      (WitnessedPacket (setup 3).informationGraph))
    (network : (NetworkPolicy (rosterTimeouts (setup 3).dataflowGraph)) leaks) :
    (serviceApplication (setup 3) (setup 3).informationDependencies
      (fun event => event.val + 1) leaks).Scheduler :=
  readyRosterScheduler (setup 3).dataflowGraph leaks (ownerRoster (setup 3).dataflowGraph) network

abbrev rosterHorizon :=
  (rosterPlan (setup 3).dataflowGraph (ownerRoster (setup 3).dataflowGraph)).length

theorem preserved_by_roster (leaks : MessageNetwork.ObservationRule Player
      (WitnessedPacket (setup 3).informationGraph))
    (network : (NetworkPolicy (rosterTimeouts (setup 3).dataflowGraph)) leaks)
    {intended : (setup 3).intendedModel.BehavioralAssessment}
    (equilibrium : (setup 3).IntendedSequentialEquilibrium (fun _ => ()) utility intended) :
    Preserved (setup 3).informationDependencies (fun event => event.val + 1) leaks rosterHorizon
      (rosterBuilder leaks network) (fun _ => 0) intended.strategy := by
  let inputs := (setup 3).initialDistribution.map (setup 3).eventInputs
  have initial : serviceInitialDistribution (setup 3) (setup 3).informationDependencies =
      rosterInitialDistribution (setup 3).dataflowGraph inputs :=
    serviceInitialDistribution_eq_inputs (setup 3)
  refine preserved_of_contract (setup 3).informationDependencies
    (toInformationGraph_barrierOrdered (setup 3).program).revealRelaxedOrdered _ leaks
    (delay := fun event => event.val) ?_ ?_ equilibrium
  · rw [initial]
    exact readyRoster_owner_contract (setup 3).dataflowGraph leaks inputs network
  · intro event _
    change event.val + 0 < event.val + 1
    omega

end Vegas.Examples.TwoGuests
