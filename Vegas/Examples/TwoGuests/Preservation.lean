module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.TwoGuests.WellFormed
public import Vegas.Game.Nash.FixedExit
public import Vegas.Game.Program.EquilibriumExistence
public import Vegas.Game.Program.IntendedProfile
public import Vegas.Game.Concurrent.Correspondence
public import Vegas.Ledger.Roster.Ready

@[expose] public section

/-! # The compiled clients keep an equilibrium of the two-guest game -/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

instance : Finite (setup 3).intendedProtocol.History :=
  (setup 3).intended_finite_history (finiteBindingTypes 3)

/-- A player that is disqualified receives its exit transfer of zero, and nobody receives less. -/
theorem failures_unprofitable : (setup 3).FailuresUnprofitable (fun _ => ()) utility := by
  intro failing completing _ who disqualified _ _
  have exit : utility ((setup 3).parameterOutcome (fun _ => ()) failing) who = 0 :=
    (ite_eq_left disqualified).trans Int.cast_zero
  exact exit.trans_le (utility_bounds _ who).1

/-- The clients compiled from an intended profile, for a choice of dependencies. -/
abbrev clients (deps : (setup 3).dataflowGraph.Dependencies)
    (duration : (compiledGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph (setup 3) deps)))
    (bound : (compiledGraph (setup 3) deps).EventId → Nat)
    (intended : Profile (setup 3).intendedModel.behavioralSignature) :
    Player → (ledgerApplication (setup 3) deps duration leaks).Policy :=
  turnPolicy (ledgerTimeouts (setup 3) deps duration) leaks bound 0
    firstTurnTiming
    (effectiveOpening (compilePrescribedProfile (setup 3).program deps
      ((setup 3).decodeBehavioralProfile (CommitmentInterface.forfeiture (setup 3).program)
        ((setup 3).intendedSourceProfile (CommitmentInterface.forfeiture (setup 3).program)
          intended))))

/-- The compiled clients of `intended` are a Nash equilibrium of the ledger for the money received,
nobody is disqualified when all of them play, and outcomes and payoffs have their intended law. -/
def Preserved (deps : (setup 3).dataflowGraph.Dependencies)
    (duration : (compiledGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph (setup 3) deps)))
    (horizon : Nat) (builder : (ledgerApplication (setup 3) deps duration leaks).Builder)
    (bound : (compiledGraph (setup 3) deps).EventId → Nat)
    (intended : Profile (setup 3).intendedModel.behavioralSignature) : Prop :=
  let app := ledgerApplication (setup 3) deps duration leaks
  let players := clients deps duration leaks bound intended
  let onLedger := app.roundsFrom (ledgerInitialDistribution (setup 3) deps) builder players
      horizon
  let payoff := (setup 3).graphConfigPayoff deps (fun _ => ()) utility
  IsεNash (ledgerGame (setup 3) deps duration leaks builder horizon) payoff 0 players ∧
    (∀ final ∈ onLedger.support, final.application.config.cut.Terminal ∧
      final.application.config.disqualified = ∅) ∧
    onLedger.map (fun final =>
      (rankedReadout (setup 3) deps duration leaks (app.finished final),
        payoff final.application.config)) =
      ((setup 3).intendedModel.runBehavioral intended
        (instructionCount (setup 3).program + 1)).map (fun final =>
          ((setup 3).protocolReadout final.state, fun who =>
            ((setup 3).protocolReadout final.state).elim 0 (fun state =>
              utility ((setup 3).parameterOutcome (fun _ => ()) state) who)))

theorem preserved_of_timely (deps : (setup 3).dataflowGraph.Dependencies)
    (relaxed : (compiledGraph (setup 3) deps).RevealRelaxedOrdered)
    (duration : (compiledGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph (setup 3) deps)))
    {horizon : Nat} {builder : (ledgerApplication (setup 3) deps duration leaks).Builder}
    {delay bound : (compiledGraph (setup 3) deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts (setup 3) deps duration) leaks
      (ledgerInitialDistribution (setup 3) deps) horizon builder delay bound)
    (meets : MeetsDeadlines (ledgerTimeouts (setup 3) deps duration) delay bound)
    {intended : (setup 3).intendedModel.BehavioralAssessment}
    (equilibrium : (setup 3).IntendedSequentialEquilibrium (fun _ => ()) utility intended) :
    Preserved deps duration leaks horizon builder bound intended.strategy := by
  have nash := isNash_iff_isεNash_zero _ _ |>.mp equilibrium.isNash
  have agrees := (setup 3).intendedSourceProfile_extends
    (CommitmentInterface.forfeiture (setup 3).program) intended.strategy
  obtain ⟨clean, law⟩ := ledger_compileIntendedExtension_payoff_distribution (setup 3) deps
    duration leaks builder bound timely relaxed wellFormed meets (fun _ => ()) utility
    intended.strategy _ agrees 0
  have preserved := (ledger_compileIntendedExtension_isεNash_iff (setup 3) deps duration leaks
    builder bound timely relaxed wellFormed meets (fun _ => ()) utility intended.strategy _
    agrees (finiteBindingTypes 3) utility_bounded failures_unprofitable 0 0).mp nash
  exact ⟨preserved, fun final reached => ⟨(clean final reached).1, (clean final reached).2.1⟩, law⟩

/-- One builder for the source-order graph: it wakes the owner of the current event, includes
its packet and moves on. -/
def rosterBuilder (leaks : MessageNetwork.ObservationRule Player
      (WitnessedPacket (setup 3).informationGraph))
    (network : (NetworkPolicy (rosterTimeouts (setup 3).dataflowGraph)) leaks) :
    (ledgerApplication (setup 3) (setup 3).informationDependencies
      (fun event => event.val + 1) leaks).Builder :=
  readyRosterBuilder (setup 3).dataflowGraph leaks (ownerRoster (setup 3).dataflowGraph) network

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
  refine preserved_of_timely (setup 3).informationDependencies
    (toInformationGraph_barrierOrdered (setup 3).program).revealRelaxedOrdered _ leaks
    (delay := fun event => event.val) ?_ ?_ equilibrium
  · exact readyRoster_owner_timely (setup 3).dataflowGraph leaks inputs network
  · intro event _
    change event.val + 0 < event.val + 1
    omega

end Vegas.Examples.TwoGuests
