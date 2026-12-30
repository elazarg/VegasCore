module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.TwoGuests.WellFormed
public import Vegas.Game.Nash.DisqualificationUtility
public import Vegas.Game.Program.EquilibriumExistence
public import Vegas.Game.Program.AbstractProfile
public import Vegas.Game.Concurrent.Correspondence
public import Vegas.Ledger.Roster.Ready

@[expose] public section

/-! # The compiled clients keep an equilibrium of the two-guest game -/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

instance : Finite (setup 3).abstractProtocol.History :=
  (setup 3).abstract_finite_history (finiteBindingTypes 3)

/-- A player that is disqualified receives its disqualification transfer of zero, and nobody
receives less. -/
theorem failures_unprofitable : (setup 3).FailuresUnprofitable (fun _ => ()) utility := by
  intro failing completing _ who disqualified _ _
  have disqualifiedPayoff : utility ((setup 3).parameterOutcome (fun _ => ()) failing) who = 0 :=
    (ite_eq_left disqualified).trans Int.cast_zero
  exact disqualifiedPayoff.trans_le (utility_bounds _ who).1

/-- The clients compiled from an abstract profile, for a choice of dependencies. -/
abbrev clients (deps : (setup 3).dataflowGraph.Dependencies)
    (duration : (compiledGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph (setup 3) deps)))
    (bound : (compiledGraph (setup 3) deps).EventId → Nat)
    (abstract : Profile (setup 3).abstractModel.behavioralSignature) :
    Player → (ledgerApplication (setup 3) deps duration leaks).Policy :=
  turnPolicy (ledgerDeadlines (setup 3) deps duration) leaks bound 0
    firstTurnTiming
    (effectiveOpening (compilePrescribedProfile (setup 3).program deps
      ((setup 3).decodeBehavioralProfile (AdmissionRules.full (setup 3).program)
        ((setup 3).abstractSourceProfile (AdmissionRules.full (setup 3).program)
          abstract))))

/-- The compiled clients of `abstract` are a Nash equilibrium of the ledger for the money received,
nobody is disqualified when all of them play, and outcomes and payoffs have their abstract law. -/
def Preserved (deps : (setup 3).dataflowGraph.Dependencies)
    (duration : (compiledGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph (setup 3) deps)))
    (horizon : Nat) (builder : (ledgerApplication (setup 3) deps duration leaks).Builder)
    (bound : (compiledGraph (setup 3) deps).EventId → Nat)
    (abstract : Profile (setup 3).abstractModel.behavioralSignature) : Prop :=
  let app := ledgerApplication (setup 3) deps duration leaks
  let players := clients deps duration leaks bound abstract
  let onLedger := app.roundsFrom (ledgerInitialDistribution (setup 3) deps) builder players
      horizon
  let payoff := (setup 3).graphConfigPayoff deps (fun _ => ()) utility
  IsεNash (ledgerGame (setup 3) deps duration leaks builder horizon) payoff 0 players ∧
    (∀ final ∈ onLedger.support, final.application.config.cut.Terminal ∧
      final.application.config.disqualified = ∅) ∧
    onLedger.map (fun final =>
      (rankedSourceConfig? (setup 3) deps duration leaks (app.finished final),
        payoff final.application.config)) =
      ((setup 3).abstractModel.runBehavioral abstract
        (instructionCount (setup 3).program + 1)).map (fun final =>
          ((setup 3).terminalConfig? final.state, fun who =>
            ((setup 3).terminalConfig? final.state).elim 0 (fun state =>
              utility ((setup 3).parameterOutcome (fun _ => ()) state) who)))

theorem preserved_of_timely (deps : (setup 3).dataflowGraph.Dependencies)
    (relaxed : (compiledGraph (setup 3) deps).RevealRelaxedOrdered)
    (duration : (compiledGraph (setup 3) deps).EventId → Nat)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph (setup 3) deps)))
    {horizon : Nat} {builder : (ledgerApplication (setup 3) deps duration leaks).Builder}
    {delay bound : (compiledGraph (setup 3) deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerDeadlines (setup 3) deps duration) leaks
      (ledgerInitialDistribution (setup 3) deps) horizon builder delay bound)
    (meets : MeetsDeadlines (ledgerDeadlines (setup 3) deps duration) delay bound)
    {abstract : (setup 3).abstractModel.BehavioralAssessment}
    (equilibrium : (setup 3).AbstractSequentialEquilibrium (fun _ => ()) utility abstract) :
    Preserved deps duration leaks horizon builder bound abstract.strategy := by
  have nash := isNash_iff_isεNash_zero _ _ |>.mp equilibrium.isNash
  have agrees := (setup 3).abstractSourceProfile_extends
    (AdmissionRules.full (setup 3).program) abstract.strategy
  obtain ⟨clean, law⟩ := ledger_compileAbstractExtension_payoff_distribution (setup 3) deps
    duration leaks builder bound timely relaxed wellFormed meets (fun _ => ()) utility
    abstract.strategy _ agrees 0
  have preserved := (ledger_compileAbstractExtension_isεNash_iff (setup 3) deps duration leaks
    builder bound timely relaxed wellFormed meets (fun _ => ()) utility abstract.strategy _
    agrees (finiteBindingTypes 3) utility_bounded failures_unprofitable 0 0).mp nash
  exact ⟨preserved, fun final reached => ⟨(clean final reached).1, (clean final reached).2.1⟩, law⟩

/-- One builder for the program-order graph: it wakes the owner of the current event, includes
its packet and moves on. -/
def rosterBuilder (leaks : MessageNetwork.LeakRule Player
      (EnvelopeContent (setup 3).programOrderGraph))
    (network : (NetworkPolicy (rosterDeadlines (setup 3).dataflowGraph)) leaks) :
    (ledgerApplication (setup 3) (setup 3).programOrderDependencies
      (fun event => event.val + 1) leaks).Builder :=
  readyRosterBuilder (setup 3).dataflowGraph leaks (ownerRoster (setup 3).dataflowGraph) network

abbrev rosterHorizon :=
  (rosterPlan (setup 3).dataflowGraph (ownerRoster (setup 3).dataflowGraph)).length

theorem preserved_by_roster (leaks : MessageNetwork.LeakRule Player
      (EnvelopeContent (setup 3).programOrderGraph))
    (network : (NetworkPolicy (rosterDeadlines (setup 3).dataflowGraph)) leaks)
    {abstract : (setup 3).abstractModel.BehavioralAssessment}
    (equilibrium : (setup 3).AbstractSequentialEquilibrium (fun _ => ()) utility abstract) :
    Preserved (setup 3).programOrderDependencies (fun event => event.val + 1) leaks rosterHorizon
      (rosterBuilder leaks network) (fun _ => 0) abstract.strategy := by
  let inputs := (setup 3).initialDistribution.map (setup 3).eventInputs
  refine preserved_of_timely (setup 3).programOrderDependencies
    (toProgramOrderGraph_barrierOrdered (setup 3).program).revealRelaxedOrdered _ leaks
    (delay := fun event => event.val) ?_ ?_ equilibrium
  · exact readyRoster_owner_timely (setup 3).dataflowGraph leaks inputs network
  · intro event _
    change event.val + 0 < event.val + 1
    omega

end Vegas.Examples.TwoGuests
