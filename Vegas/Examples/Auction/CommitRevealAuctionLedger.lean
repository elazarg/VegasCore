module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Auction.CommitRevealAuction
public import Vegas.Game.Ledger.FirstTurnCompletion

@[expose] public section

/-! # Truthful bidding is not dominant on the ledger

The clients of the two profiles in `Vegas.Examples.CommitRevealAuction` run on the ledger, with any
timely builder. Bob's client is the same in both. Alice gets `1` if her client bids truthfully and
`5` if it overbids, so the truthful client is not dominant, for any forfeiture
(`Vegas.Examples.CommitRevealAuction.ledger_truthful_not_dominant`).
-/

noncomputable section

namespace Vegas.Examples.CommitRevealAuction

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Math.Probability

/-- The clients that the compiler produces for the two bidding strategies. -/
def clients (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (bound : setup.informationGraph.EventId → ℕ) (turns : ℕ) (report : Int) :
    Player → (application setup timeouts leaks).Policy :=
  compiledClient setup setup.informationDependencies timeouts.duration leaks bound turns
    firstTurnTiming (normalizeDisclosureProfile program (valueBindingProfile (profile report)))

/-- The ledger as a game in which the bidders choose any strategies. -/
def ledger (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (horizon : ℕ) (builder : (application setup timeouts leaks).Builder) : GameForm Player where
  sig := { Strategy := fun _ => (application setup timeouts leaks).Policy
           Outcome := (application setup timeouts leaks).ProtocolState }
  play players := ((application setup timeouts leaks).roundsFrom (initialDistribution setup)
    builder players horizon).map (application setup timeouts leaks).finished

/-- A bidder's utility on the ledger is the one of the public outcome of the auction. -/
def ledgerUtility (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    (values : Player → ℝ) (forfeiture : ℝ) :
    (application setup timeouts leaks).ProtocolState → Player → ℝ :=
  ledgerBaseUtility setup setup.informationDependencies timeouts.duration leaks
    fun final => utility values forfeiture (publicOutcome program final)

variable {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {horizon : ℕ} {builder : (application setup timeouts leaks).Builder}
  {delay bound : setup.informationGraph.EventId → ℕ} {turns : ℕ}

/-- Bob runs the same client in both profiles. -/
theorem clients_bob (report other : Int) :
    clients timeouts leaks bound turns report .bob =
      clients timeouts leaks bound turns other .bob := by
  have same : valueBindingProfile (profile report) .bob =
      valueBindingProfile (profile other) .bob := rfl
  unfold clients compiledClient Ledger.clientPolicy Ledger.turnPolicy Ledger.turnFamily
    Ledger.referenceOpportunity Ledger.referencePolicy compileEventProfile
  simp only [normalizeDisclosureProfile, normalizeDisclosureProfileFrom, same]

theorem update_clients (report other : Int) :
    Profile.update (sig := (ledger timeouts leaks horizon builder).sig)
        (clients timeouts leaks bound turns report) .alice
        (clients timeouts leaks bound turns other .alice) =
      clients timeouts leaks bound turns other := by
  funext who
  cases who with
  | alice => exact Profile.update_same ..
  | bob => exact (Profile.update_of_ne _ _ (by decide)).trans (clients_bob report other)

/-- If the program has one public outcome, then the ledger gives a bidder the utility of it. -/
theorem ledger_payoff (timely : TimelyBuilder timeouts leaks (initialDistribution setup) horizon
      builder delay bound) (meets : MeetsDeadlines timeouts delay bound) (values : Player → ℝ)
    (forfeiture : ℝ) (who : Player) {report : Int} {outcome : PublicOutcome program}
    (played : setup.valueBindingGame.play (profile report) = PMF.pure outcome) :
    let law := (ledger timeouts leaks horizon builder).play
      (clients timeouts leaks bound turns report)
    UtilityIntegrable (ledgerUtility timeouts leaks values forfeiture) who law ∧
      expectedUtility (ledgerUtility timeouts leaks values forfeiture) who law =
        utility values forfeiture outcome who := by
  intro law
  have same : law.map (fun state => (sourceReadout setup timeouts leaks state).map
      (publicOutcome program)) = PMF.pure (some outcome) := by
    refine (PMF.map_comp _ _ _).trans ((compiledClient_source_observation_distribution_eq timeouts
      leaks builder delay bound (valueBindingProfile (profile report)) timely meets
      (turns := turns) fun final => (⟨sourcePublicEnv final.1, final.2⟩ :
        PublicOutcome program)).trans ?_)
    refine (PMF.map_comp (publicOutcome program) _ some).symm.trans ?_
    exact (congrArg (PMF.map some) played).trans (PMF.pure_map _ _)
  have known (state) (reached : state ∈ law.support) :
      ledgerUtility timeouts leaks values forfeiture state who =
        utility values forfeiture outcome who := by
    have read := (PMF.mem_support_pure_iff _ _).mp
      (same ▸ (PMF.mem_support_map_iff ..).mpr ⟨state, reached, rfl⟩)
    obtain ⟨final, shown, rfl⟩ := Option.map_eq_some_iff.mp read
    change (sourceReadout setup timeouts leaks state).elim 0 _ = _
    rw [shown]
    rfl
  exact ⟨payoffIntegrable_of_bounded_on_support _ _
      (C := |utility values forfeiture outcome who|) fun state reached => by
        rw [known state reached],
    (expect_congr_on_support known).trans (expect_constant _ _)⟩

/-- **On the ledger the truthful client is not dominant**, for any forfeiture. Against the same
client of Bob, it gives Alice `1`, and the client that bids `6` gives her `5`. -/
theorem ledger_truthful_not_dominant (timely : TimelyBuilder timeouts leaks
      (initialDistribution setup) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound) (values : Player → ℝ) (forfeiture : ℝ)
    (valuation : values .alice = 5) :
    let game := ledger timeouts leaks horizon builder
    let client := clients timeouts leaks bound turns
    let payoff := fun report => expectedUtility (ledgerUtility timeouts leaks values forfeiture)
      .alice (game.play (client report))
    client 5 .bob = client 6 .bob ∧ payoff 5 = 1 ∧ payoff 6 = 5 ∧
      ¬ IsDominant game (euPreference (ledgerUtility timeouts leaks values forfeiture)) .alice
        (client 5 .alice) := by
  intro game client payoff
  obtain ⟨truthful, misreport⟩ := truthful_and_misreport_payoffs values forfeiture valuation
  rw [play_truthful, expectedUtility_pure] at truthful
  rw [play_misreport, expectedUtility_pure] at misreport
  obtain ⟨finite, value⟩ := ledger_payoff (turns := turns) timely meets values forfeiture .alice
    play_truthful
  obtain ⟨finite', value'⟩ := ledger_payoff (turns := turns) timely meets values forfeiture .alice
    play_misreport
  have first : payoff 5 = 1 := value.trans truthful
  have second : payoff 6 = 5 := value'.trans misreport
  refine ⟨clients_bob 5 6, first, second, fun dominant => ?_⟩
  have best := dominant (client 6 .alice) (client 5)
  rw [update_clients, update_clients] at best
  have real := (euPreference_iff _ _ _ _ finite finite').mp best
  change payoff 6 ≤ payoff 5 at real
  rw [first, second] at real
  norm_num at real

end Vegas.Examples.CommitRevealAuction
