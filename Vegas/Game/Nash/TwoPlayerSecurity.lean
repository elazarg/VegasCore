module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.DeviationFinalState
public import Vegas.Game.Nash.Unrestricted

@[expose] public section

/-! # Security of first-turn clients in two-player games -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability Interaction Ledger

variable {L : IExpr} [IExpr.ResultTypes L]

/-- Whenever one of two players uses its first-turn client, the complete law of typed
variables and disqualifications can be realized with that player's source strategy fixed. -/
theorem twoPlayer_client_finalState_distribution
    (setup : Setup (Player := Bool) (L := L))
    {duration : setup.programOrderGraph.EventId → Nat}
    (leaks : MessageNetwork.LeakRule Bool (EnvelopeContent setup.programOrderGraph))
    {horizon : Nat} {builder : (application setup ⟨duration⟩ leaks).Builder}
    {delay bound : setup.programOrderGraph.EventId → Nat}
    (timely : TimelyBuilder ⟨duration⟩ leaks (initialDistribution setup) horizon builder
      delay bound)
    (meets : MeetsDeadlines ⟨duration⟩ delay bound) (turns : Nat)
    (source : BehavioralProfile setup.program) (who : Bool)
    (players : Bool → (application setup ⟨duration⟩ leaks).Policy)
    (usesClient : players who = compiledClient setup setup.programOrderDependencies duration
      leaks bound turns firstTurnTiming
      (normalizeAttemptProfile setup.program source) who) :
    ∃ matched : BehavioralProfile setup.program, matched who = source who ∧
      (((application setup ⟨duration⟩ leaks).roundsFrom (initialDistribution setup) builder
        players horizon).map fun e => (sourceConfig? setup ⟨duration⟩ leaks
          ((application setup ⟨duration⟩ leaks).finished e)).map fun z =>
            (z.state, z.disqualifications)) =
        (setup.run matched).map (fun z => some (z.state, z.disqualifications)) := by
  let clients := compiledClient setup setup.programOrderDependencies duration leaks bound turns
    firstTurnTiming (normalizeAttemptProfile setup.program source)
  have unchanged : Function.update clients (!who) (players (!who)) = players := by
    funext other
    by_cases same : other = !who
    · subst other
      exact Function.update_self ..
    · have own : other = who := by cases other <;> cases who <;> simp_all
      subst other
      exact (Function.update_of_ne same ..).trans usesClient.symm
  obtain ⟨policy, law⟩ := asyncClientDeviation_finalState_distribution setup leaks timely meets
    turns source (!who) (players (!who))
  exact ⟨Function.update source (!who) policy, Function.update_of_ne (by cases who <;> decide) ..,
    unchanged ▸ law⟩

/-- In a two-player unaudited ledger, suppose each source strategy secures its share
of a common pot and the ledger can never pay out more than the pot. Every ledger
Nash equilibrium gives both players their source values. -/
theorem LedgerSetup.twoPlayer_nash_value
    (ledger : LedgerSetup Bool L) (turns : Nat)
    (source : BehavioralProfile ledger.setup.program)
    (pay : Option (State L ledger.setup.program.terminalCtx × Disqualifications Bool) → Bool → ℝ)
    (value : Bool → ℝ) (bound : ℝ) (bounded : ∀ z i, |pay z i| ≤ bound)
    (ceiling : ∀ z, pay z false + pay z true ≤ value false + value true)
    (secures : ∀ i (other : BehavioralProfile ledger.setup.program), other i = source i →
      value i ≤ expect (ledger.setup.run other)
        (fun t => pay (some (t.state, t.disqualifications)) i))
    (players : Profile ledger.unrestrictedGame.sig) :
    let read := fun state => (sourceConfig? ledger.setup ⟨ledger.duration⟩ ledger.leaks
      state).map fun z => (z.state, z.disqualifications)
    let utility := fun state => pay (read state)
    IsεNash ledger.unrestrictedGame utility 0 players →
      ∀ i, expect (ledger.unrestrictedGame.play players) (utility · i) = value i := by
  intro read utility equilibrium
  let clients := compiledClient ledger.setup ledger.setup.programOrderDependencies
    ledger.duration ledger.leaks ledger.bound turns firstTurnTiming
    (normalizeAttemptProfile ledger.setup.program source)
  have integrable (profile : Profile ledger.unrestrictedGame.sig) (i : Bool) :
      UtilityIntegrable utility i (ledger.unrestrictedGame.play profile) :=
    payoffIntegrable_of_bounded _ _ fun state => bounded (read state) i
  have lower (i : Bool) : value i ≤ expect (ledger.unrestrictedGame.play players) (utility · i) :=
      by
    let changed := Profile.update players i (clients i)
    obtain ⟨other, same, law⟩ := twoPlayer_client_finalState_distribution ledger.setup
      ledger.leaks ledger.timely ledger.meets turns source i changed (Profile.update_same ..)
    have expected := congrArg (fun law => expect law (fun z => pay z i)) law
    simp only [expect_map] at expected
    have security : value i ≤ expect (ledger.unrestrictedGame.play changed) (utility · i) := by
      change _ ≤ expect (PMF.map _ _) _
      rw [expect_map]
      exact (secures i other same).trans_eq expected.symm
    have best := (isεNash_iff_expect_le_of_integrable (form := ledger.unrestrictedGame)
      utility fun who _ => integrable _ who).mp equilibrium i (clients i)
    exact security.trans (by simpa only [add_zero] using best)
  have total := expect_le_const (ledger.unrestrictedGame.play players)
    (fun state => utility state false + utility state true)
    (payoffIntegrable_add (integrable players false) (integrable players true))
    (value false + value true)
    (fun state _ => ceiling (read state))
  have sum := (expect_add (integrable players false) (integrable players true)).symm.le.trans total
  intro i
  cases i
  · exact le_antisymm (le_of_add_le_add_right ((add_le_add_right (lower true) _).trans sum))
      (lower false)
  · exact le_antisymm (le_of_add_le_add_left ((add_le_add_left (lower false) _).trans sum))
      (lower true)

end Vegas
