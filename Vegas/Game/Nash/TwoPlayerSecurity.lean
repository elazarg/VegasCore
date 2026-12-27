module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.DeviationReadout
public import Vegas.Game.Nash.Unrestricted

@[expose] public section

/-! # Security of first-turn clients in two-player games -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability Interaction EventGraphRuntime

variable {L : IExpr} [IExpr.ResultTypes L]

/-- Whenever one of two players uses its first-turn client, the complete law of typed
cells and disqualifications can be realized with that player's source strategy fixed. -/
theorem twoPlayer_client_readout_distribution
    (setup : Setup (Player := Bool) (L := L))
    {duration : setup.informationGraph.EventId → Nat}
    (leaks : MessageNetwork.ObservationRule Bool (WitnessedPacket setup.informationGraph))
    {horizon : Nat} {scheduler : (application setup ⟨duration⟩ leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract ⟨duration⟩ leaks (initialDistribution setup) horizon scheduler
      delay bound)
    (timely : AsyncTimely ⟨duration⟩ delay bound) (turns : Nat)
    (source : BehavioralProfile setup.program) (who : Bool)
    (players : Bool → (application setup ⟨duration⟩ leaks).Policy)
    (usesClient : players who = serviceClientPolicy setup setup.informationDependencies duration
      leaks bound turns firstTurnTiming
      (normalizeDisclosureProfile setup.program source) who) :
    ∃ matched : BehavioralProfile setup.program, matched who = source who ∧
      (((application setup ⟨duration⟩ leaks).roundsFrom (initialDistribution setup) scheduler
        players horizon).map fun e => (sourceReadout setup ⟨duration⟩ leaks
          ((application setup ⟨duration⟩ leaks).finished e)).map fun z =>
            (z.state, z.disqualifications)) =
        (setup.run matched).map (fun z => some (z.state, z.disqualifications)) := by
  let clients := serviceClientPolicy setup setup.informationDependencies duration leaks bound turns
    firstTurnTiming (normalizeDisclosureProfile setup.program source)
  have unchanged : Function.update clients (!who) (players (!who)) = players := by
    funext other
    by_cases same : other = !who
    · subst other
      exact Function.update_self ..
    · have own : other = who := by cases other <;> cases who <;> simp_all
      subst other
      exact (Function.update_of_ne same ..).trans usesClient.symm
  obtain ⟨policy, law⟩ := asyncClientDeviation_readout_distribution setup leaks contract timely
    turns source (!who) (players (!who))
  exact ⟨Function.update source (!who) policy, Function.update_of_ne (by cases who <;> decide) ..,
    unchanged ▸ law⟩

/-- In a two-player unaudited ledger, suppose each source strategy secures its share
of a common pot and the ledger can never pay out more than the pot. Every physical
Nash equilibrium gives both players their source values. -/
theorem AsyncServiceSpec.twoPlayer_nash_value
    (service : AsyncServiceSpec Bool L) (turns : Nat)
    (source : BehavioralProfile service.setup.program)
    (pay : Option (State L service.setup.program.terminalCtx × Disqualifications Bool) → Bool → ℝ)
    (value : Bool → ℝ) (bound : ℝ) (bounded : ∀ z i, |pay z i| ≤ bound)
    (ceiling : ∀ z, pay z false + pay z true ≤ value false + value true)
    (secures : ∀ i (other : BehavioralProfile service.setup.program), other i = source i →
      value i ≤ expect (service.setup.run other)
        (fun t => pay (some (t.state, t.disqualifications)) i))
    (players : Profile service.physicalGame.sig) :
    let read := fun state => (sourceReadout service.setup ⟨service.duration⟩ service.leaks
      state).map fun z => (z.state, z.disqualifications)
    let utility := fun state => pay (read state)
    IsεNash service.physicalGame utility 0 players →
      ∀ i, expect (service.physicalGame.play players) (utility · i) = value i := by
  intro read utility equilibrium
  let clients := serviceClientPolicy service.setup service.setup.informationDependencies
    service.duration service.leaks service.bound turns firstTurnTiming
    (normalizeDisclosureProfile service.setup.program source)
  have integrable (profile : Profile service.physicalGame.sig) (i : Bool) :
      UtilityIntegrable utility i (service.physicalGame.play profile) :=
    payoffIntegrable_of_bounded _ _ fun state => bounded (read state) i
  have lower (i : Bool) : value i ≤ expect (service.physicalGame.play players) (utility · i) := by
    let changed := Profile.update players i (clients i)
    obtain ⟨other, same, law⟩ := twoPlayer_client_readout_distribution service.setup
      service.leaks service.contract service.timely turns source i changed (Profile.update_same ..)
    have expected := congrArg (fun law => expect law (fun z => pay z i)) law
    simp only [expect_map] at expected
    have security : value i ≤ expect (service.physicalGame.play changed) (utility · i) := by
      change _ ≤ expect (PMF.map _ _) _
      rw [expect_map]
      exact (secures i other same).trans_eq expected.symm
    have best := (isεNash_iff_expect_le_of_integrable (form := service.physicalGame)
      utility integrable).mp equilibrium i (clients i)
    exact security.trans (by simpa only [add_zero] using best)
  have total := expect_le_const (service.physicalGame.play players)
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
