module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Raw

@[expose] public section

/-! # Nash correspondence against all policies on the ledger -/

noncomputable section
namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Finite Player] {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L) (admission : CommitmentInterface ledger.setup.program)

local notation "app" => ledgerApplication ledger.setup ledger.setup.informationDependencies
  ledger.duration ledger.leaks
local notation "initial" => initialDistribution ledger.setup
local notation "fuel" => instructionCount ledger.setup.program + 1

/-- The complete control and traffic at settlement, with arbitrary ledger policies. -/
def unrestrictedGame : GameForm Player where
  sig := { Strategy := fun _ => (app).Policy, Outcome := (app).ProtocolState }
  play profile := ((app).roundsFrom initial ledger.builder profile ledger.horizon).map
    (app).finished

/-- First-turn ledger policies before restriction to any response menu. -/
def unrestrictedClients (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    Profile ledger.unrestrictedGame.sig :=
  compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
    ledger.leaks ledger.bound turns firstTurnTiming
    (normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission source))

/-- The finite catalogue covers compiled source strategies. Every ledger unilateral
policy, including one with infinite response support, enters the ledger Nash comparison. -/
theorem isεNash_unrestrictedClients_iff {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (turns : Nat) (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    let base := ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
      ledger.duration ledger.leaks (fun state => utility (ledger.setup.parameterOutcome
        parameter state))
    let payoff := TerminalAudit.utility base ((auditObservation ⟨ledger.duration⟩)
      ledger.leaks) (compiledAudit ledger.setup ledger.setup.informationDependencies
        ledger.duration ledger.leaks sample) deposit
    IsεNash ledger.unrestrictedGame payoff ε (ledger.unrestrictedClients admission turns source) ↔
      IsεNash ((ledger.sourceModel admission).toBehavioralGameForm fuel)
        (fun h who => (ledger.setup.protocolReadout h.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source := by
  let := Fintype.ofFinite Player
  intro base payoff
  let model := ledger.sourceModel admission
  let src := model.toBehavioralGameForm fuel
  let value := fun (h : src.sig.Outcome) who => (ledger.setup.protocolReadout h.state).elim 0
    (fun state => utility (ledger.setup.parameterOutcome parameter state) who)
  let clients := ledger.unrestrictedClients admission turns
  let timing : TurnTiming ledger.setup.informationGraph turns := firstTurnTiming
  have : Finite src.sig.Outcome := ledger.setup.finite_history
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values) admission
  have honest (p : Profile src.sig) (who : Player) :
      expect (ledger.unrestrictedGame.play (clients p)) (payoff · who) =
        expect (src.play p) (value · who) := by
    have states := ledger.rawMenu.run_restrict_eq_roundsFrom initial ledger.horizon
      ledger.builder (clients p) (ledger.rawMenu_admits admission timing p)
    have same := congrArg (fun law => expect law (payoff · who)) states
    rw [expect_map] at same
    exact same.symm.trans (ledger.firstTurnClientProfile_value admission parameter utility sample
      authentic deposit turns p who)
  have compared (who : Player) (a : ledger.unrestrictedGame.sig.Strategy who) :
      let law := ledger.unrestrictedGame.play (Profile.update (clients source) who a)
      PayoffIntegrable law (payoff · who) ∧ ∃ b : src.sig.Strategy who,
        expect law (payoff · who) ≤
          expect (src.play (Profile.update source who b)) (value · who) := by
    dsimp only [unrestrictedGame, clients, unrestrictedClients, Profile.update]
    rw [compiledClient_deviation_roundsFrom]
    exact ledger.firstTurn_deviation_bound admission parameter utility sample deposit
      nonnegative source who a
  have baseInt (who : Player) : PayoffIntegrable (ledger.unrestrictedGame.play (clients source))
      (payoff · who) := by
    have h := (compared who (clients source who)).1
    simpa only [Profile.update_eq_self] using h
  change IsεNash ledger.unrestrictedGame payoff ε (clients source) ↔ IsεNash src value ε source
  constructor
  · intro onLedger
    apply (isεNash_iff_expect_le_of_finite _).2
    intro who b
    let p := Profile.update source who b
    have update : Profile.update (sig := ledger.unrestrictedGame.sig) (clients source) who
        (clients p who) = clients p := by
      funext other
      by_cases same : other = who
      · subst other; exact Profile.update_same _ _ _
      · rw [Profile.update_of_ne _ _ same]
        apply ledger.clientPolicy_congr
        simp only [normalizeDisclosureProfile, normalizeDisclosureProfileFrom,
          Setup.decodeBehavioralProfile, p, Profile.update_of_ne _ _ same]
    have bound := ((isεNash_iff _ _).1 onLedger who (clients p who)).2.2
    have integ := (compared who (clients p who)).1
    rw [update] at bound integ
    rw [extendedExpectedUtility_eq integ, extendedExpectedUtility_eq (baseInt who),
      ← EReal.coe_add, EReal.coe_le_coe_iff, expectedUtility, expectedUtility, honest, honest]
      at bound
    exact bound
  · intro original
    apply (isεNash_iff _ _).2
    intro who a
    obtain ⟨integ, b, bound⟩ := compared who a
    refine ⟨hasExpectation_of_payoffIntegrable (baseInt who),
      hasExpectation_of_payoffIntegrable integ, ?_⟩
    rw [extendedExpectedUtility_eq integ, extendedExpectedUtility_eq (baseInt who),
      ← EReal.coe_add, EReal.coe_le_coe_iff, expectedUtility, expectedUtility, honest]
    exact bound.trans ((isεNash_iff_expect_le_of_finite _).1 original who b)

/-- Without transfers, first-turn clients preserve and reflect Nash against every ledger
policy. Neither an audit sampler nor a bound on the deviating response menu is required. -/
theorem isεNash_unaudited_unrestrictedClients_iff {Parameter : Type}
    (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (turns : Nat) (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    IsεNash ledger.unrestrictedGame
        (ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
          ledger.duration ledger.leaks (fun state => utility
            (ledger.setup.parameterOutcome parameter state)))
        ε (ledger.unrestrictedClients admission turns source) ↔
      IsεNash ((ledger.sourceModel admission).toBehavioralGameForm fuel)
        (fun h who => (ledger.setup.protocolReadout h.state).elim 0
          (fun state => utility (ledger.setup.parameterOutcome parameter state) who))
        ε source := by
  have zero {α β : Type} (base : α → Player → ℝ) (observe : α → β)
      (audit : β → PMF (Player → Bool)) :
      TerminalAudit.utility base observe audit (fun _ => 0) = base := by
    funext state who
    simp [TerminalAudit.utility]
  simpa only [zero] using
    ledger.isεNash_unrestrictedClients_iff admission parameter utility (fun _ => PMF.pure [])
      (fun _ observed member => by
        cases (PMF.mem_support_pure_iff _ _).mp member
        exact List.nil_subset _) (fun _ => 0) (fun _ => le_rfl) turns ε source

end Vegas.LedgerSetup
