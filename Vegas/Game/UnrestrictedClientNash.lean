module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.AsyncServiceRawNash

@[expose] public section

/-! # Nash correspondence against all physical policies of the asynchronous service -/

noncomputable section
namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Finite Player] {L : IExpr} [IExpr.ResultTypes L]
  (service : AsyncServiceSpec Player L) (admission : CommitmentInterface service.setup.program)

local notation "app" => serviceApplication service.setup service.setup.informationDependencies
  service.duration service.leaks
local notation "initial" => initialDistribution service.setup
local notation "fuel" => instructionCount service.setup.program + 1

/-- The complete control and traffic at settlement, with arbitrary physical policies. -/
def physicalGame : GameForm Player where
  sig := { Strategy := fun _ => (app).Policy, Outcome := (app).ProtocolState }
  play profile := ((app).roundsFrom initial service.scheduler profile service.horizon).map
    (app).finished

/-- First-turn physical policies before restriction to any response menu. -/
def physicalClients (turns : Nat)
    (source : Profile (service.sourceModel admission).behavioralSignature) :
    Profile service.physicalGame.sig :=
  serviceClientPolicy service.setup service.setup.informationDependencies service.duration
    service.leaks service.bound turns (firstTurnTiming service.setup turns)
    (normalizeDisclosureProfile service.setup.program
      (service.setup.decodeBehavioralProfile admission source))

/-- The finite catalogue covers compiled source strategies. Every physical unilateral
policy, including one with infinite response support, enters the native Nash comparison. -/
theorem isεNash_physicalClients_iff {Parameter : Type}
    (parameter : State L service.setup.context → Parameter)
    (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)
    (sample : List (SettledEvidence service.setup) → PMF (List (SettledEvidence service.setup)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
    (turns : Nat) (ε : ℝ) (source : Profile (service.sourceModel admission).behavioralSignature) :
    let base := serviceBaseUtility service.setup service.setup.informationDependencies
      service.duration service.leaks (fun state => utility (service.setup.parameterOutcome
        parameter state))
    let payoff := TerminalAudit.utility base ((serviceAuditObservation ⟨service.duration⟩)
      service.leaks) (serviceSourceAudit service.setup service.setup.informationDependencies
        service.duration service.leaks sample) deposit
    IsεNash service.physicalGame payoff ε (service.physicalClients admission turns source) ↔
      IsεNash ((service.sourceModel admission).toBehavioralGameForm fuel)
        (fun h who => (service.setup.protocolReadout h.state).elim 0
          (fun state => utility (service.setup.parameterOutcome parameter state) who))
        ε source := by
  let := Fintype.ofFinite Player
  intro base payoff
  let model := service.sourceModel admission
  let src := model.toBehavioralGameForm fuel
  let value := fun (h : src.sig.Outcome) who => (service.setup.protocolReadout h.state).elim 0
    (fun state => utility (service.setup.parameterOutcome parameter state) who)
  let clients := service.physicalClients admission turns
  let timing := firstTurnTiming service.setup turns service.setup.informationDependencies
  have : Finite src.sig.Outcome := service.setup.finite_history
    (sourceService_finiteBindingTypes service.setup service.bounds service.values) admission
  have honest (p : Profile src.sig) (who : Player) :
      expect (service.physicalGame.play (clients p)) (payoff · who) =
        expect (src.play p) (value · who) := by
    have states := service.rawMenu.run_restrict_eq_roundsFrom initial service.horizon
      service.scheduler (clients p) (service.rawMenu_admits admission timing p)
    have same := congrArg (fun law => expect law (payoff · who)) states
    rw [expect_map] at same
    exact same.symm.trans (service.firstTurnClientProfile_value admission parameter utility sample
      authentic deposit turns p who)
  have compared (who : Player) (a : service.physicalGame.sig.Strategy who) :
      let law := service.physicalGame.play (Profile.update (clients source) who a)
      PayoffIntegrable law (payoff · who) ∧ ∃ b : src.sig.Strategy who,
        expect law (payoff · who) ≤
          expect (src.play (Profile.update source who b)) (value · who) := by
    dsimp only [physicalGame, clients, physicalClients, Profile.update]
    rw [sourceServiceClientPolicy_deviation_roundsFrom]
    exact service.firstTurn_deviation_bound admission parameter utility sample deposit
      nonnegative source who a
  have baseInt (who : Player) : PayoffIntegrable (service.physicalGame.play (clients source))
      (payoff · who) := by
    have h := (compared who (clients source who)).1
    simpa only [Profile.update_eq_self] using h
  change IsεNash service.physicalGame payoff ε (clients source) ↔ IsεNash src value ε source
  constructor
  · intro native
    apply (isεNash_iff_expect_le_of_finite _).2
    intro who b
    let p := Profile.update source who b
    have update : Profile.update (sig := service.physicalGame.sig) (clients source) who
        (clients p who) = clients p := by
      funext other
      by_cases same : other = who
      · subst other; exact Profile.update_same _ _ _
      · rw [Profile.update_of_ne _ _ same]
        apply service.clientPolicy_congr
        simp only [normalizeDisclosureProfile, normalizeDisclosureProfileFrom,
          Setup.decodeBehavioralProfile, p, Profile.update_of_ne _ _ same]
    have bound := ((isεNash_iff _ _).1 native who (clients p who)).2.2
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

/-- Without transfers, first-turn clients preserve and reflect Nash against every physical
policy. Neither an audit sampler nor a bound on the deviating response menu is required. -/
theorem isεNash_unaudited_physicalClients_iff {Parameter : Type}
    (parameter : State L service.setup.context → Parameter)
    (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)
    (turns : Nat) (ε : ℝ) (source : Profile (service.sourceModel admission).behavioralSignature) :
    IsεNash service.physicalGame
        (serviceBaseUtility service.setup service.setup.informationDependencies
          service.duration service.leaks (fun state => utility
            (service.setup.parameterOutcome parameter state)))
        ε (service.physicalClients admission turns source) ↔
      IsεNash ((service.sourceModel admission).toBehavioralGameForm fuel)
        (fun h who => (service.setup.protocolReadout h.state).elim 0
          (fun state => utility (service.setup.parameterOutcome parameter state) who))
        ε source := by
  have zero {α β : Type} (base : α → Player → ℝ) (observe : α → β)
      (audit : β → PMF (Player → Bool)) :
      TerminalAudit.utility base observe audit (fun _ => 0) = base := by
    funext state who
    simp [TerminalAudit.utility]
  simpa only [zero] using
    service.isεNash_physicalClients_iff admission parameter utility (fun _ => PMF.pure [])
      (fun _ observed member => by
        cases (PMF.mem_support_pure_iff _ _).mp member
        exact List.nil_subset _) (fun _ => 0) (fun _ => le_rfl) turns ε source

end Vegas.AsyncServiceSpec
