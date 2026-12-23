module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedNash
public import Vegas.Game.UnrestrictedClientNash

@[expose] public section

/-! # Nash correspondence between intended play and the ledger

When defaults are unprofitable, an intended profile and the first-turn clients of any of
its source extensions have the same Nash error, against bounded and against arbitrary
physical policies. Clients that defer their decisions have both directions up to twice
the deferral error times the width of the settled payoffs. The utility is the same on
both sides, and neither direction uses audit coverage.
-/

noncomputable section

namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (service : AsyncServiceSpec Player L)
  (admission : CommitmentInterface service.setup.program)
  (wellFormed : service.setup.WellFormed) {Parameter : Type}
  (parameter : State L service.setup.context → Parameter)
  (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)
  (unprofitable : service.setup.DefaultsUnprofitable admission parameter utility)
  (sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
    PMF (List (SettledEvidence service.setup service.setup.informationDependencies)))
  (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
  (intended : Profile service.setup.intendedModel.behavioralSignature)
  (source : Profile (service.sourceModel admission).behavioralSignature)
  (agrees : (service.setup.intendedRestriction admission).ExtendsProfile intended source)

local notation "fuel" => instructionCount service.setup.program + 1
local notation "base" => serviceBaseUtility service.setup service.setup.informationDependencies
  service.duration service.leaks
  (fun state => utility (service.setup.parameterOutcome parameter state))
local notation "auditView" => serviceAuditObservation (serviceTimeouts service.setup
  service.setup.informationDependencies service.duration) service.leaks
local notation "audit" => serviceSourceAudit service.setup service.setup.informationDependencies
  service.duration service.leaks sample
local notation "payoff" => TerminalAudit.utility base auditView audit deposit

/-- The Nash error of an intended profile for the declared terminal utility. -/
abbrev IntendedNash (ε : ℝ) : Prop :=
  IsεNash (service.setup.intendedModel.toBehavioralGameForm fuel)
    (fun final who => (service.setup.protocolReadout final.state).elim 0
      (fun state => utility (service.setup.parameterOutcome parameter state) who)) ε intended

include wellFormed unprofitable agrees in
private theorem intended_iff_source (ε : ℝ) : service.IntendedNash parameter utility intended ε ↔
    IsεNash ((service.sourceModel admission).toBehavioralGameForm fuel)
      (fun final who => (service.setup.protocolReadout final.state).elim 0
        (fun state => utility (service.setup.parameterOutcome parameter state) who)) ε source :=
  have : service.setup.FiniteInitialSupport := service.initialFinite
  service.setup.intended_isεNash_iff_of_defaultsUnprofitable admission
    (sourceService_finiteBindingTypes service.setup service.bounds service.values) wellFormed
    parameter utility unprofitable intended source agrees ε

include wellFormed unprofitable authentic nonnegative agrees in
/-- First-turn clients on the bounded raw ledger have exactly the intended Nash error. -/
theorem intended_firstTurnClientProfile_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash (service.gameForm service.rawMenu) (fun history who => payoff history.state who) ε
        (service.clientProfile admission service.rawMenu
          (firstTurnTiming service.setup turns service.setup.informationDependencies) source) ↔
      service.IntendedNash parameter utility intended ε :=
  (service.isεNash_firstTurnClientProfile_iff admission parameter utility sample authentic
    deposit nonnegative turns ε source).trans
      (service.intended_iff_source admission wellFormed parameter utility unprofitable intended
        source agrees ε).symm

include wellFormed unprofitable authentic nonnegative agrees in
/-- First-turn clients have exactly the intended Nash error against every physical policy. -/
theorem intended_physicalClients_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash service.physicalGame payoff ε (service.physicalClients admission turns source) ↔
      service.IntendedNash parameter utility intended ε :=
  (service.isεNash_physicalClients_iff admission parameter utility sample authentic deposit
    nonnegative turns ε source).trans
      (service.intended_iff_source admission wellFormed parameter utility unprofitable intended
        source agrees ε).symm

include wellFormed unprofitable agrees in
/-- Without an audit or deposits, first-turn clients have exactly the intended Nash error
against every physical policy. -/
theorem intended_unaudited_physicalClients_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash service.physicalGame base ε (service.physicalClients admission turns source) ↔
      service.IntendedNash parameter utility intended ε :=
  (service.isεNash_unaudited_physicalClients_iff admission parameter utility turns ε source).trans
    (service.intended_iff_source admission wellFormed parameter utility unprofitable intended
      source agrees ε).symm

include authentic nonnegative agrees in
/-- A Nash error of the first-turn clients is one of the intended profile. Defaults may be
profitable. -/
theorem intended_isεNash_of_physicalClients (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash service.physicalGame payoff ε
      (service.physicalClients admission turns source)) :
    service.IntendedNash parameter utility intended ε :=
  have : service.setup.FiniteInitialSupport := service.initialFinite
  service.setup.isεNash_of_intended_extension admission
    (sourceService_finiteBindingTypes service.setup service.bounds service.values)
    parameter utility intended source agrees ε
    ((service.isεNash_physicalClients_iff admission parameter utility sample authentic deposit
      nonnegative turns ε source).mp equilibrium)

include wellFormed unprofitable authentic nonnegative agrees in
/-- Deferring clients have the intended Nash error, in both directions, up to twice the
deferral error times the width of the settled payoffs. -/
theorem intended_rawClientProfile_isεNash_approximate {turns : Nat}
    (timing : TurnTiming service.setup turns service.setup.informationDependencies)
    (low : Player → ℝ) (width : ℝ)
    (within : service.SettlementRange parameter utility sample deposit low (fun _ => width))
    (ε : ℝ) :
    let clients := service.clientProfile admission service.rawMenu timing source
    (service.IntendedNash parameter utility intended ε →
      IsεNash (service.gameForm service.rawMenu) (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * width) clients) ∧
    (IsεNash (service.gameForm service.rawMenu) (fun history who => payoff history.state who) ε
        clients →
      service.IntendedNash parameter utility intended (ε + 2 * timing.deferralError * width)) := by
  intro clients
  have native := service.isεNash_rawClientProfile_approximate admission parameter utility sample
    authentic deposit nonnegative timing low width within ε source
  have same := service.intended_iff_source admission wellFormed parameter utility unprofitable
    intended source agrees
  exact ⟨fun equilibrium => native.1 ((same ε).mp equilibrium),
    fun equilibrium => (same _).mpr (native.2 equilibrium)⟩

include agrees in
omit [Fintype Player] in
private theorem source_law_eq_intended [Finite Player] :
    (service.setup.run (service.setup.decodeBehavioralProfile admission source)).map
        (fun config => (some (config.state, config.defaults),
          utility (service.setup.parameterOutcome parameter config))) =
      (service.setup.intendedModel.runBehavioral intended fuel).map
        (fun final => ((service.setup.protocolReadout final.state).map
            (fun config => (config.state, config.defaults)),
          fun who => (service.setup.protocolReadout final.state).elim 0
            (fun state => utility (service.setup.parameterOutcome parameter state) who))) := by
  let observe := fun output : Option (Config Player L service.setup.program.terminalCtx) =>
    (output.map (fun config => (config.state, config.defaults)), fun who => output.elim 0
      (fun config => utility (service.setup.parameterOutcome parameter config) who))
  have decoded : ((service.sourceModel admission).runBehavioral source fuel).map
        (fun h => service.setup.protocolReadout h.state) =
      (service.setup.run (service.setup.decodeBehavioralProfile admission source)).map some :=
    service.setup.runBehavioralFrom_readout admission source fuel
      (service.setup.executionProtocol admission).initHistory (Nat.le_refl _)
  have projected := congrArg (PMF.map fun outcome =>
    (outcome.1.map (fun config => (config.state, config.defaults)), outcome.2))
      (service.setup.intended_extension_distribution admission parameter utility intended source
        agrees)
  simpa only [observe, PMF.map_comp, Function.comp_def, Option.map_some, Option.elim_some]
    using (congrArg (PMF.map observe) decoded).symm.trans (by
      simpa only [observe, PMF.map_comp, Function.comp_def] using projected)

include authentic agrees in
omit [Fintype Player] in
/-- Deferring clients keep the intended joint law of typed cells, public defaults and settled
payoffs within the deferral error. No equilibrium or payoff condition is needed. -/
theorem intended_rawClientProfile_withinTV [Fintype Player] {turns : Nat}
    (timing : TurnTiming service.setup turns service.setup.informationDependencies) :
    PMF.WithinTV timing.deferralError
      ((service.run service.rawMenu (service.clientProfile admission service.rawMenu timing
        source)).bind
        (fun final => (TerminalAudit.settlement base auditView audit deposit final.state).map
          fun payoffs =>
            ((serviceSourceReadout service.setup service.setup.informationDependencies
              service.duration service.leaks final.state).map
                (fun config => (config.state, config.defaults)), payoffs)))
      ((service.setup.intendedModel.runBehavioral intended fuel).map
        (fun final => ((service.setup.protocolReadout final.state).map
            (fun config => (config.state, config.defaults)),
          fun who => (service.setup.protocolReadout final.state).elim 0
            (fun state => utility (service.setup.parameterOutcome parameter state) who)))) := by
  rw [← service.source_law_eq_intended admission parameter utility intended source agrees]
  exact sourceServiceClients_clientPolicy_settlement_distributionError
    (fun event => (service.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
    service.contract timing (service.setup.decodeBehavioralProfile admission source)
    (firstTurn_readout_distribution service.setup service.leaks service.contract service.timely
      turns _ (fun _ => BehavioralPolicy.normalizeDisclosures_authentic _ _))
    service.rawMenu (service.rawMenu_admits admission timing source)
    sample authentic (fun result => utility
      (parameter (initialState service.setup.program result.1),
        ⟨sourcePublicEnv result.1, result.2⟩)) deposit

include authentic agrees in
omit [Fintype Player] in
/-- First-turn clients keep the intended joint law of typed cells, public defaults and
settled payoffs. No equilibrium or payoff condition is needed. -/
theorem intended_firstTurnClientProfile_distribution [Fintype Player] (turns : Nat) :
    (service.run service.rawMenu (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source)).bind
        (fun final => (TerminalAudit.settlement base auditView audit deposit final.state).map
          fun payoffs =>
            ((serviceSourceReadout service.setup service.setup.informationDependencies
              service.duration service.leaks final.state).map
                (fun config => (config.state, config.defaults)), payoffs)) =
      (service.setup.intendedModel.runBehavioral intended fuel).map
        (fun final => ((service.setup.protocolReadout final.state).map
            (fun config => (config.state, config.defaults)),
          fun who => (service.setup.protocolReadout final.state).elim 0
            (fun state => utility (service.setup.parameterOutcome parameter state) who))) := by
  have close := service.intended_rawClientProfile_withinTV admission parameter utility sample
    authentic deposit intended source agrees
    (firstTurnTiming service.setup turns service.setup.informationDependencies)
  rw [firstTurnTiming_deferralError] at close
  exact close.eq_of_zero

end Vegas.AsyncServiceSpec
