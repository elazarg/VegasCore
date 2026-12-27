module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.IntendedNash
public import Vegas.Game.Nash.Unrestricted

@[expose] public section

/-! # Nash correspondence between intended play and the ledger

When disqualifications are unprofitable, an intended profile and the first-turn clients of any of
its source extensions have the same Nash error, against bounded and against arbitrary
ledger policies. Clients that defer their decisions have both directions up to twice
the deferral error times the width of the settled payoffs. The utility is the same on
both sides, and neither direction uses audit coverage.
-/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (ledger : LedgerSetup Player L)
  (admission : CommitmentInterface ledger.setup.program)
  (wellFormed : ledger.setup.WellFormed) {Parameter : Type}
  (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
  (unprofitable : ledger.setup.DisqualificationUnprofitable admission parameter utility)
  (sample : List (SettledEvidence ledger.setup ledger.setup.informationDependencies) →
    PMF (List (SettledEvidence ledger.setup ledger.setup.informationDependencies)))
  (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
  (intended : Profile ledger.setup.intendedModel.behavioralSignature)
  (source : Profile (ledger.sourceModel admission).behavioralSignature)
  (agrees : (ledger.setup.intendedRestriction admission).ExtendsProfile intended source)

local notation "fuel" => instructionCount ledger.setup.program + 1
local notation "base" => ledgerBaseUtility ledger.setup ledger.setup.informationDependencies
  ledger.duration ledger.leaks
  (fun state => utility (ledger.setup.parameterOutcome parameter state))
local notation "auditView" => auditObservation (ledgerTimeouts ledger.setup
  ledger.setup.informationDependencies ledger.duration) ledger.leaks
local notation "audit" => compiledAudit ledger.setup ledger.setup.informationDependencies
  ledger.duration ledger.leaks sample
local notation "payoff" => TerminalAudit.utility base auditView audit deposit

/-- The Nash error of an intended profile for the declared terminal utility. -/
abbrev IntendedNash (ε : ℝ) : Prop :=
  IsεNash (ledger.setup.intendedModel.toBehavioralGameForm fuel)
    (fun final who => (ledger.setup.protocolReadout final.state).elim 0
      (fun state => utility (ledger.setup.parameterOutcome parameter state) who)) ε intended

include wellFormed unprofitable agrees in
private theorem intended_iff_source (ε : ℝ) : ledger.IntendedNash parameter utility intended ε ↔
    IsεNash ((ledger.sourceModel admission).toBehavioralGameForm fuel)
      (fun final who => (ledger.setup.protocolReadout final.state).elim 0
        (fun state => utility (ledger.setup.parameterOutcome parameter state) who)) ε source :=
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  ledger.setup.intended_isεNash_iff_of_disqualificationUnprofitable admission
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values) wellFormed
    parameter utility unprofitable intended source agrees ε

include wellFormed unprofitable authentic nonnegative agrees in
/-- First-turn clients on the bounded raw ledger have exactly the intended Nash error. -/
theorem intended_firstTurnClientProfile_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash (ledger.gameForm ledger.rawMenu) (fun history who => payoff history.state who) ε
        (ledger.clientProfile admission ledger.rawMenu
          (firstTurnTiming (turns := turns)) source) ↔
      ledger.IntendedNash parameter utility intended ε :=
  (ledger.isεNash_firstTurnClientProfile_iff admission parameter utility sample authentic
    deposit nonnegative turns ε source).trans
      (ledger.intended_iff_source admission wellFormed parameter utility unprofitable intended
        source agrees ε).symm

include wellFormed unprofitable authentic nonnegative agrees in
/-- First-turn clients have exactly the intended Nash error against every ledger policy. -/
theorem intended_unrestrictedClients_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash ledger.unrestrictedGame payoff ε (ledger.unrestrictedClients admission turns source) ↔
      ledger.IntendedNash parameter utility intended ε :=
  (ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic deposit
    nonnegative turns ε source).trans
      (ledger.intended_iff_source admission wellFormed parameter utility unprofitable intended
        source agrees ε).symm

include wellFormed unprofitable agrees in
/-- Without an audit or deposits, first-turn clients have exactly the intended Nash error
against every ledger policy. -/
theorem intended_unaudited_unrestrictedClients_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash ledger.unrestrictedGame base ε (ledger.unrestrictedClients admission turns source) ↔
      ledger.IntendedNash parameter utility intended ε :=
  (ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter utility turns ε
    source).trans
    (ledger.intended_iff_source admission wellFormed parameter utility unprofitable intended
      source agrees ε).symm

include authentic nonnegative agrees in
/-- A Nash error of the first-turn clients is one of the intended profile. Disqualifications may be
profitable. -/
theorem intended_isεNash_of_unrestrictedClients (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash ledger.unrestrictedGame payoff ε
      (ledger.unrestrictedClients admission turns source)) :
    ledger.IntendedNash parameter utility intended ε :=
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  ledger.setup.isεNash_of_intended_extension admission
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
    parameter utility intended source agrees ε
    ((ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic deposit
      nonnegative turns ε source).mp equilibrium)

include wellFormed unprofitable authentic nonnegative agrees in
/-- Deferring clients have the intended Nash error, in both directions, up to twice the
deferral error times the width of the settled payoffs. -/
theorem intended_rawClientProfile_isεNash_approximate {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (low : Player → ℝ) (width : ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => width))
    (ε : ℝ) :
    let clients := ledger.clientProfile admission ledger.rawMenu timing source
    (ledger.IntendedNash parameter utility intended ε →
      IsεNash (ledger.gameForm ledger.rawMenu) (fun history who => payoff history.state who)
        (ε + 2 * timing.deferralError * width) clients) ∧
    (IsεNash (ledger.gameForm ledger.rawMenu) (fun history who => payoff history.state who) ε
        clients →
      ledger.IntendedNash parameter utility intended (ε + 2 * timing.deferralError * width)) := by
  intro clients
  have onLedger := ledger.isεNash_rawClientProfile_approximate admission parameter utility sample
    authentic deposit nonnegative timing low width within ε source
  have same := ledger.intended_iff_source admission wellFormed parameter utility unprofitable
    intended source agrees
  exact ⟨fun equilibrium => onLedger.1 ((same ε).mp equilibrium),
    fun equilibrium => (same _).mpr (onLedger.2 equilibrium)⟩

include agrees in
omit [Fintype Player] in
private theorem source_law_eq_intended [Finite Player] :
    (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
        (fun config => (some (config.state, config.disqualifications),
          utility (ledger.setup.parameterOutcome parameter config))) =
      (ledger.setup.intendedModel.runBehavioral intended fuel).map
        (fun final => ((ledger.setup.protocolReadout final.state).map
            (fun config => (config.state, config.disqualifications)),
          fun who => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => utility (ledger.setup.parameterOutcome parameter state) who))) := by
  let observe := fun output : Option (Config Player L ledger.setup.program.terminalCtx) =>
    (output.map (fun config => (config.state, config.disqualifications)), fun who => output.elim 0
      (fun config => utility (ledger.setup.parameterOutcome parameter config) who))
  have decoded : ((ledger.sourceModel admission).runBehavioral source fuel).map
        (fun h => ledger.setup.protocolReadout h.state) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map some :=
    ledger.setup.runBehavioralFrom_readout admission source fuel
      (ledger.setup.executionProtocol admission).initHistory (Nat.le_refl _)
  have projected := congrArg (PMF.map fun outcome =>
    (outcome.1.map (fun config => (config.state, config.disqualifications)), outcome.2))
      (ledger.setup.intended_extension_distribution admission parameter utility intended source
        agrees)
  simpa only [observe, PMF.map_comp, Function.comp_def, Option.map_some, Option.elim_some]
    using (congrArg (PMF.map observe) decoded).symm.trans (by
      simpa only [observe, PMF.map_comp, Function.comp_def] using projected)

include authentic agrees in
omit [Fintype Player] in
/-- Deferring clients keep the intended joint law of typed cells, disqualifications and settled
payoffs within the deferral error. No equilibrium or payoff condition is needed. -/
theorem intended_rawClientProfile_withinTV [Fintype Player] {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns) :
    PMF.WithinTV timing.deferralError
      ((ledger.run ledger.rawMenu (ledger.clientProfile admission ledger.rawMenu timing
        source)).bind
        (fun final => (TerminalAudit.settlement base auditView audit deposit final.state).map
          fun payoffs =>
            ((ledgerReadout ledger.setup ledger.setup.informationDependencies
              ledger.duration ledger.leaks final.state).map
                (fun config => (config.state, config.disqualifications)), payoffs)))
      ((ledger.setup.intendedModel.runBehavioral intended fuel).map
        (fun final => ((ledger.setup.protocolReadout final.state).map
            (fun config => (config.state, config.disqualifications)),
          fun who => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => utility (ledger.setup.parameterOutcome parameter state) who)))) := by
  rw [← ledger.source_law_eq_intended admission parameter utility intended source agrees]
  exact compiledClients_clientPolicy_settlement_distributionError
    (fun event => (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary)
    ledger.timely timing (ledger.setup.decodeBehavioralProfile admission source)
    (firstTurn_readout_distribution ledger.setup ledger.leaks ledger.timely ledger.meets
      turns _ (fun _ => BehavioralPolicy.normalizeDisclosures_authentic _ _))
    ledger.rawMenu (ledger.rawMenu_admits admission timing source)
    sample authentic (fun result => utility
      (parameter (initialState ledger.setup.program result.1),
        ⟨sourcePublicEnv result.1, result.2⟩)) deposit

include authentic agrees in
omit [Fintype Player] in
/-- First-turn clients keep the intended joint law of typed cells, disqualifications and
settled payoffs. No equilibrium or payoff condition is needed. -/
theorem intended_firstTurnClientProfile_distribution [Fintype Player] (turns : Nat) :
    (ledger.run ledger.rawMenu (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).bind
        (fun final => (TerminalAudit.settlement base auditView audit deposit final.state).map
          fun payoffs =>
            ((ledgerReadout ledger.setup ledger.setup.informationDependencies
              ledger.duration ledger.leaks final.state).map
                (fun config => (config.state, config.disqualifications)), payoffs)) =
      (ledger.setup.intendedModel.runBehavioral intended fuel).map
        (fun final => ((ledger.setup.protocolReadout final.state).map
            (fun config => (config.state, config.disqualifications)),
          fun who => (ledger.setup.protocolReadout final.state).elim 0
            (fun state => utility (ledger.setup.parameterOutcome parameter state) who))) := by
  have close := ledger.intended_rawClientProfile_withinTV admission parameter utility sample
    authentic deposit intended source agrees (firstTurnTiming (turns := turns))
  rw [firstTurnTiming_deferralError] at close
  exact close.eq_of_zero

end Vegas.LedgerSetup
