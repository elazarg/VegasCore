module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AbstractNash
public import Vegas.Game.Nash.Menu

@[expose] public section

/-! # Nash correspondence between abstract play and the ledger

When disqualifications are unprofitable, an abstract profile and the first-turn clients of any of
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
  (admission : AdmissionRules ledger.setup.program)
  (wellFormed : ledger.setup.WellFormed) {Parameter : Type}
  (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
  (unprofitable : ledger.setup.DisqualificationUnprofitable admission parameter utility)
  (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
  (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)
  (abstract : Profile ledger.setup.abstractModel.behavioralSignature)
  (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
  (agrees : (ledger.setup.abstractRestriction admission).ExtendsProfile abstract source)

local notation "fuel" => instructionCount ledger.setup.program + 1
local notation "base" => ledger.basePayoff parameter utility
local notation "payoff" => ledger.settledPayoff base sample deposit

/-- The Nash error of an abstract profile for the declared terminal utility. -/
abbrev AbstractNash (ε : ℝ) : Prop :=
  IsεNash (ledger.setup.abstractModel.toBehavioralGameForm fuel)
    (fun final => ledger.programPayoff parameter utility final.state) ε abstract

include wellFormed unprofitable agrees in
private theorem abstract_iff_source (ε : ℝ) : ledger.AbstractNash parameter utility abstract ε ↔
    ledger.DisqualificationNash admission parameter utility ε source :=
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  ledger.setup.abstract_isεNash_iff_of_disqualificationUnprofitable admission
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values) wellFormed
    parameter utility unprofitable abstract source agrees ε

include wellFormed unprofitable authentic nonnegative agrees in
/-- First-turn clients on the bounded raw ledger have exactly the abstract Nash error. -/
theorem abstract_firstTurnClientProfile_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash (ledger.gameForm ledger.rawMenu) (fun history => payoff history.state) ε
        (ledger.clientProfile admission ledger.rawMenu
          (firstTurnTiming (turns := turns)) source) ↔
      ledger.AbstractNash parameter utility abstract ε :=
  (ledger.isεNash_firstTurnClientProfile_iff ledger.rawMenu admission parameter utility sample
    authentic deposit nonnegative turns (ledger.rawMenu_admits admission _) ε source).trans
      (ledger.abstract_iff_source admission wellFormed parameter utility unprofitable abstract
        source agrees ε).symm

include wellFormed unprofitable authentic nonnegative agrees in
/-- First-turn clients have exactly the abstract Nash error against every ledger policy. -/
theorem abstract_unrestrictedClients_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash ledger.unrestrictedGame payoff ε (ledger.unrestrictedClients admission turns source) ↔
      ledger.AbstractNash parameter utility abstract ε :=
  (ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic deposit
    nonnegative turns ε source).trans
      (ledger.abstract_iff_source admission wellFormed parameter utility unprofitable abstract
        source agrees ε).symm

include wellFormed unprofitable agrees in
/-- Without an audit or deposits, first-turn clients have exactly the abstract Nash error
against every ledger policy. -/
theorem abstract_unaudited_unrestrictedClients_isεNash_iff (turns : Nat) (ε : ℝ) :
    IsεNash ledger.unrestrictedGame base ε (ledger.unrestrictedClients admission turns source) ↔
      ledger.AbstractNash parameter utility abstract ε :=
  (ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter utility turns ε
    source).trans
    (ledger.abstract_iff_source admission wellFormed parameter utility unprofitable abstract
      source agrees ε).symm

include authentic nonnegative agrees in
/-- A Nash error of the first-turn clients is one of the abstract profile. Disqualifications may be
profitable. -/
theorem abstract_isεNash_of_unrestrictedClients (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash ledger.unrestrictedGame payoff ε
      (ledger.unrestrictedClients admission turns source)) :
    ledger.AbstractNash parameter utility abstract ε :=
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  ledger.setup.isεNash_of_abstract_extension admission
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
    parameter utility abstract source agrees ε
    ((ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic deposit
      nonnegative turns ε source).mp equilibrium)

include wellFormed unprofitable authentic nonnegative agrees in
/-- Deferring clients have the abstract Nash error, in both directions, up to twice the
deferral error times the width of the settled payoffs. -/
theorem abstract_rawClientProfile_isεNash_approximate {turns : Nat}
    (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (low : Player → ℝ) (width : ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => width))
    (ε : ℝ) :
    let clients := ledger.clientProfile admission ledger.rawMenu timing source
    (ledger.AbstractNash parameter utility abstract ε →
      IsεNash (ledger.gameForm ledger.rawMenu) (fun history => payoff history.state)
        (ε + 2 * timing.deferralError * width) clients) ∧
    (IsεNash (ledger.gameForm ledger.rawMenu) (fun history => payoff history.state) ε
        clients →
      ledger.AbstractNash parameter utility abstract (ε + 2 * timing.deferralError * width)) := by
  intro clients
  have onLedger := ledger.isεNash_clientProfile_approximate ledger.rawMenu admission timing
    (ledger.rawMenu_admits admission timing) parameter utility sample authentic deposit nonnegative
    low width within ε source
  have same := ledger.abstract_iff_source admission wellFormed parameter utility unprofitable
    abstract source agrees
  exact ⟨fun equilibrium => onLedger.1 ((same ε).mp equilibrium),
    fun equilibrium => (same _).mpr (onLedger.2 equilibrium)⟩

include agrees in
omit [Fintype Player] in
private theorem source_law_eq_abstract [Finite Player] :
    (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map
        (fun config => (some (config.state, config.disqualifications),
          utility (ledger.setup.parameterOutcome parameter config))) =
      (ledger.setup.abstractModel.runBehavioral abstract fuel).map
        (fun final => ((ledger.setup.terminalConfig? final.state).map
            (fun config => (config.state, config.disqualifications)),
          ledger.programPayoff parameter utility final.state)) := by
  let observe := fun output : Option (Config Player L ledger.setup.program.terminalCtx) =>
    (output.map (fun config => (config.state, config.disqualifications)), fun who => output.elim 0
      (fun config => utility (ledger.setup.parameterOutcome parameter config) who))
  have decoded : ((ledger.disqualificationModel admission).runBehavioral source fuel).map
        (fun h => ledger.setup.terminalConfig? h.state) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map some :=
    ledger.setup.runBehavioralFrom_terminalConfig admission source fuel
      (ledger.setup.disqualificationProtocol admission).initHistory (Nat.le_refl _)
  have projected := congrArg (PMF.map fun outcome =>
    (outcome.1.map (fun config => (config.state, config.disqualifications)), outcome.2))
      (ledger.setup.abstract_extension_distribution admission parameter utility abstract source
        agrees)
  simpa only [observe, PMF.map_comp, Function.comp_def, Option.map_some, Option.elim_some]
    using (congrArg (PMF.map observe) decoded).symm.trans (by
      simpa only [observe, PMF.map_comp, Function.comp_def] using projected)

include authentic agrees in
/-- Deferring clients keep the abstract joint law of typed variables, disqualifications and settled
payoffs within the deferral error. No equilibrium or payoff condition is needed. -/
theorem abstract_rawClientProfile_withinTV {turns : Nat}
    (timing : TurnTiming ledger.setup.programOrderGraph turns) :
    PMF.WithinTV timing.deferralError
      ((ledger.run ledger.rawMenu (ledger.clientProfile admission ledger.rawMenu timing
        source)).bind fun final => (ledger.settlement base sample deposit final.state).map
          fun payoffs => (ledger.result final.state, payoffs))
      ((ledger.setup.abstractModel.runBehavioral abstract fuel).map
        (fun final => ((ledger.setup.terminalConfig? final.state).map
            (fun config => (config.state, config.disqualifications)),
          ledger.programPayoff parameter utility final.state))) := by
  rw [← ledger.source_law_eq_abstract admission parameter utility abstract source agrees]
  exact ledger.clientProfile_settlement_withinTV admission sample authentic deposit timing
    ledger.rawMenu (ledger.rawMenu_admits admission timing) source fun result =>
      utility (parameter (initialState ledger.setup.program result.1),
        ⟨sourcePublicEnv result.1, result.2⟩)

include authentic agrees in
/-- First-turn clients keep the abstract joint law of typed variables, disqualifications and
settled payoffs. No equilibrium or payoff condition is needed. -/
theorem abstract_firstTurnClientProfile_distribution (turns : Nat) :
    (ledger.run ledger.rawMenu (ledger.clientProfile admission ledger.rawMenu
        (firstTurnTiming (turns := turns)) source)).bind
        (fun final => (ledger.settlement base sample deposit final.state).map
          fun payoffs => (ledger.result final.state, payoffs)) =
      (ledger.setup.abstractModel.runBehavioral abstract fuel).map
        (fun final => ((ledger.setup.terminalConfig? final.state).map
            (fun config => (config.state, config.disqualifications)),
          ledger.programPayoff parameter utility final.state)) := by
  have close := ledger.abstract_rawClientProfile_withinTV admission parameter utility sample
    authentic deposit abstract source agrees (firstTurnTiming (turns := turns))
  rw [firstTurnTiming_deferralError] at close
  exact close.eq_of_zero

end Vegas.LedgerSetup
