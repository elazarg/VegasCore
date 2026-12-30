module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Transfer.UtilityLinearity
public import Vegas.Game.Client.SequentialEquilibrium
public import Vegas.Game.Replay.TerminalFailure

@[expose] public section

/-! # Sequential preservation with a disqualification utility that depends on the inputs

The source and ledger compare continuation policies using one belief at each decision.
Each history in its support fixes the initial draw for every continuation. Funding the
audit in utilities net of the associated disqualification utility therefore suffices for
preservation in the original units, even when the player cannot infer the draw.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction Ledger

/-- Ordinary utility in excess of the disqualification utility set by the initial parameter. -/
def netOfDisqualifiedPayoff {Parameter Outcome Player : Type*}
    (utility : Parameter × Outcome → Player → ℝ) (disqualifiedPayoff : Parameter → Player → ℝ)
    (outcome : Parameter × Outcome) (who : Player) : ℝ :=
  utility outcome who - disqualifiedPayoff outcome.1 who

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Parameter → Player → ℝ)

private theorem abstract_equilibrium_netOfDisqualifiedPayoff [Finite Player]
    [Finite setup.abstractProtocol.History]
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    setup.AbstractSequentialEquilibrium parameter (netOfDisqualifiedPayoff utility
      disqualifiedPayoff) abstract := by
  let := Fintype.ofFinite Player
  refine ⟨?_, equilibrium.2⟩
  apply abstract.isSequentiallyRationalWith_of_fixed_difference _ _ _ equilibrium.1
  intro who site start
  have active := site.active _ start
  cases current : start.1.state with
  | none => rw [current] at active; cases active
  | some point =>
    let draw := ProtocolState.base setup.program point
    refine ⟨-(disqualifiedPayoff (parameter draw) who), ?_⟩
    intro profile final supported
    let retains : setup.ProtocolState → Prop := fun state =>
      ∃ next, state = some next ∧ ProtocolState.base setup.program next = draw
    have kept := setup.abstractModel.runBehavioralTerminalFrom_support_closed
      setup.abstract_bounded.wellFoundedHistories profile retains (by
        rintro _ joint _ after ⟨before, rfl, known⟩ reached
        change after ∈ ((ProtocolState.step setup.program before joint).map some).support at reached
        obtain ⟨next, valid, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        exact ⟨next, rfl,
          (ProtocolState.base_step setup.program before joint next valid).trans known⟩)
      start.1 ⟨point, current, rfl⟩ final supported
    obtain ⟨next, atNext, sameDraw⟩ := kept
    have stopped := setup.abstractModel.runBehavioralTerminalFrom_support_terminal
      setup.abstract_bounded.wellFoundedHistories profile start.1 final supported
    rw [atNext] at stopped
    obtain ⟨result, read⟩ := ProtocolState.exists_terminalConfig_of_terminal setup.program next
        stopped
    have fromDraw := (ProtocolState.initialState_of_terminalConfig setup.program next read).trans
        sameDraw
    simp only [atNext, Setup.terminalConfig?, Option.bind_some, read, Option.elim_some,
      netOfDisqualifiedPayoff, Setup.parameterOutcome, fromDraw, sub_eq_add_neg]

variable {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks

/-- The initial parameter recovered from any terminal continuation of a given ledger decision
history is fixed before the player chooses, including at zero-probability decisions. -/
theorem initialState_fixed_at_decision [Finite Player]
    (reference : BehavioralProfile setup.program)
    (menu : (app).ResponseMenu)
    (complete : CompletesPlay deadlines leaks Initial horizon builder)
    {who : Player} (site : (menu.information Initial horizon builder).InformationSite who)
    (start : (menu.information Initial horizon builder).InformationHistory who site.1) :
    ∃ draw : State L setup.context, ∀ profile
      (final : (menu.protocol Initial horizon builder).History),
      final ∈ ((menu.information Initial horizon builder).runBehavioralTerminalFrom
        (menu.bounded Initial horizon builder).wellFoundedHistories profile start.1).support →
      ∃ result, sourceConfig? setup deadlines leaks final.state = some result ∧
        initialState setup.program result.state = draw := by
  let := Fintype.ofFinite Player
  have active := site.active _ start
  cases current : start.1.state with
  | none => rw [current] at active; cases active
  | some control =>
    obtain ⟨rank, ⟨residual⟩, _⟩ := decodedState_history_of_stepClosed (profile := reference)
      (property := fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
      menu horizon builder start.1.trace control current
    let point := residual.point.lift (ProtocolState.entry residual.program residual.source)
    let draw := ProtocolState.base setup.program point
    let retains := fun next => ProtocolState.base setup.program next = draw
    have closed : StepClosed setup retains := fun before joint after known reached =>
      (ProtocolState.base_step setup.program before joint after reached).trans known
    have before : DecodedState setup deadlines leaks reference retains start.1.state := by
      rw [current]
      refine ⟨rank, ⟨residual⟩, fun next decoded => ?_⟩
      rw [residual.decode, Option.some.injEq] at decoded
      subst next
      rfl
    refine ⟨draw, ?_⟩
    intro profile final supported
    let M := menu.information Initial horizon builder
    let ends := (menu.bounded Initial horizon builder).wellFoundedHistories
    have kept := M.runBehavioralTerminalFrom_support_closed ends profile
      (DecodedState setup deadlines leaks reference retains)
      (fun s joint _ t holds reached => decodedHolds_transition closed Initial horizon builder
        s t joint holds reached) start.1 before final supported
    have stopped := M.runBehavioralTerminalFrom_support_terminal ends profile start.1
      final supported
    cases last : final.state with
    | none => rw [last] at kept; exact False.elim kept
    | some lastControl =>
      have trace := last ▸ menu.toRawTrace Initial horizon builder final.trace
      rw [last] at stopped kept
      obtain ⟨result, read⟩ := ledgerSourceConfig?_exists_of_terminal setup
        setup.programOrderDependencies deadlines.duration leaks lastControl
        (complete lastControl trace stopped)
      obtain ⟨next, _, _, holds, pointRead⟩ := decoded_terminalConfig lastControl kept result read
      exact ⟨result, read,
        (ProtocolState.initialState_of_terminalConfig setup.program next pointRead).trans holds⟩

/-- A disqualified owner takes its disqualification utility at the original parameter. An active
owner receives its ordinary utility at the same terminal configuration. -/
def inputDisqualificationBase (state : (app).ProtocolState) (who : Player) : ℝ :=
  (sourceConfig? setup deadlines leaks state).elim 0 fun result =>
    let outcome := setup.parameterOutcome parameter result
    if who ∈ result.disqualified then disqualifiedPayoff outcome.1 who else utility outcome who

private theorem inputDisqualificationBase_eq_add (state : (app).ProtocolState) (who : Player) :
    inputDisqualificationBase parameter utility disqualifiedPayoff state who =
      disqualificationBase setup deadlines parameter (netOfDisqualifiedPayoff utility
        disqualifiedPayoff) (fun _ => 0) leaks state who + (sourceConfig? setup deadlines leaks
          state).elim 0 (fun result => disqualifiedPayoff (setup.parameterOutcome parameter
          result).1 who) := by
  cases read : sourceConfig? setup deadlines leaks state with
  | none =>
    cases state with
    | none => simp only [inputDisqualificationBase, disqualificationBase, read,
      Option.elim_none, add_zero]
    | some control =>
      simp only [inputDisqualificationBase, disqualificationBase, read,
        disqualificationConfigUtility, Option.elim_none, add_zero, ite_self]
  | some result =>
    rw [disqualificationBase_eq_of_sourceConfig setup deadlines parameter
      (netOfDisqualifiedPayoff utility disqualifiedPayoff)
      (fun _ => 0) leaks state result read who]
    simp only [inputDisqualificationBase, read, disqualificationConfigUtility, Option.elim_some]
    by_cases disqualified : who ∈ result.disqualified
    · rw [ite_eq_left disqualified, disqualificationTerminalUtility_of_disqualified setup parameter
        _ _ disqualified,
        zero_add]
    · rw [ite_eq_right disqualified,
        disqualificationTerminalUtility_of_not_disqualified setup parameter _ _ disqualified]
      exact (sub_add_cancel _ _).symm

variable [Fintype Player] (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter
  (netOfDisqualifiedPayoff utility disqualifiedPayoff) (fun _ => 0))

/-- The actual bounded-menu ledger equilibrium with a disqualification utility that depends on the
inputs. Funding compares terminal payoffs after subtracting each initial draw's own disqualification
utility. The original audit and deposit settle the unnormalized base payoffs. -/
theorem abstract_raw_sequentialEquilibrium_inputDisqualification
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    let base := inputDisqualificationBase (deadlines := deadlines) (leaks := leaks) parameter
      utility disqualifiedPayoff
    let audit := countAudit deadlines leaks spec.game.evidenceCollector.sample
    ∃ compiled : ClientCompilation spec abstract,
      compiled.assessment.IsSequentialEquilibrium
        ((raw).decisionInformationAntichain Initial horizon builder)
        ((raw).bounded Initial horizon builder).wellFoundedHistories
        (fun who final => TerminalAudit.utility base (app).stateTraffic audit spec.game.deposit
          final.state who) ∧
      ((raw).run Initial horizon builder compiled.assessment.strategy).bind (fun final =>
        (TerminalAudit.settlement base (app).stateTraffic audit spec.game.deposit final.state).map
          fun payoffs => (sourceConfig? setup deadlines leaks final.state, payoffs)) =
        (setup.abstractModel.runBehavioral abstract.strategy
          (instructionCount setup.program + 1)).map (fun final =>
            let decoded := setup.terminalConfig? final.state
            (decoded, fun who => decoded.elim 0
              (fun result => utility (setup.parameterOutcome parameter result) who))) := by
  let := spec.finiteNature
  let : Finite ((raw).protocol Initial horizon builder).History :=
    ReactiveApplication.ResponseMenu.finite_history (raw) Initial horizon builder
  let := spec.finiteSource false
  obtain ⟨compiled⟩ := abstract_raw_sequentialEquilibrium_preserved spec abstract
    (abstract_equilibrium_netOfDisqualifiedPayoff parameter utility disqualifiedPayoff abstract
    equilibrium)
  intro base audit
  refine ⟨compiled, ⟨?_, compiled.equilibrium.2⟩, ?_⟩
  · apply compiled.assessment.isSequentiallyRationalWith_of_fixed_difference _ _ _
      compiled.equilibrium.1
    intro who site start
    obtain ⟨draw, retained⟩ := initialState_fixed_at_decision
      (setup.abstractOpeningProfile abstract.strategy) (raw) spec.completes site start
    refine ⟨disqualifiedPayoff (parameter draw) who, ?_⟩
    intro profile final supported
    obtain ⟨result, read, original⟩ := retained profile final supported
    dsimp only [base, audit, TerminalAudit.utility, ClientGame.payoff]
    rw [inputDisqualificationBase_eq_add parameter utility disqualifiedPayoff, read]
    simp only [Option.elim_some, Setup.parameterOutcome, original]
    ring
  · let restore := fun observed :
        Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) =>
      (observed.1, fun who => observed.2 who + observed.1.elim 0
        (fun result => disqualifiedPayoff (setup.parameterOutcome parameter result).1 who))
    have joint := congrArg (PMF.map restore) compiled.outcomeDistribution_eq
    rw [PMF.map_bind, PMF.map_comp] at joint
    refine Eq.trans ?_ (joint.trans ?_)
    · congr 1
      funext final
      simp only [ClientGame.observation, ClientGame.settlement,
        TerminalAudit.settlement, PMF.map_comp, Function.comp_def, restore, base, audit]
      apply congrArg (fun f => PMF.map f _)
      funext verdict
      refine Prod.ext ?_ ?_
      · rfl
      funext who
      dsimp only
      rw [inputDisqualificationBase_eq_add parameter utility disqualifiedPayoff final.state who]
      ring
    · apply map_congr_on_support
      intro final _
      refine Prod.ext ?_ ?_
      · rfl
      funext who
      change disqualificationConfigUtility setup parameter (netOfDisqualifiedPayoff utility
        disqualifiedPayoff) (fun _ => 0)
        (setup.terminalConfig? final.state) who + (setup.terminalConfig? final.state).elim 0
          (fun result => disqualifiedPayoff (setup.parameterOutcome parameter result).1 who) =
          (setup.terminalConfig? final.state).elim 0
            (fun result => utility (setup.parameterOutcome parameter result) who)
      rw [setup.abstract_disqualificationConfigUtility spec.wellFormed]
      cases setup.terminalConfig? final.state <;> simp [netOfDisqualifiedPayoff]

end Vegas
