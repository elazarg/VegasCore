module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.UtilityLinearity
public import Vegas.Game.Client.SequentialEquilibrium
public import Vegas.Game.Replay.FailureReadout

@[expose] public section

/-! # Sequential preservation with an initial-draw outside option

The source and ledger compare continuation policies using one belief at each decision.
Each history in its support fixes the initial draw for every continuation. Funding the
audit in utilities net of the associated outside option therefore suffices for preservation
in the original units, even when the player cannot infer the draw.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction EventGraphRuntime

/-- Ordinary utility in excess of the outside option set by the initial parameter. -/
def netOfInitialExit {Parameter Outcome Player : Type*}
    (utility : Parameter × Outcome → Player → ℝ) (exit : Parameter → Player → ℝ)
    (outcome : Parameter × Outcome) (who : Player) : ℝ :=
  utility outcome who - exit outcome.1 who

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (exit : Parameter → Player → ℝ)

private theorem intended_equilibrium_netOfInitialExit [Finite Player]
    [Finite setup.intendedProtocol.History]
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    setup.IntendedSequentialEquilibrium parameter (netOfInitialExit utility exit) intended := by
  let := Fintype.ofFinite Player
  refine ⟨?_, equilibrium.2⟩
  apply intended.isSequentiallyRationalWith_of_fixed_difference _ _ _ equilibrium.1
  intro who site start
  have active := site.active _ start
  cases current : start.1.state with
  | none => rw [current] at active; cases active
  | some point =>
    let draw := ProtocolState.base setup.program point
    refine ⟨-(exit (parameter draw) who), ?_⟩
    intro profile final supported
    let retains : setup.ProtocolState → Prop := fun state =>
      ∃ next, state = some next ∧ ProtocolState.base setup.program next = draw
    have kept := setup.intendedModel.runBehavioralTerminalFrom_support_closed
      setup.intended_bounded.wellFoundedHistories profile retains (by
        rintro _ joint _ after ⟨before, rfl, known⟩ reached
        change after ∈ ((ProtocolState.step setup.program before joint).map some).support at reached
        obtain ⟨next, valid, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        exact ⟨next, rfl,
          (ProtocolState.base_step setup.program before joint next valid).trans known⟩)
      start.1 ⟨point, current, rfl⟩ final supported
    obtain ⟨next, atNext, sameDraw⟩ := kept
    have stopped := setup.intendedModel.runBehavioralTerminalFrom_support_terminal
      setup.intended_bounded.wellFoundedHistories profile start.1 final supported
    rw [atNext] at stopped
    obtain ⟨result, read⟩ := ProtocolState.exists_readout_of_terminal setup.program next stopped
    have fromDraw := (ProtocolState.initialState_of_readout setup.program next read).trans sameDraw
    simp only [atNext, Setup.protocolReadout, Option.bind_some, read, Option.elim_some,
      netOfInitialExit, Setup.parameterOutcome, fromDraw, sub_eq_add_neg]

variable {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks

/-- The initial parameter recovered from any terminal continuation of a given native decision
history is fixed before the player chooses, including at zero-probability decisions. -/
theorem initialState_fixed_at_decision [Finite Player]
    (reference : BehavioralProfile setup.program)
    (menu : (app).ResponseMenu)
    (complete : CompletesPlay timeouts leaks Initial horizon scheduler)
    {who : Player} (site : (menu.information Initial horizon scheduler).InformationSite who)
    (start : (menu.information Initial horizon scheduler).InformationHistory who site.1) :
    ∃ draw : State L setup.context, ∀ profile
      (final : (menu.protocol Initial horizon scheduler).History),
      final ∈ ((menu.information Initial horizon scheduler).runBehavioralTerminalFrom
        (menu.bounded Initial horizon scheduler).wellFoundedHistories profile start.1).support →
      ∃ result, sourceReadout setup timeouts leaks final.state = some result ∧
        initialState setup.program result.state = draw := by
  let := Fintype.ofFinite Player
  have active := site.active _ start
  cases current : start.1.state with
  | none => rw [current] at active; cases active
  | some control =>
    obtain ⟨rank, ⟨residual⟩, _⟩ := decodedState_history_of_stepClosed (profile := reference)
      (property := fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
      menu horizon scheduler start.1.trace control current
    let point := residual.point.lift (ProtocolState.entry residual.program residual.source)
    let draw := ProtocolState.base setup.program point
    let retains := fun next => ProtocolState.base setup.program next = draw
    have closed : StepClosed setup retains := fun before joint after known reached =>
      (ProtocolState.base_step setup.program before joint after reached).trans known
    have before : DecodedState setup timeouts leaks reference retains start.1.state := by
      rw [current]
      refine ⟨rank, ⟨residual⟩, fun next decoded => ?_⟩
      rw [residual.decode, Option.some.injEq] at decoded
      subst next
      rfl
    refine ⟨draw, ?_⟩
    intro profile final supported
    let M := menu.information Initial horizon scheduler
    let ends := (menu.bounded Initial horizon scheduler).wellFoundedHistories
    have kept := M.runBehavioralTerminalFrom_support_closed ends profile
      (DecodedState setup timeouts leaks reference retains)
      (fun s joint _ t holds reached => decodedHolds_transition closed Initial horizon scheduler
        s t joint holds reached) start.1 before final supported
    have stopped := M.runBehavioralTerminalFrom_support_terminal ends profile start.1
      final supported
    cases last : final.state with
    | none => rw [last] at kept; exact False.elim kept
    | some lastControl =>
      have trace := last ▸ menu.toRawTrace Initial horizon scheduler final.trace
      rw [last] at stopped kept
      obtain ⟨result, read⟩ := serviceSourceReadout_exists_of_terminal setup
        setup.informationDependencies timeouts.duration leaks lastControl
        (complete lastControl trace stopped)
      obtain ⟨next, _, _, holds, pointRead⟩ := decoded_terminal_readout lastControl kept result read
      exact ⟨result, read,
        (ProtocolState.initialState_of_readout setup.program next pointRead).trans holds⟩

/-- A disqualified owner takes its outside option at the original parameter. An active owner
receives its ordinary utility at the same terminal configuration. -/
def initialExitBase (state : (app).ProtocolState) (who : Player) : ℝ :=
  (sourceReadout setup timeouts leaks state).elim 0 fun result =>
    let outcome := setup.parameterOutcome parameter result
    if who ∈ result.disqualified then exit outcome.1 who else utility outcome who

private theorem initialExitBase_eq_add (state : (app).ProtocolState) (who : Player) :
    initialExitBase parameter utility exit state who =
      disqualificationBase setup timeouts parameter (netOfInitialExit utility exit) (fun _ => 0)
        leaks state who + (sourceReadout setup timeouts leaks state).elim 0
          (fun result => exit (setup.parameterOutcome parameter result).1 who) := by
  cases read : sourceReadout setup timeouts leaks state with
  | none =>
    cases state with
    | none => simp only [initialExitBase, disqualificationBase, read, Option.elim_none, add_zero]
    | some control =>
      simp only [initialExitBase, disqualificationBase, read, disqualificationReadoutUtility,
        Option.elim_none, add_zero, ite_self]
  | some result =>
    rw [disqualificationBase_eq_readout_of_readout setup timeouts parameter
      (netOfInitialExit utility exit)
      (fun _ => 0) leaks state result read who]
    simp only [initialExitBase, read, disqualificationReadoutUtility, Option.elim_some]
    by_cases disqualified : who ∈ result.disqualified
    · rw [ite_eq_left disqualified, disqualificationTerminalUtility_of_disqualified setup parameter
        _ _ disqualified,
        zero_add]
    · rw [ite_eq_right disqualified,
        disqualificationTerminalUtility_of_not_disqualified setup parameter _ _ disqualified]
      exact (sub_add_cancel _ _).symm

variable [Fintype Player] (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter
  (netOfInitialExit utility exit) (fun _ => 0))

/-- The actual bounded-menu ledger equilibrium with a parameter-dependent outside option.
Funding compares terminal payoffs after subtracting each initial draw's own outside option.
The original audit and deposit settle the unnormalized base payoffs. -/
theorem intended_raw_sequentialEquilibrium_initialExit
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    let base := initialExitBase (timeouts := timeouts) (leaks := leaks) parameter utility exit
    let audit := countAudit timeouts leaks spec.game.evidenceService.sample
    ∃ compiled : ClientCompilation spec intended,
      compiled.assessment.IsSequentialEquilibrium
        ((raw).decisionInformationAntichain Initial horizon scheduler)
        ((raw).bounded Initial horizon scheduler).wellFoundedHistories
        (fun who final => TerminalAudit.utility base (app).stateTraffic audit spec.game.deposit
          final.state who) ∧
      ((raw).run Initial horizon scheduler compiled.assessment.strategy).bind (fun final =>
        (TerminalAudit.settlement base (app).stateTraffic audit spec.game.deposit final.state).map
          fun payoffs => (sourceReadout setup timeouts leaks final.state, payoffs)) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map (fun final =>
            let readout := setup.protocolReadout final.state
            (readout, fun who => readout.elim 0
              (fun result => utility (setup.parameterOutcome parameter result) who))) := by
  let := spec.finiteNature
  let : Finite ((raw).protocol Initial horizon scheduler).History :=
    ReactiveApplication.ResponseMenu.finite_history (raw) Initial horizon scheduler
  let := spec.finiteSource false
  obtain ⟨compiled⟩ := intended_raw_sequentialEquilibrium_preserved spec intended
    (intended_equilibrium_netOfInitialExit parameter utility exit intended equilibrium)
  intro base audit
  refine ⟨compiled, ⟨?_, compiled.equilibrium.2⟩, ?_⟩
  · apply compiled.assessment.isSequentiallyRationalWith_of_fixed_difference _ _ _
      compiled.equilibrium.1
    intro who site start
    obtain ⟨draw, retained⟩ := initialState_fixed_at_decision
      (setup.intendedOpeningProfile intended.strategy) (raw) spec.completes site start
    refine ⟨exit (parameter draw) who, ?_⟩
    intro profile final supported
    obtain ⟨result, read, original⟩ := retained profile final supported
    dsimp only [base, audit, TerminalAudit.utility, ClientGame.payoff]
    rw [initialExitBase_eq_add parameter utility exit, read]
    simp only [Option.elim_some, Setup.parameterOutcome, original]
    ring
  · let restore := fun observed :
        Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) =>
      (observed.1, fun who => observed.2 who + observed.1.elim 0
        (fun result => exit (setup.parameterOutcome parameter result).1 who))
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
      rw [initialExitBase_eq_add parameter utility exit final.state who]
      ring
    · apply map_congr_on_support
      intro final _
      refine Prod.ext ?_ ?_
      · rfl
      funext who
      change disqualificationReadoutUtility setup parameter (netOfInitialExit utility exit)
        (fun _ => 0)
        (setup.protocolReadout final.state) who + (setup.protocolReadout final.state).elim 0
          (fun result => exit (setup.parameterOutcome parameter result).1 who) =
          (setup.protocolReadout final.state).elim 0
            (fun result => utility (setup.parameterOutcome parameter result) who)
      rw [setup.intended_disqualificationReadoutUtility spec.wellFormed]
      cases setup.protocolReadout final.state <;> simp [netOfInitialExit]

end Vegas
