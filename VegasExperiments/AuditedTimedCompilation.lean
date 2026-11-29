module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TimedEquilibrium
public import VegasExperiments.LocalCountSettlement
public import Vegas.Game.ClientCompiler
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash

@[expose] public section

/-! # Sequential compilation with a local timed settlement

The clocked execution needs equality of active samples along all legal
reference prefixes. The settlement needs authentic sender evidence and a
reserved report window. Both are independent of the source utility.
-/

noncomputable section

namespace VegasExperiments.AuditedTimedCompilation

open Vegas Vegas.EventGraphRuntime Vegas.SourceProgram Interaction
  GameTheory GameTheory.Enforcement GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}

local notation "nativeApp" => application setup timeouts leaks
local notation "initial" => initialDistribution setup
local notation "menu" => bounds.rawMenu timeouts leaks
local notation "fuel" => (2 * horizon + 1)

variable (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility
  excludedPayoff)

/-- Certain collection needs a deposit equal to the former guaranteed
expected charge. A deposit remains nonnegative even for a vacuous bound. -/
def deposit (who : Player) : ℝ :=
  max 0 (spec.observationRate who * spec.deliveryRate who * spec.deposit who)

/-- A compiler input for the same game with the local backend's collection
rate and its recalculated deposit. -/
def certainSpec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility
    excludedPayoff :=
  { spec with
    evidenceService := LocalCountSettlement.referenceService
    observationRate := fun _ => 1
    deliveryRate := fun _ => 1
    delivery_nonnegative := fun _ => zero_le_one
    coverage := thinnedCountEvidence_coverage
      LocalCountSettlement.fullRate LocalCountSettlement.fullRate
    deposit := deposit spec
    deposit_nonnegative := fun _ => le_max_left _ _
    funded := by
      intro compliant deviating who
      simp only [one_mul]
      exact (spec.funded compliant deviating who).trans (le_max_right _ _) }

variable (window : LocalCountSettlement.Window setup.informationGraph)

omit [Fintype Player] in
private theorem localAudit_empty_reference :
    PMF.pure (fun _ => false) =
      countAudit timeouts leaks (LocalCountSettlement.referenceService (graph :=
        setup.informationGraph)).sample [] := by
  rw [countAudit, ReactiveApplication.sampledTrafficAudit, List.map_nil,
    LocalCountSettlement.referenceService_sample, PMF.pure_map]
  congr 1

/-- The settlement's evidence source is the watcher archive at inspection,
then the report inbox at the final block cutoff. -/
def localAudit : (nativeApp).ProtocolState → PMF (Player → Bool)
  | none => PMF.pure (fun _ => false)
  | some control =>
    PMF.pure (LocalCountSettlement.audit timeouts leaks window
      control.execution.application.clock ((nativeApp).executionTraffic control.execution))

local notation "base" => exclusionBase setup timeouts parameter utility excludedPayoff leaks

def payoff (who : Player) (state : (nativeApp).ProtocolState) : ℝ :=
  TerminalAudit.utility base id (localAudit window) (deposit spec) state who

def observation (state : (nativeApp).ProtocolState) :=
  (TerminalAudit.settlement base id (localAudit window) (deposit spec) state).map fun cash =>
    (sourceReadout setup timeouts leaks state, cash)

/-- Settlement depends on the actual authored traffic on a legal prefix.
This comparison is independent of the scheduler and player observation law. -/
theorem localAudit_eq_on_trace {state : (nativeApp).ProtocolState}
    (trace : ((nativeApp).protocol initial horizon scheduler).Trace state) :
    localAudit (setup := setup) (timeouts := timeouts) (leaks := leaks) window state =
      countAudit timeouts leaks
        (LocalCountSettlement.referenceService (graph := setup.informationGraph)).sample
        ((nativeApp).stateTraffic state) := by
  cases state with
  | none => exact localAudit_empty_reference
  | some control =>
    exact LocalCountSettlement.audit_eq_reference timeouts leaks window initial horizon scheduler
      control trace

theorem payoff_eq_on_trace {state : (nativeApp).ProtocolState}
    (trace : ((nativeApp).protocol initial horizon scheduler).Trace state) (who : Player) :
    payoff spec window who state = (certainSpec spec).payoff who state := by
  simp only [payoff, ClientSpec.payoff, TerminalAudit.utility, TerminalAudit.charge, id_eq,
    localAudit_eq_on_trace window trace]
  rfl

theorem observation_eq_on_trace {state : (nativeApp).ProtocolState}
    (trace : ((nativeApp).protocol initial horizon scheduler).Trace state) :
    observation spec window state = (certainSpec spec).observation state := by
  simp only [observation, ClientSpec.observation, ClientSpec.settlement, TerminalAudit.settlement,
    id_eq, localAudit_eq_on_trace window trace]
  rfl

local notation "rawGame" => ReactiveApplication.ResponseMenu.information
  (menu) initial horizon scheduler

/-- The compiler output retains the selected clients and their source
refinement, with guarantees stated for local settlement. -/
structure NativeCompilation (intended : setup.intendedModel.BehavioralAssessment) where
  compilation : ClientCompilation (certainSpec spec) intended
  equilibrium : compilation.assessment.IsSequentialEquilibrium
    ((menu).decisionInformationAntichain initial horizon scheduler)
    ((menu).bounded initial horizon scheduler).wellFoundedHistories
    (fun who history => payoff spec window who history.state)
  nash : IsNash ((rawGame).toBehavioralGameForm fuel)
    (euPreference (fun history who => payoff spec window who history.state))
    compilation.assessment.strategy
  outcomeDistribution_eq : ((menu).run initial horizon scheduler
      compilation.assessment.strategy).bind (fun history => observation spec window history.state) =
    (setup.intendedModel.runBehavioral intended.strategy
      (instructionCount setup.program + 1)).map
      (intendedReadoutExclusion setup parameter utility excludedPayoff)

/-- Install the same local settlement on a certified raw backend. This uses
the given backend's own observations and service proof. -/
def compileNative (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    NativeCompilation spec window intended := by
  classical
  let _ := spec.finiteNature
  let reference := (certainSpec spec).compile intended equilibrium
  have same :
      (fun (history : ((menu).protocol initial horizon scheduler).History) who =>
        payoff spec window who history.state) =
      (fun history who => (certainSpec spec).payoff who history.state) :=
    funext fun history => funext fun who => payoff_eq_on_trace spec window
      ((menu).toRawTrace initial horizon scheduler history.trace) who
  refine ⟨reference, ?_, ?_, ?_⟩
  · have payment (who : Player) (history : ((menu).protocol initial horizon scheduler).History) :
        payoff spec window who history.state = (certainSpec spec).payoff who history.state :=
      congrFun (congrFun same history) who
    simpa only [payment] using reference.equilibrium
  · rw [same]
    let termination := (menu).bounded initial horizon scheduler
    let actorRecall := (menu).decisionRecall initial horizon scheduler
    have truncated := (reference.assessment.isSequentialEquilibrium_iff_truncated_of_bounded
      (rawGame) actorRecall.decisionInformationAntichain termination.wellFoundedHistories
      termination _).mp reference.equilibrium
    exact ((reference.assessment.isSequentialEquilibriumFor_iff_nash_and_unreached
      (rawGame) actorRecall termination _).mp truncated).2.1
  · have locallySettled (history : ((menu).protocol initial horizon scheduler).History) :
        observation spec window history.state = (certainSpec spec).observation history.state :=
      observation_eq_on_trace spec window
        ((menu).toRawTrace initial horizon scheduler history.trace)
    simp only [locallySettled]
    exact reference.outcomeDistribution_eq

/-- Decoding the actual clients retains the initialized typed and cash law
under the local settlement window. -/
theorem NativeCompilation.clients_outcomeDistribution
    {intended : setup.intendedModel.BehavioralAssessment}
    (result : NativeCompilation spec window intended) :
    ((nativeApp).finish initial horizon scheduler result.compilation.clients none).bind
        (observation spec window) =
      (setup.intendedModel.runBehavioral intended.strategy
        (instructionCount setup.program + 1)).map
        (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  rw [← result.compilation.clients_stateDistribution, PMF.bind_map]
  exact result.outcomeDistribution_eq

/-- Menu-admissible physical continuations obey the selected assessment's
incentive inequalities under the local audit, even at unreached decisions. -/
theorem NativeCompilation.clients_sequentiallyRational
    {intended : setup.intendedModel.BehavioralAssessment}
    (result : NativeCompilation spec window intended)
    (who : Player) (site : (rawGame).InformationSite who) (alternative : (nativeApp).Policy)
    (covered : (menu).Admissible initial horizon scheduler who alternative) :
    expect ((result.compilation.assessment.belief who site).bind fun history =>
      (nativeApp).finish initial horizon scheduler
        (Function.update result.compilation.clients who alternative) history.1.state)
      (payoff spec window who) ≤
    expect ((result.compilation.assessment.belief who site).bind fun history =>
      (nativeApp).finish initial horizon scheduler result.compilation.clients history.1.state)
      (payoff spec window who) := by
  let _ := spec.finiteNature
  let termination := (menu).bounded initial horizon scheduler
  have rational := (result.compilation.assessment.isSequentiallyRational_iff_truncated_of_bounded
    termination.wellFoundedHistories termination _).mp result.equilibrium.1
  exact (menu).sequentiallyRational_finish initial horizon scheduler result.compilation.assessment
    result.compilation.clients result.compilation.clients_admissible
    (fun history other =>
      congrFun (result.compilation.clients_strategy other) ((rawGame).infoOf other history.trace))
    (payoff spec window) rational who site alternative covered

variable (delivery : TimedRuntime.Delivery (application setup timeouts leaks))
  (agrees : ∀ {state : (application setup timeouts leaks).ProtocolState},
    ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace state →
    ∀ joint : Player → Option (application setup timeouts leaks).Action,
      (application setup timeouts leaks).transition (initialDistribution setup) horizon
        scheduler state joint =
      TimedRuntime.transition (application setup timeouts leaks) delivery
        (initialDistribution setup) horizon scheduler state joint)

local notation "timed" => TimedRuntime.menuProtocol (nativeApp) delivery initial horizon scheduler
  (menu)
local notation "model" => TimedRuntime.information (nativeApp) delivery initial horizon scheduler
  (menu)

include agrees in
/-- The delivered-report verdict agrees with the reference audit on every
legal timed history, including those introduced by deviations. -/
theorem localAudit_eq_reference (history : (timed).History) :
    localAudit (setup := setup) (timeouts := timeouts) (leaks := leaks) window history.state =
      countAudit timeouts leaks
        (LocalCountSettlement.referenceService (graph := setup.informationGraph)).sample
        ((nativeApp).stateTraffic history.state) := by
  have reference : ((menu).protocol initial horizon scheduler).Trace history.state :=
    TimedRuntime.recoverTrace (nativeApp) delivery initial horizon scheduler
      (fun {_} prior joint => agrees prior joint) (menu) history.trace
  exact localAudit_eq_on_trace window ((menu).toRawTrace initial horizon scheduler reference)

include agrees in
private theorem payoff_eq_reference (history : (timed).History) (who : Player) :
    payoff spec window who history.state = (certainSpec spec).payoff who history.state := by
  simp only [payoff, ClientSpec.payoff, TerminalAudit.utility, TerminalAudit.charge, id_eq,
    localAudit_eq_reference window delivery agrees history]
  rfl

include agrees in
private theorem observation_eq_reference (history : (timed).History) :
    observation spec window history.state = (certainSpec spec).observation history.state := by
  simp only [observation, ClientSpec.observation, ClientSpec.settlement, TerminalAudit.settlement,
    id_eq, localAudit_eq_reference window delivery agrees history]
  rfl

include agrees in
/-- Every profile has the reference's joint readout and cash law on the
local settlement, including profiles resulting from unilateral deviations. -/
theorem settled_law_eq_reference
    (profile : Profile ((menu).information initial horizon scheduler).behavioralSignature) :
    ((model).runBehavioral profile fuel).bind (fun history =>
      observation spec window history.state) =
      (((menu).information initial horizon scheduler).runBehavioral profile fuel).bind
        (fun history => (certainSpec spec).observation history.state) := by
  simp only [observation_eq_reference spec window delivery agrees]
  calc
    _ = (((model).runBehavioral profile fuel).map History.state).bind
          (certainSpec spec).observation := (PMF.bind_map _ _ _).symm
    _ = _ := by
      rw [TimedRuntime.run_state_eq_of_step_agreement (nativeApp) delivery initial horizon
        scheduler (menu) agrees, PMF.bind_map]
      rfl

include agrees in
/-- Root Nash comparisons agree under actual local settlement, at every
error tolerance. This transport applies to reference Nash certificates
independently of any sequential assessment. -/
theorem isεNash_iff_reference (epsilon : ℝ)
    (profile : Profile ((menu).information initial horizon scheduler).behavioralSignature) :
    IsεNash ((model).toBehavioralGameForm fuel)
        (fun history who => payoff spec window who history.state) epsilon profile ↔
      IsεNash (((menu).information initial horizon scheduler).toBehavioralGameForm fuel)
        (fun history who => (certainSpec spec).payoff who history.state) epsilon profile := by
  have same :
      (fun (history : (timed).History) who => payoff spec window who history.state) =
        (fun history who => (certainSpec spec).payoff who history.state) :=
    funext fun history => funext fun who =>
      payoff_eq_reference spec window delivery agrees history who
  rw [same]
  exact TimedRuntime.isεNash_iff_of_step_agreement (nativeApp) delivery initial horizon
    scheduler (menu) agrees (fun state who => (certainSpec spec).payoff who state) fuel
    epsilon profile

/-- The timed local settlement implements every intended SE for which a
reference compiler specification and a callback comparison are available.
The same output profile is Nash and retains the full typed and cash law. -/
theorem preserves
    (intended : setup.intendedModel.BehavioralAssessment)
    (sourceEquilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ∃ target : (model).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (TimedRuntime.decisionRecall_of_step_agreement (nativeApp) delivery initial horizon
          scheduler (menu) agrees).decisionInformationAntichain
        (TimedRuntime.bounded_of_step_agreement (nativeApp) delivery initial horizon
          scheduler (menu) agrees).wellFoundedHistories
        (fun who history => payoff spec window who history.state) ∧
      IsNash ((model).toBehavioralGameForm fuel)
        (euPreference (fun history who => payoff spec window who history.state))
        target.strategy ∧
      ((model).runBehavioral target.strategy fuel).bind
        (fun history => observation spec window history.state) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  classical
  let _ := spec.finiteNature
  obtain ⟨reference⟩ :=
    intended_raw_sequentialEquilibrium_preserved (certainSpec spec) intended sourceEquilibrium
  obtain ⟨target, equilibrium, stateLaw⟩ :=
    TimedRuntime.sequentialEquilibrium_of_step_agreement (nativeApp) delivery initial horizon
      scheduler (menu) agrees (fun state who => (certainSpec spec).payoff who state)
      reference.assessment reference.equilibrium
  let _ := TimedRuntime.finiteHistory_of_step_agreement (nativeApp) delivery initial horizon
    scheduler (menu) agrees
  let targetRecall := TimedRuntime.decisionRecall_of_step_agreement (nativeApp) delivery initial
    horizon scheduler (menu) agrees
  let bounded := TimedRuntime.bounded_of_step_agreement (nativeApp) delivery initial horizon
    scheduler (menu) agrees
  have same :
      (fun who (history : (timed).History) => payoff spec window who history.state) =
        (fun who history => (certainSpec spec).payoff who history.state) :=
    funext fun who => funext fun history =>
      payoff_eq_reference spec window delivery agrees history who
  have localEquilibrium : target.IsSequentialEquilibrium targetRecall.decisionInformationAntichain
      bounded.wellFoundedHistories
      (fun who (history : (timed).History) => payoff spec window who history.state) :=
    same.symm ▸ equilibrium
  let value := fun (history : (timed).History) who => payoff spec window who history.state
  have truncated := (target.isSequentialEquilibrium_iff_truncated_of_bounded (model)
    targetRecall.decisionInformationAntichain bounded.wellFoundedHistories bounded
    (fun who history => value history who)).mp localEquilibrium
  have nash := ((target.isSequentialEquilibriumFor_iff_nash_and_unreached (model)
    targetRecall bounded value).mp truncated).2.1
  refine ⟨target, localEquilibrium, nash, ?_⟩
  simp only [observation_eq_reference spec window delivery agrees]
  calc
    _ = (((model).runBehavioral target.strategy fuel).map History.state).bind
          (certainSpec spec).observation := (PMF.bind_map _ _ _).symm
    _ = _ := by
      rw [stateLaw, PMF.bind_map]
      exact reference.outcomeDistribution_eq

end VegasExperiments.AuditedTimedCompilation
