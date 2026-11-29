module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OrderedLedgerRuntime
public import VegasExperiments.TimedRawPolicy
public import VegasExperiments.GossipLedgerNash

@[expose] public section

/-! # Ordered compilation of Nash profiles with forfeiture -/

noncomputable section

namespace VegasExperiments.OrderedLedgerNash

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction RetainedQueueBackend
  OrderedLedgerRuntime GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Finite Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [setup.FiniteInitialSupport]
  (route : Route Player) (calendar : Calendar setup.dataflowGraph)

local notation "machine" => runtime route (graph := setup.dataflowGraph)
local notation "initial" => initialDistribution setup
local notation "steps" => horizon calendar
local notation "schedule" => scheduler route calendar
local notation "physical" => driver route calendar
local notation "deps" => setup.informationDependencies
local notation "duration" => EventTimeouts.duration (rosterTimeouts setup.dataflowGraph)
local notation "leaks" => observation route

omit [Finite Player] [setup.FiniteInitialSupport] in
/-- Native policies choose when to submit during their offered windows.
The actual ordered service delivers their packets and builds blocks. -/
def game : GameForm Player where
  sig := { Strategy := fun _ => (machine).Policy, Outcome := (machine).ProtocolState }
  play := TimedRuntime.playClients (machine) (physical) initial steps (schedule)

omit [Finite Player] [setup.FiniteInitialSupport] in
theorem play_eq (clients : Player → (machine).Policy) :
    (game route calendar).play clients =
      ((machine).roundsFrom initial (schedule) clients steps).map (machine).finished := by
  change TimedRuntime.playClients (machine) (physical) initial steps (schedule) clients = _
  rw [TimedRuntime.playClients_eq_finish _ _ _ _ _ _
    (transition_agrees route calendar initial)]
  simp only [ReactiveApplication.finish, ReactiveApplication.roundsFrom, PMF.map_bind]

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)

omit [Finite Player] [setup.FiniteInitialSupport] in
def payoff (state : (machine).ProtocolState) (who : Player) : ℝ :=
  state.elim 0 fun control =>
    setup.graphForfeitConfigPayoff deps parameter utility forfeit
      control.execution.application.config who

omit [Finite Player] [setup.FiniteInitialSupport] in
private theorem nash_iff_reference (clients : Player → (machine).Policy) (ε : ℝ) :
    IsεNash (game route calendar) (payoff route parameter utility forfeit) ε clients ↔
      IsεNash (serviceGame setup deps duration leaks (schedule) steps)
        (setup.graphForfeitConfigPayoff deps parameter utility forfeit) ε clients := by
  let reference := serviceGame setup deps duration leaks (schedule) steps
  let sourceUtility := setup.graphForfeitConfigPayoff deps parameter utility forfeit
  let targetUtility := payoff route parameter utility forfeit
  have expectation (profile : Player → (machine).Policy) (who : Player) :
      UtilityHasExpectation targetUtility who ((game route calendar).play profile) ↔
        UtilityHasExpectation sourceUtility who (reference.play profile) := by
    rw [play_eq]
    simp only [UtilityHasExpectation, reference, serviceGame, hasExpectation_map_iff]
    rfl
  have value (profile : Player → (machine).Policy) (who : Player) :
      extendedExpectedUtility targetUtility who ((game route calendar).play profile) =
        extendedExpectedUtility sourceUtility who (reference.play profile) := by
    rw [play_eq]
    simp only [reference, serviceGame, extendedExpectedUtility_map]
    rfl
  apply isεNash_iff_of_profileEquiv_of_expectedUtility_eq reference (game route calendar)
    sourceUtility targetUtility (Equiv.refl _)
  · exact fun _ _ replacement => ⟨replacement, rfl⟩
  · exact fun _ _ replacement => ⟨replacement, rfl⟩
  · exact expectation
  · exact value

omit [Finite Player] [setup.FiniteInitialSupport] in
def compile (intended : Profile setup.intendedModel.behavioralSignature) :
    Player → (machine).Policy :=
  GossipLedger.forfeitClients (service route calendar) intended

/-- The forfeit variant preserves the source's Nash error and exact typed
and payoff law against all legal native policies. It uses the same local
driver as the sequential compiler, with no private-prior condition. -/
theorem preserves (finite : setup.program.FiniteBindingTypes) (formed : setup.WellFormed)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit)
    (intended : Profile setup.intendedModel.behavioralSignature) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended) :
    let clients := compile route calendar intended
    IsεNash (game route calendar) (payoff route parameter utility forfeit) ε clients ∧
    ((game route calendar).play clients).map (fun final =>
      (serviceRankedReadout setup deps duration leaks final,
        payoff route parameter utility forfeit final)) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state, fun who =>
          (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  let reference := GossipLedger.forfeitClients_preserve (service route calendar) parameter utility
    finite formed forfeit range intended ε equilibrium
  refine ⟨(nash_iff_reference route calendar parameter utility forfeit _ ε).mpr reference.1, ?_⟩
  rw [play_eq, PMF.map_comp]
  exact reference.2.2

end VegasExperiments.OrderedLedgerNash
