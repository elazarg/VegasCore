module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveStateInvariant
public import Interaction.ReactiveResponseMenu
public import GameTheoryExtensions.Analysis.Protocol.StoppedHistoryInvariant
public import GameTheoryExtensions.Protocol.TracePrefix

@[expose] public section

/-! # Actual environment prefixes at the first public exclusion -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Finite Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (scheduler : ((reactiveApplication timeouts) leaks).Scheduler)
  (menu : ((reactiveApplication timeouts) leaks).ResponseMenu)

local notation "nativeApp" => (reactiveApplication timeouts) leaks
local notation "protocol" => menu.protocol initial horizon scheduler
local notation "model" => menu.information initial horizon scheduler
local notation "Clear" => ReactiveApplication.stateInvariant
  (app := nativeApp) (fun state : State graph => EventGraph.Config.defaulted
    (State.config state) = ∅)

/-- An actual idle clear prefix and its realized environment transition into
this complete history, after the actual continuation start. The chosen command
retains its true scheduler support, and the extra stop is false at the prior. -/
def ClearEnvironmentBoundary (extraStop : (protocol).History → Prop)
    (start history : (protocol).History) : Prop :=
  ∃ (remaining : Nat) (execution : (nativeApp).Execution)
    (prior : (protocol).Trace (some ⟨remaining + 1, none, execution⟩))
    (command : (nativeApp).Command) (next : (nativeApp).Execution),
    execution.application.config.defaulted = ∅ ∧
      ¬ extraStop ⟨some ⟨remaining + 1, none, execution⟩, prior⟩ ∧
      command ∈ (scheduler execution.environmentRecall
        (execution.observeEnvironment nativeApp)).support ∧
      next ∈ (execution.environmentStep nativeApp command).support ∧
      history.state = some ⟨remaining, command.actor? nativeApp, next⟩ ∧
      TracePrefix start.trace prior ∧ TracePrefix prior history.trace

omit [Finite Player] in
private theorem respond_clear (execution : (nativeApp).Execution) (who : Player)
    (response : (nativeApp).Action)
    (valid : execution.application.config.defaulted = ∅) :
    (execution.respond nativeApp who response).application.config.defaulted = ∅ := by
  rw [((reactive_respond_application timeouts) leaks execution who response).1]
  exact valid

omit [Finite Player] in
/-- A transition from a clear initialized state either stays clear or is an
actual scheduler move with its commanded environment effect. -/
theorem clear_or_environment_of_transition (current : (nativeApp).Control)
    (target : (nativeApp).ProtocolState) (joint : Player → Option (nativeApp).Action)
    (valid : current.execution.application.config.defaulted = ∅)
    (realized : target ∈ ((nativeApp).transition initial horizon scheduler
      (some current) joint).support) :
    (∃ next, target = some next ∧
      next.execution.application.config.defaulted = ∅) ∨
    ∃ (remaining : Nat) (execution : (nativeApp).Execution),
      current = ⟨remaining + 1, none, execution⟩ ∧
      ∃ (command : (nativeApp).Command) (next : (nativeApp).Execution),
        command ∈ (scheduler execution.environmentRecall
          (execution.observeEnvironment nativeApp)).support ∧
        next ∈ (execution.environmentStep nativeApp command).support ∧
        target = some ⟨remaining, command.actor? nativeApp, next⟩ := by
  rcases current with ⟨remaining, actor, execution⟩
  cases actor with
  | some who =>
    simp only [ReactiveApplication.transition, PMF.mem_support_pure_iff] at realized
    refine Or.inl ⟨_, realized, ?_⟩
    exact respond_clear timeouts leaks execution who _ valid
  | none =>
    cases remaining with
    | zero =>
      simp only [ReactiveApplication.transition, PMF.mem_support_pure_iff] at realized
      exact Or.inl ⟨_, realized, valid⟩
    | succ remaining =>
      simp only [ReactiveApplication.transition, PMF.mem_support_bind_iff] at realized
      obtain ⟨command, chosen, moved⟩ := realized
      rw [PMF.mem_support_map_iff] at moved
      obtain ⟨next, moved, same⟩ := moved
      exact Or.inr ⟨remaining, execution, rfl, command, next, chosen, moved, same.symm⟩

/-- At every stopped endpoint before any additional stopping condition, public
exclusion can arise only from one genuine environment move out of a clear
prefix of that very history. Player responses cannot create public exclusion. -/
theorem responseMenu_stopped_exclusion_boundary
    (certificate : (protocol).WellFoundedHistories)
    (profile : ∀ who, (model).BehavioralPolicy who)
    (extraStop : (protocol).History → Prop)
    (start : (protocol).History) (current : (nativeApp).Control)
    (state : start.state = some current)
    (clear : current.execution.application.config.defaulted = ∅) :
    ∀ final ∈ ((model).runBehavioralUntil certificate profile
      (fun history => ¬ Clear history.state ∨ extraStop history)
      start).support,
      Clear final.state ∨
      ClearEnvironmentBoundary timeouts leaks initial horizon scheduler menu extraStop
        start final := by
  classical
  let stopped := fun history : (protocol).History =>
    ¬ Clear history.state ∨ extraStop history
  let property := fun history : (protocol).History =>
    (∃ current, history.state = some current) ∧
      TracePrefix start.trace history.trace ∧
      (Clear history.state ∨
        ClearEnvironmentBoundary timeouts leaks initial horizon scheduler menu extraStop
          start history)
  have initialProperty : property start := by
    refine ⟨⟨current, state⟩, .refl, Or.inl ?_⟩
    change Clear start.state
    rw [state]
    exact clear
  have preserved : ∀ history, ¬ stopped history → ¬ (protocol).terminal history.state →
      property history → ∀ next ∈ ((model).runBehavioralFrom profile 1 history).support,
        property next := by
    intro history going running valid next supported
    have currentClear : Clear history.state :=
      not_not.mp (fun failed => going (Or.inl failed))
    rw [(model).runBehavioralFrom_succ_of_not_terminal profile 0 running,
      PMF.mem_support_bind_iff] at supported
    obtain ⟨draw, _chosen, stepped⟩ := supported
    rw [PMF.mem_support_bindOnSupport_iff] at stepped
    obtain ⟨target, realized, reached⟩ := stepped
    change next ∈ (PMF.pure _).support at reached
    rw [PMF.mem_support_pure_iff] at reached
    subst reached
    obtain ⟨current, currentState⟩ := valid.1
    rcases history with ⟨before, trace⟩
    change before = some current at currentState
    cases currentState
    change target ∈ ((nativeApp).transition initial horizon scheduler
      (some current) draw.1).support at realized
    have clearBefore : current.execution.application.config.defaulted = ∅ := currentClear
    rcases clear_or_environment_of_transition timeouts leaks initial horizon scheduler
      current target
      draw.1 clearBefore realized with ⟨next, same, nextRecord⟩ |
        ⟨remaining, execution, beforeEq, command, next, chosen, moved, same⟩
    · refine ⟨⟨next, same⟩, .extend valid.2.1 draw.1 draw.2 realized, Or.inl ?_⟩
      change Clear target
      rw [same]
      exact nextRecord
    · cases beforeEq
      exact ⟨⟨_, same⟩, .extend valid.2.1 draw.1 draw.2 realized,
        Or.inr ⟨remaining, execution, trace, command, next, clearBefore,
          (fun halt => going (Or.inr halt)), chosen, moved, same, valid.2.1,
          .extend .refl draw.1 draw.2 realized⟩⟩
  intro final member
  exact ((model).runBehavioralUntil_support_history_closed certificate profile stopped property
    preserved start initialProperty final member).2.2

end Vegas.EventGraphRuntime
