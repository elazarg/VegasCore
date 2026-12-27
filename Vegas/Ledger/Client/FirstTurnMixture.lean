module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ActivationRecall
public import Vegas.Ledger.Client.FixedAction
public import Vegas.Ledger.Execution.GraphSteps
public import Interaction.ReactiveMessageReadout
public import Interaction.ReactiveMixtureRounds

@[expose] public section

/-! # Drawing an action before the run

A client draws its action at the first turn for the event. The result is the same if the action is
drawn before the run starts and the client then carries it out, provided that the law of the action
is already determined at the start.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- **The action may be drawn first.** The hypothesis `callback` says that `law` is the law of the
action whenever the owner reaches its first turn for the event. The other players are arbitrary. -/
theorem turnPolicy_mixture {initial : PMF (State graph)} {horizon count remaining turns : Nat}
    (scheduler : (app).Scheduler) (bound : graph.EventId → Nat) (client : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId) (players : Player → (app).Policy)
    (follows : players owner = turnPolicy timeouts leaks bound turns firstTurnTiming client owner)
    (stop : (app).Execution → Prop) [DecidablePred stop] (law : PMF (graph.Action event))
    (invariant : (app).Execution → Prop)
    (callback : ∀ left current,
      ((app).protocol initial horizon scheduler).Trace (some ⟨left + 1, none, current⟩) →
      invariant current → ¬ stop current →
      (.activate owner : (app).Command) ∈ (scheduler current.environmentRecall
        (current.observeEnvironment (app))).support →
      ∀ middle ∈ (current.environmentStep (app) (.activate owner)).support,
        middle.application.publicView.ownTurn? owner = some event →
        referencePolicy timeouts leaks client owner (middle.logs owner)
            (middle.observe (app) owner) =
          law.map (canonicalServiceDecision timeouts leaks owner (middle.logs owner)
            (middle.observe (app) owner) event))
    (preserved : ∀ left current,
      ((app).protocol initial horizon scheduler).Trace (some ⟨left + 1, none, current⟩) →
      invariant current → ¬ stop current →
      ∀ next ∈ ((app).round scheduler players current).support, invariant next)
    (execution : (app).Execution)
    (trace : ((app).protocol initial horizon scheduler).Trace
      (some ⟨remaining + count, none, execution⟩))
    (holds : invariant execution)
    (untouched : ∀ entry ∈ execution.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner ≠ some event) :
    (app).runUntil scheduler players stop count execution =
      law.bind fun action => (app).runUntil scheduler
        (Function.update players owner (turnPolicy timeouts leaks bound turns firstTurnTiming
          (fixAction client event action) owner)) stop count execution := by
  classical
  let first := fun past view => turnIndex timeouts leaks owner event past view = some 0
  have restored : Function.update players owner
      (turnPolicy timeouts leaks bound turns firstTurnTiming client owner) = players := by
    rw [← follows, Function.update_eq_self]
  have mixed := (app).runUntil_mixture_at_first initial horizon scheduler players owner
    (turnPolicy timeouts leaks bound turns firstTurnTiming client owner) law
    (fun action => turnPolicy timeouts leaks bound turns firstTurnTiming
      (fixAction client event action) owner) first
    (by
      intro past view selected before entry prefixed earlier
      exact (turnIndex_eq_zero_iff.mp selected).2 entry (prefixed.subset (by simp))
        (turnIndex_eq_zero_iff.mp earlier).1)
    (fun action past view notFirst => turnPolicy_fixAction_of_not_first notFirst)
    stop invariant
    (by
      intro left current currentTrace valid running command selected middle moved active firstNow
      have commandEq : command = .activate owner := by
        cases command <;> simp_all [ReactiveApplication.Command.actor?]
      subst command
      have turn : middle.application.publicView.ownTurn? owner = some event :=
        (turnIndex_eq_zero_iff.mp firstNow).1
      have owned := (middle.application.publicView.ownTurn?_spec owner event turn).2
      have drawn := callback left current currentTrace valid running selected middle moved turn
      simp only [turnPolicy_first owned firstNow]
      unfold referenceOpportunity
      simp only [referencePolicy_fixAction client _ middle turn, PMF.pure_bind]
      split
      · rw [PMF.bind_const]
      · split
        · rw [drawn, PMF.bind_map]
          rfl
        · rw [PMF.bind_const])
    (by rw [restored]; exact preserved) count remaining execution trace holds
    (by
      intro before entry prefixed earlier
      exact untouched entry (prefixed.subset (by simp)) (turnIndex_eq_zero_iff.mp earlier).1)
  rwa [restored] at mixed

/-- An action drawn at the start of a run in which only its event is ready. -/
theorem firstTurn_mixture {initial : PMF (State graph)} {horizon turns : Nat}
    (scheduler : (app).Scheduler) (bound : graph.EventId → Nat) (client : graph.BehavioralProfile)
    (owner : Player) (event : graph.EventId) (players : Player → (app).Policy)
    (follows : players owner = turnPolicy timeouts leaks bound turns firstTurnTiming client owner)
    (execution : (app).Execution)
    (unique : ∀ other, execution.application.config.cut.Ready other → other = event)
    (supported : execution ∈ ((app).roundsFrom initial scheduler players
      execution.environmentRecall.length).support)
    (untouched : ∀ entry ∈ execution.logs owner,
      ¬ entry.beforeView.application.publicView.EventReady event)
    (bounded : execution.environmentRecall.length ≤ horizon) :
    (app).runUntilHorizon scheduler players
        (fun final => event ∈ final.application.config.cut.completed) horizon execution =
      (actionDistribution client execution.application.config event).bind fun action =>
        (app).runUntilHorizon scheduler
          (Function.update players owner (turnPolicy timeouts leaks bound turns firstTurnTiming
            (fixAction client event action) owner))
          (fun final => event ∈ final.application.config.cut.completed) horizon execution := by
  obtain ⟨trace⟩ := (app).raw_trace_roundsFrom initial horizon scheduler players
    execution.environmentRecall.length bounded execution supported
  refine turnPolicy_mixture (remaining := 0) scheduler bound client owner event players follows
    (fun final => event ∈ final.application.config.cut.completed) _
    (fun current => event ∉ current.application.config.cut.completed →
      current.application.config = execution.application.config) ?_ ?_ execution
    (by simpa only [Nat.zero_add] using trace) (fun _ => rfl) ?_
  · intro _ current _ valid running _ middle moved turn
    have same : middle.application.config = execution.application.config :=
      (congrArg State.config (activation_application timeouts leaks current middle owner
        moved)).trans (valid running)
    rw [← same]
    exact referencePolicy_actionDistribution timeouts leaks client owner middle event turn
      (middle.application.publicView.ownTurn?_spec owner event turn).2
  · intro _ current _ valid running next reached pending
    exact (reactive_round_config_eq_of_pending timeouts leaks scheduler _ event current next
      (fun other ready => unique other (valid running ▸ ready)) pending reached).trans
        (valid running)
  · intro entry member turn
    exact untouched entry member
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1

end Vegas
