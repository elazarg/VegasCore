module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.FocalTraffic

@[expose] public section

/-! # Traffic throughout a continuation owned by a single player -/

noncomputable section
namespace Vegas
open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => (reactiveApplication timeouts) leaks

/-- Once every other player's events are complete, equality of focal traffic persists
in law under an arbitrary focal policy through every remaining round. -/
theorem focalRounds_traffic_congr (scheduler : (app).Scheduler) (who : Player)
    (policy : (app).Policy) (count : Nat) (left right : (app).Execution)
    (done : ∀ event owner, graph.actor? event = some owner → owner ≠ who →
      event ∈ left.application.config.cut.completed)
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right) :
    (((app).runRounds scheduler (focalPlayers timeouts leaks who policy) count left).map
      (bindingTraffic timeouts leaks who)) =
    (((app).runRounds scheduler (focalPlayers timeouts leaks who policy) count right).map
      (bindingTraffic timeouts leaks who)) := by
  induction count generalizing left right with
  | zero => simpa only [ReactiveApplication.runRounds, PMF.pure_map] using congrArg PMF.pure same
  | succ count ih =>
    have focal (event) (ready : left.application.config.cut.Ready event) :
        graph.actor? event = none ∨ graph.actor? event = some who := by
      cases owned : graph.actor? event with
      | none => exact Or.inl rfl
      | some actor =>
        right
        exact congrArg some (by
          by_contra other
          exact ready.1 (done event actor owned other))
    have cuts := cut_eq_of_publicView_eq
      (congrArg (fun value => value.2.2.2.2.2) same)
    simp only [ReactiveApplication.runRounds, PMF.map_bind]
    apply bind_eq_of_map_eq _ _ _ _ (focalRound_traffic_congr scheduler who policy focal
      (fun event ready => focal event (cuts ▸ ready)) same)
    intro first reached second _ equal
    apply ih first second _ equal
    intro event owner owned other
    exact EventGraph.Config.Step.path_completed_mono
      (reactive_round_graph_steps timeouts leaks scheduler _ left first reached)
      (done event owner owned other)

end Vegas
