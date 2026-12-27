module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiverRationality
public import Vegas.Pending.RoundTraffic

@[expose] public section

/-! # Receiver continuation laws after the sender's last activation -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability
  LateOpeningRuntimeSource

/-- Beyond Alice's last callback the complete continuation law depends only on Bob's policy. -/
theorem receiver_only_rounds (q : Chance) (left right : Player → app.Policy)
    (same : left bob = right bob) (count : Nat) (e : app.Execution)
    (late : 7 < e.environmentRecall.length) :
    app.runRounds (scheduler q) left count e = app.runRounds (scheduler q) right count e := by
  induction count generalizing e with
  | zero => rfl
  | succ n ih =>
    have first : app.round (scheduler q) left e = app.round (scheduler q) right e := by
      unfold ReactiveApplication.round
      apply bind_congr_on_support _
      intro cmd chosen
      unfold ReactiveApplication.dispatch
      apply congrArg (PMF.bind _)
      cases cmd with
      | activate who =>
        rcases activation_position q _ _ who chosen with ⟨_, bad⟩ | ⟨rfl, _⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at bad
          omega
        · funext next
          change ((left bob _ _).map _) = ((right bob _ _).map _)
          rw [same]
      | _ => rfl
    simp only [ReactiveApplication.runRounds, ← first]
    apply bind_congr_on_support _
    intro next reached
    apply ih next
    rw [app.round_environmentRecall_length (scheduler q) left e next reached]
    omega

/-- At either late receipt, two executions with the same receiver traffic yield the
same subsequent receiver traffic law for any two profiles sharing Bob's continuation. -/
theorem receiver_continuation_traffic (q : Chance) (left right : app.Execution)
    (first second : Player → app.Policy) (policy : first bob = second bob) (count : Nat)
    (late : 7 < left.environmentRecall.length)
    (closed : aliceEvent ∈ left.application.config.cut.completed)
    (same : bindingTraffic deadlines leaks bob left = bindingTraffic deadlines leaks bob right) :
    (app.runRounds (scheduler q) first count left).map (bindingTraffic deadlines leaks bob) =
    (app.runRounds (scheduler q) second count right).map (bindingTraffic deadlines leaks bob) := by
  let players := Function.update (fun _ => app.silentPolicy) bob (first bob)
  have agreed : first bob = players bob := by simp only [players, Function.update_self]
  have time := congrArg (fun traffic => traffic.2.2.1.length) same
  change left.environmentRecall.length = right.environmentRecall.length at time
  rw [receiver_only_rounds q first players agreed count left late,
    receiver_only_rounds q second players (policy.symm.trans agreed) count right (time ▸ late)]
  clear late time agreed policy
  induction count generalizing left right with
  | zero => simpa only [ReactiveApplication.runRounds, PMF.pure_map] using congrArg PMF.pure same
  | succ count ih =>
    simp only [ReactiveApplication.runRounds, PMF.map_bind]
    refine bind_eq_of_map_eq _ _ _ _ (silentRound_traffic_congr (scheduler q) players bob
      (fun _ other => Function.update_of_ne other _ _) ?_ same) _ _ ?_
    · intro event ready
      fin_cases event
      · exact (ready.1 closed).elim
      · exact Or.inr native_actors.2.1
      · exact Or.inr native_actors.2.2
    · intro next reached other _ equal
      exact ih next other (EventGraph.Config.Step.path_completed_mono
        (reactive_round_graph_steps deadlines leaks (scheduler q) _ left next reached) closed) equal

end Vegas.Examples.LateOpeningLedger
