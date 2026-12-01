module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRounds

@[expose] public section

/-! # Private recall unused by a continuation policy -/

noncomputable section
namespace Interaction.ReactiveApplication
open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- Hide one player's private log while retaining physical state, every packet, every
receipt, scheduler recall, and all other players' complete decision records. -/
def Execution.hideRecall (who : Principal) (e : app.Execution) : app.Execution :=
  {e with logs := Function.update e.logs who []}

/-- Equal submitted state and emitted payload make two raw submissions indistinguishable
outside the acting player's private log. -/
theorem Execution.hideRecall_respond_eq (e : app.Execution) (who : Principal)
    (x y : app.Submission) (state : app.submit e.application who x = app.submit e.application who y)
    (packet : app.packet (app.submit e.application who x) who (e.network.known who) x =
      app.packet (app.submit e.application who y) who (e.network.known who) y) :
    Execution.hideRecall app who (e.respond app who ⟨some x⟩) =
      Execution.hideRecall app who (e.respond app who ⟨some y⟩) := by
  unfold Execution.hideRecall Execution.respond
  rw [state] at packet
  simp only [state, packet]
  congr 1
  funext i
  by_cases focal : i = who
  · subst i
    simp
  · simp [focal]

private theorem hide_environment (who : Principal) (e : app.Execution) (cmd : app.Command) :
    (e.environmentStep app cmd).map (Execution.hideRecall app who) =
      ((Execution.hideRecall app who e).environmentStep app cmd) := by
  cases cmd with
  | wait => simp only [Execution.environmentStep, PMF.pure_map]; rfl
  | activate i | application i => simp only [Execution.environmentStep, PMF.map_comp]; rfl
  | «include» id =>
    simp only [Execution.hideRecall, Execution.environmentStep, PMF.pure_map,
      Execution.includePending, MessageNetwork.includePending]
    cases e.network.lookup id <;> rfl

private theorem hide_respond (who actor : Principal) (e : app.Execution) (x : app.Action) :
    Execution.hideRecall app who (e.respond app actor x) = Execution.hideRecall app who
      ((Execution.hideRecall app who e).respond app actor x) := by
  rcases x with ⟨_ | m⟩ <;> unfold Execution.hideRecall Execution.respond <;> congr 1
  all_goals
    funext i
    by_cases focal : i = who
    · subst i
      simp
    · by_cases called : i = actor
      · subst i
        simp [Execution.observe, Function.update_of_ne focal]
      · simp [Function.update_of_ne focal, called]

/-- If a player uses only the present view, changing that player's past private log
leaves all future physical observations and all other players' records identical in law. -/
theorem runRounds_congr_of_unused_recall (scheduler : app.Scheduler)
    (players : Principal → app.Policy) (who : Principal)
    (ignores : ∀ past view, players who past view = players who [] view)
    (count : Nat) (left right : app.Execution)
    (same : Execution.hideRecall app who left = Execution.hideRecall app who right) :
    (app.runRounds scheduler players count left).map (Execution.hideRecall app who) =
      (app.runRounds scheduler players count right).map (Execution.hideRecall app who) := by
  let read := Execution.hideRecall app who
  have resumeEq (actor : Option Principal) (x y : app.Execution) (eq : read x = read y) :
      (app.resume players actor x).map read = (app.resume players actor y).map read := by
    cases actor with
    | none => simpa only [resume, PMF.pure_map] using congrArg PMF.pure eq
    | some i =>
      have view := congrArg (fun e : app.Execution => e.observe app i) eq
      change x.observe app i = y.observe app i at view
      have law (e : app.Execution) : players i (e.logs i) (e.observe app i) =
          players i ((read e).logs i) (e.observe app i) := by
        by_cases focal : i = who
        · subst i
          simpa [read, Execution.hideRecall] using ignores (e.logs who) (e.observe app who)
        · simp [read, Execution.hideRecall, Function.update_of_ne focal]
      simp only [resume, invoke, PMF.map_comp]
      rw [law x, law y, eq, view]
      congr 1
      funext a
      exact (hide_respond app who i x a).trans
        ((congrArg (fun e : app.Execution => read (e.respond app i a)) eq).trans
          (hide_respond app who i y a).symm)
  have step (x y : app.Execution) (eq : read x = read y) :
      (app.round scheduler players x).map read = (app.round scheduler players y).map read := by
    have env := congrArg (fun e : app.Execution => e.observeEnvironment app) eq
    change x.observeEnvironment app = y.observeEnvironment app at env
    have logs := congrArg Execution.environmentRecall eq
    change x.environmentRecall = y.environmentRecall at logs
    simp only [round, PMF.map_bind, env, logs]
    apply bind_congr_on_support _
    intro cmd _
    simp only [dispatch, PMF.map_bind]
    have moves := (hide_environment app who x cmd).trans
      ((congrArg (fun e : app.Execution => e.environmentStep app cmd) eq).trans
        (hide_environment app who y cmd).symm)
    exact bind_eq_of_map_eq _ _ read read moves _ _ fun first _ second _ matched =>
      resumeEq _ first second matched
  induction count generalizing left right with
  | zero => simpa only [runRounds, PMF.pure_map] using congrArg PMF.pure same
  | succ n ih =>
    simp only [runRounds, PMF.map_bind]
    exact bind_eq_of_map_eq _ _ read read (step _ _ same) _ _
      fun x _ y _ matched => ih x y matched

end Interaction.ReactiveApplication
