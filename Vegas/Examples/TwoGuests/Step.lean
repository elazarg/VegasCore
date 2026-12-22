module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.TwoGuests.Program

@[expose] public section

/-! # Steps of a run in which nobody has defaulted -/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram

variable {Γ : SourceCtx Player simpleExpr} {name published : VarId} {payload : simpleExpr.Ty}
  {owner : Player} {config : Config Player simpleExpr Γ}

/-- A player who has not defaulted binds the result it chooses. -/
theorem commit_success {guard : SourceGuard simpleExpr Γ owner name payload}
    (clean : config.defaulted = ∅) (result : PublicationResult (simpleExpr.Val payload)) :
    (commitSuccessor name guard config (some result)).state = Env.cons
      (Val := CellVal simpleExpr) (x := name) (τ := .commitment owner payload)
        result config.state := by
  simp [commitSuccessor, clean]

/-- Whether every guard that the reveal of `source` completes accepts `result`. -/
def Accepts (published : VarId) (config : Config Player simpleExpr Γ)
    (source : HasVar Γ name (.commitment owner payload))
    (result : PublicationResult (simpleExpr.Val payload)) : Bool :=
  (config.registry.completedBy (published := published) config.revelations source).all
    (·.accepts (Revelations.reveal (published := published) config.revelations source)
      (Env.cons (Val := CellVal simpleExpr) (x := published) (τ := .publication payload)
        result config.state))

/-- A reveal whose completed guards accept publishes the commitment, without default. -/
theorem reveal_success {source : HasVar Γ name (.commitment owner payload)}
    (clean : config.defaulted = ∅) {value : simpleExpr.Val payload}
    (bound : config.state.get source = .success value)
    (accepted : Accepts published config source (.success value) = true) :
    (revealSuccessor published source config true).defaulted = ∅ ∧
      (revealSuccessor published source config true).state = Env.cons
        (Val := CellVal simpleExpr) (x := published) (τ := .publication payload)
          (.success value) config.state := by
  have active : owner ∉ config.defaulted := by simp [clean]
  have clean' : config.defaults.defaulted = ∅ := clean
  unfold Accepts at accepted
  constructor
  · simp only [revealSuccessor, active, ite_false, ite_true, bound, accepted]
    simpa [Config.defaulted, PublicationResult.isFailure] using clean'
  · simp only [revealSuccessor, active, ite_false, ite_true, bound, accepted]

theorem reveal_rejected {source : HasVar Γ name (.commitment owner payload)}
    (clean : config.defaulted = ∅) {value : simpleExpr.Val payload}
    (bound : config.state.get source = .success value)
    (rejected : Accepts published config source (.success value) = false) :
    (revealSuccessor published source config true).defaulted = {owner} ∧
      (revealSuccessor published source config true).state.get .here = .failure := by
  have active : owner ∉ config.defaulted := by simp [clean]
  have failed : (revealSuccessor published source config true).state.get .here = .failure := by
    unfold Accepts at rejected
    simp only [revealSuccessor, active, ite_false, ite_true, bound, rejected]
    rfl
  exact ⟨by rw [revealSuccessor_defaulted_of_failure _ _ _ _ failed, clean]; rfl, failed⟩

theorem runFrom_commit_pure {Open : Finset VarId} {fresh : name ∉ Γ.map Prod.fst}
    {guard : SourceGuard simpleExpr Γ owner name payload}
    {next : SourceProgram Player simpleExpr ((name, .commitment owner payload) :: Γ)
      (insert name Open)}
    {profile : BehavioralProfile (.commit name owner fresh guard next)}
    (clean : config.defaulted = ∅) (result : PublicationResult (simpleExpr.Val payload))
    (chosen : ∀ active, commitKernel profile (config.view owner) active =
      PMF.pure (some result)) :
    runFrom (.commit name owner fresh guard next) profile config =
      runFrom next (afterCommit profile) (commitSuccessor name guard config (some result)) := by
  have active : owner ∉ config.defaulted := by simp [clean]
  rw [runFrom_commit, dite_eq_right active, chosen, PMF.pure_bind]

theorem runFrom_reveal_pure {Open : Finset VarId} {fresh : published ∉ Γ.map Prod.fst}
    {source : HasVar Γ name (.commitment owner payload)} {unresolved : name ∈ Open}
    {next : SourceProgram Player simpleExpr ((published, .publication payload) :: Γ)
      (Open.erase name)}
    {profile : BehavioralProfile (.reveal published owner name fresh source unresolved next)}
    (clean : config.defaulted = ∅)
    (chosen : ∀ active, revealKernel profile (config.view owner) active = PMF.pure true) :
    runFrom (.reveal published owner name fresh source unresolved next) profile config =
      runFrom next (afterReveal profile) (revealSuccessor published source config true) := by
  have active : owner ∉ config.defaulted := by simp [clean]
  rw [runFrom_reveal, dite_eq_right active, chosen, PMF.pure_bind]

/-- The configuration after both picks are published. -/
abbrev afterPicks (car annPick bobPick : Door 3) :=
  let hidden := commitSuccessor 0 (anyDoor 3 .host 0)
    (Config.initial (Env.empty (CellVal simpleExpr))) (some (.success car))
  let ann := commitSuccessor 1 (anyDoor 3 .ann 1) hidden (some (.success annPick))
  let bob := commitSuccessor 2 (anyDoor 3 .bob 2) ann (some (.success bobPick))
  let annPublished := revealSuccessor 3 (.there .here) bob true
  revealSuccessor 4 (.there .here) annPublished true

theorem afterPicks_clean (car annPick bobPick : Door 3) :
    (afterPicks car annPick bobPick).defaulted = ∅ := by
  refine (reveal_success ?_ rfl rfl).1
  exact (reveal_success rfl rfl rfl).1

theorem afterPicks_state (car annPick bobPick : Door 3) :
    (afterPicks car annPick bobPick).state =
      Env.cons (Val := CellVal simpleExpr) (x := 4) (τ := .publication (door 3))
        (.success bobPick) (Env.cons (Val := CellVal simpleExpr) (x := 3)
          (τ := .publication (door 3)) (.success annPick)
          (Env.cons (Val := CellVal simpleExpr) (x := 2) (τ := .commitment Player.bob (door 3))
            (.success bobPick) (Env.cons (Val := CellVal simpleExpr) (x := 1)
              (τ := .commitment Player.ann (door 3)) (.success annPick)
              (Env.cons (Val := CellVal simpleExpr) (x := 0) (τ := .commitment Player.host (door 3))
                (.success car) (Env.empty (CellVal simpleExpr)))))) := by
  rw [(reveal_success (reveal_success rfl rfl rfl).1 rfl rfl).2, (reveal_success rfl rfl rfl).2]
  rfl

/-- The configuration after the host has committed to its open door. -/
abbrev afterOpenDoor (car annPick bobPick opened : Door 3) :=
  commitSuccessor 5 (goatGuard 3 (.there .here) .here (.there (.there (.there (.there .here)))))
    (afterPicks car annPick bobPick) (some (.success opened))

theorem afterOpenDoor_clean (car annPick bobPick opened : Door 3) :
    (afterOpenDoor car annPick bobPick opened).defaulted = ∅ :=
  (commitSuccessor_defaulted_of_accepted _ _ _ _).trans (afterPicks_clean _ _ _)

/-- The open door is published whatever it hides: the guard that involves the car is not
complete yet. -/
theorem openDoor_published (car annPick bobPick opened : Door 3) :
    (revealSuccessor 6 .here (afterOpenDoor car annPick bobPick opened) true).defaulted = ∅ ∧
      (revealSuccessor 6 .here (afterOpenDoor car annPick bobPick opened) true).state.get .here =
        .success opened := by
  have published := reveal_success (published := 6) (source := .here)
    (afterOpenDoor_clean car annPick bobPick opened) (value := opened)
    (by rw [commit_success (afterPicks_clean car annPick bobPick)]; rfl) rfl
  exact ⟨published.1, by rw [published.2]; rfl⟩

end Vegas.Examples.TwoGuests
