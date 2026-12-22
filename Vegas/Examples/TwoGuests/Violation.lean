module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.TwoGuests.Step

@[expose] public section

/-! # A wrong door is exposed by a later reveal

The host hides the car behind door `0`, the guests pick doors `1` and `2`, and the host opens
door `0`. The open door is published, and play goes on; the reveal of the car then fails.
-/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram GameTheory GameTheory.Math.Probability Player

/-- Door `number`, for the four-door program. -/
def at_ (number : Fin 4) : Door 3 := ⟨(number.val : Int), by
  constructor
  · simp
  · push_cast
    omega⟩

/-- The host opens the door that hides the car; everyone attempts every reveal. -/
def violation : BehavioralProfile (program 3)
  | host => (fun _ _ _ => PMF.pure (some (.success (at_ 0))), (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure (some (.success (at_ 0))), fun _ _ _ => PMF.pure true,
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure true, PUnit.unit)
  | ann => ((fun h => nomatch h), fun _ _ _ => PMF.pure (some (.success (at_ 1))),
      (fun h => nomatch h), fun _ _ _ => PMF.pure true, (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure (some (.success (at_ 1))), (fun h => nomatch h),
      fun _ _ _ => PMF.pure true, (fun h => nomatch h), (fun h => nomatch h), PUnit.unit)
  | bob => ((fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure (some (.success (at_ 2))), (fun h => nomatch h),
      fun _ _ _ => PMF.pure true, (fun h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h), fun _ _ _ => PMF.pure (some (.success (at_ 2))),
      (fun h => nomatch h), fun _ _ _ => PMF.pure true, (fun h => nomatch h), PUnit.unit)

/-- The configuration in which the host's wrong door has been published. -/
abbrev wrongDoor := revealSuccessor 6 .here (afterOpenDoor (at_ 0) (at_ 1) (at_ 2) (at_ 0)) true

abbrev finalsBound := commitSuccessor 8 (finalGuard 3 bob 8 (by simp) (.there .here))
  (commitSuccessor 7 (finalGuard 3 ann 7 (by simp) .here) wrongDoor (some (.success (at_ 1))))
  (some (.success (at_ 2)))

abbrev finalsPublished := revealSuccessor 10 (.there .here)
  (revealSuccessor 9 (.there .here) finalsBound true) true

abbrev terminal := revealSuccessor 11
  (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))
  finalsPublished true

/-- The published doors and the bindings, without the bookkeeping. -/
theorem wrongDoor_state : wrongDoor.state =
    Env.cons (Val := CellVal simpleExpr) (x := 6) (τ := .publication (door 3))
      (.success (at_ 0)) (Env.cons (Val := CellVal simpleExpr) (x := 5)
        (τ := .commitment host (door 3)) (.success (at_ 0))
        (afterPicks (at_ 0) (at_ 1) (at_ 2)).state) := by
  rw [(reveal_success (afterOpenDoor_clean _ _ _ _) (value := at_ 0)
    (by rw [commit_success (afterPicks_clean _ _ _)]; rfl) rfl).2,
    commit_success (afterPicks_clean _ _ _)]

theorem finalsBound_clean : finalsBound.defaulted = ∅ := by
  rw [commitSuccessor_defaulted_of_accepted, commitSuccessor_defaulted_of_accepted]
  exact (openDoor_published _ _ _ _).1

theorem finalsBound_state : finalsBound.state =
    Env.cons (Val := CellVal simpleExpr) (x := 8) (τ := .commitment bob (door 3))
      (.success (at_ 2)) (Env.cons (Val := CellVal simpleExpr) (x := 7)
        (τ := .commitment ann (door 3)) (.success (at_ 1)) wrongDoor.state) := by
  rw [commit_success, commit_success (openDoor_published _ _ _ _).1]
  rw [commitSuccessor_defaulted_of_accepted]
  exact (openDoor_published _ _ _ _).1

theorem annFinal_published : (revealSuccessor 9 (.there .here) finalsBound true).defaulted = ∅ ∧
    (revealSuccessor 9 (.there .here) finalsBound true).state =
      Env.cons (Val := CellVal simpleExpr) (x := 9) (τ := .publication (door 3))
        (.success (at_ 1)) finalsBound.state := by
  refine reveal_success finalsBound_clean ?_ ?_
  · rw [finalsBound_state]; rfl
  · unfold Accepts
    rw [finalsBound_state, wrongDoor_state]
    rfl

theorem bobFinal_published : finalsPublished.defaulted = ∅ ∧ finalsPublished.state =
    Env.cons (Val := CellVal simpleExpr) (x := 10) (τ := .publication (door 3))
      (.success (at_ 2)) (revealSuccessor 9 (.there .here) finalsBound true).state := by
  refine reveal_success annFinal_published.1 ?_ ?_
  · rw [annFinal_published.2, finalsBound_state]; rfl
  · unfold Accepts
    rw [annFinal_published.2, finalsBound_state, wrongDoor_state]
    rfl

/-- The reveal of the car completes the guard of the open door, which rejects it. -/
theorem car_rejected : terminal.defaulted = {host} ∧ terminal.state.get .here = .failure := by
  refine reveal_rejected (value := at_ 0) bobFinal_published.1 ?_ ?_
  · rw [bobFinal_published.2, annFinal_published.2, finalsBound_state, wrongDoor_state,
      afterPicks_state]
    rfl
  · unfold Accepts
    rw [bobFinal_published.2, annFinal_published.2, finalsBound_state, wrongDoor_state,
      afterPicks_state]
    rfl

theorem violation_run :
    (program 3).run violation (Env.empty (CellVal simpleExpr)) = PMF.pure terminal := by
  have picks : (afterPicks (at_ 0) (at_ 1) (at_ 2)).defaulted = ∅ := afterPicks_clean _ _ _
  have opened := (openDoor_published (at_ 0) (at_ 1) (at_ 2) (at_ 0)).1
  refine (runFrom_commit_pure rfl (.success (at_ 0)) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure rfl (.success (at_ 1)) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure rfl (.success (at_ 2)) (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure rfl (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure (reveal_success rfl rfl rfl).1 (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure picks (.success (at_ 0)) (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure (afterOpenDoor_clean _ _ _ _) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure opened (.success (at_ 1)) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure ((commitSuccessor_defaulted_of_accepted _ _ _ _).trans opened)
    (.success (at_ 2)) (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure finalsBound_clean (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure annFinal_published.1 (by intro; rfl)).trans ?_
  exact (runFrom_reveal_pure bobFinal_published.1 (by intro; rfl)).trans rfl

/-- The wrong door and both final doors are published; the car is not. The host has defaulted, and
each guest is paid as if it had found the car. -/
theorem violation_outcome :
    ((program 3).run violation (Env.empty (CellVal simpleExpr))).map (fun final =>
      let outcome := (program 3).publicOutcome final
      (outcome.defaulted,
        (outcome.values.get (.there (.there (.there .here))),
          outcome.values.get (.there (.there .here)),
          outcome.values.get (.there .here), outcome.values.get .here),
        fun who => utility ((), outcome) who)) =
      PMF.pure ({host}, (.success (at_ 0), .success (at_ 1), .success (at_ 2), .failure),
        fun who => match who with | host => 0 | ann => 100 | bob => 100) := by
  rw [violation_run]
  refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
  have opened : ((program 3).publicOutcome terminal).values.get (.there (.there (.there .here))) =
      .success (at_ 0) := by
    change finalsPublished.state.get (.there (.there (.there (.there .here)))) = _
    rw [bobFinal_published.2, annFinal_published.2, finalsBound_state, wrongDoor_state]
    rfl
  have annFinal : ((program 3).publicOutcome terminal).values.get (.there (.there .here)) =
      .success (at_ 1) := by
    change finalsPublished.state.get (.there .here) = _
    rw [bobFinal_published.2, annFinal_published.2]
    rfl
  have bobFinal : ((program 3).publicOutcome terminal).values.get (.there .here) =
      .success (at_ 2) := by
    change finalsPublished.state.get .here = _
    rw [bobFinal_published.2]
    rfl
  have car : ((program 3).publicOutcome terminal).values.get .here = .failure :=
    car_rejected.2
  have defaulted : ((program 3).publicOutcome terminal).defaulted = {host} := car_rejected.1
  refine Prod.ext defaulted (Prod.ext (Prod.ext opened (Prod.ext annFinal
    (Prod.ext bobFinal car))) (funext fun who => ?_))
  have paid (who : Player) (active : who ≠ host) :
      utility ((), (program 3).publicOutcome terminal) who =
        pay (.failure : PublicationResult (Door 3)) (.success (at_ 1)) (.success (at_ 2)) who := by
    unfold utility Setup.transfers
    rw [ite_eq_right (by
      change who ∉ ((program 3).publicOutcome terminal).defaulted
      simp [defaulted, active])]
    have amount := publicTransfers_eq ((program 3).publicOutcome terminal) who
    rw [car, annFinal, bobFinal] at amount
    exact amount
  have exited : utility ((), (program 3).publicOutcome terminal) host = 0 := by
    unfold utility Setup.transfers
    rw [ite_eq_left (by
      change host ∈ ((program 3).publicOutcome terminal).defaulted
      simp [defaulted])]
    simp [setup]
  cases who
  · exact exited
  · exact (paid ann (by decide)).trans (by simp [pay, guestPay, PublicationResult.isFailure])
  · exact (paid bob (by decide)).trans (by simp [pay, guestPay, PublicationResult.isFailure])

end Vegas.Examples.TwoGuests
