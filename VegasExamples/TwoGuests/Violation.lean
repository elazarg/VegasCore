module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.TwoGuests.Program

@[expose] public section

/-! # The host opens a wrong door

The host hides the car behind door `0` and the guests pick doors `1` and `2`. Then it opens
either door `0`, which hides the car, or door `2`, which Bob picked. Ann either publishes her pick
or withholds it. In all four cases the host is disqualified and Bob is paid.
-/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram GameTheory GameTheory.Math.Probability Player

section Steps

variable {Γ : SourceCtx Player simpleExpr} {name published : VarId} {payload : simpleExpr.Ty}
  {owner : Player} {config : Config Player simpleExpr Γ}

/-- A commitment whose active owner submits a fixed result has one successor. A disqualified owner
submits nothing, and `commitSuccessor` then ignores the choice. -/
theorem runFrom_commit_pure {Open : Finset VarId} {fresh : name ∉ Γ.map Prod.fst}
    {guard : SourceGuard simpleExpr Γ owner name payload}
    {next : SourceProgram Player simpleExpr ((name, .commitment owner payload) :: Γ)
      (insert name Open)}
    {profile : BehavioralProfile (.commit name owner fresh guard next)}
    (choice : Option (PublicationResult (simpleExpr.Val payload)))
    (chosen : ∀ active, commitKernel profile (config.view owner) active = PMF.pure choice) :
    runFrom (.commit name owner fresh guard next) profile config =
      runFrom next (afterCommit profile) (commitSuccessor name guard config choice) := by
  rw [runFrom_commit]
  split_ifs with disqualified
  · rw [PMF.pure_bind]
    simp only [commitSuccessor, disqualified, ite_true]
  · exact (congrArg (PMF.bind · _) (chosen disqualified)).trans (PMF.pure_bind _ _)

/-- A reveal whose active owner decides in a fixed way has one successor. -/
theorem runFrom_reveal_pure {Open : Finset VarId} {fresh : published ∉ Γ.map Prod.fst}
    {source : HasVar Γ name (.commitment owner payload)} {unresolved : name ∈ Open}
    {next : SourceProgram Player simpleExpr ((published, .publication payload) :: Γ)
      (Open.erase name)}
    {profile : BehavioralProfile (.reveal published owner name fresh source unresolved next)}
    (attempt : Bool)
    (chosen : ∀ active, revealKernel profile (config.view owner) active = PMF.pure attempt) :
    runFrom (.reveal published owner name fresh source unresolved next) profile config =
      runFrom next (afterReveal profile)
        (revealSuccessor published source config attempt) := by
  rw [runFrom_reveal]
  split_ifs with disqualified
  · rw [PMF.pure_bind]
    simp only [revealSuccessor, disqualified, ite_true]
  · exact (congrArg (PMF.bind · _) (chosen disqualified)).trans (PMF.pure_bind _ _)

end Steps

/-- Door `number`, for the four-door program. -/
def at_ (number : Fin 4) : Door 3 := ⟨(number.val : Int), by
  constructor
  · simp
  · push_cast
    omega⟩

/-- The host opens the given door. Ann attempts to publish her pick or withholds it, as the Boolean
says, and every other reveal is attempted. -/
def violation (annReveals : Bool) (opened : Fin 4) : BehavioralProfile (program 3)
  | host => (fun _ _ _ => PMF.pure (some (.success (at_ 0))), (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure (some (.success (at_ opened))), fun _ _ _ => PMF.pure true,
      (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure true, PUnit.unit)
  | ann => ((fun h => nomatch h), fun _ _ _ => PMF.pure (some (.success (at_ 1))),
      (fun h => nomatch h), fun _ _ _ => PMF.pure annReveals, (fun h => nomatch h),
      (fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure (some (.success (at_ 1))), (fun h => nomatch h),
      fun _ _ _ => PMF.pure true, (fun h => nomatch h), (fun h => nomatch h), PUnit.unit)
  | bob => ((fun h => nomatch h), (fun h => nomatch h),
      fun _ _ _ => PMF.pure (some (.success (at_ 2))), (fun h => nomatch h),
      fun _ _ _ => PMF.pure true, (fun h => nomatch h), (fun h => nomatch h),
      (fun h => nomatch h), fun _ _ _ => PMF.pure (some (.success (at_ 2))),
      (fun h => nomatch h), fun _ _ _ => PMF.pure true, (fun h => nomatch h), PUnit.unit)

/-- The configuration after the reveal of the open door. -/
def doorOpened (annReveals : Bool) (opened : Fin 4) :=
  let hidden := commitSuccessor 0 (anyDoor 3 host 0)
    (Config.initial (Env.empty (CellVal simpleExpr))) (some (.success (at_ 0)))
  let annBound := commitSuccessor 1 (anyDoor 3 ann 1) hidden (some (.success (at_ 1)))
  let bobBound := commitSuccessor 2 (anyDoor 3 bob 2) annBound (some (.success (at_ 2)))
  let annPicked := revealSuccessor 3 (.there .here) bobBound annReveals
  let bobPicked := revealSuccessor 4 (.there .here) annPicked true
  let chosen := commitSuccessor 5 (goatGuard 3 (.there .here) .here
    (.there (.there (.there (.there .here))))) bobPicked (some (.success (at_ opened)))
  revealSuccessor 6 .here chosen true

/-- The configuration at the end of the run. -/
def terminal (annReveals : Bool) (opened : Fin 4) :
    Config Player simpleExpr (program 3).terminalCtx :=
  let annFinal := commitSuccessor 7 (finalGuard 3 ann 7 (by simp) .here)
    (doorOpened annReveals opened) (some (.success (at_ 1)))
  let bobFinal := commitSuccessor 8 (finalGuard 3 bob 8 (by simp) (.there .here)) annFinal
    (some (.success (at_ 2)))
  let annShown := revealSuccessor 9 (.there .here) bobFinal true
  let bobShown := revealSuccessor 10 (.there .here) annShown true
  revealSuccessor 11
    (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))
    bobShown true

theorem violation_run (annReveals : Bool) (opened : Fin 4) :
    (program 3).run (violation annReveals opened) (Env.empty (CellVal simpleExpr)) =
      PMF.pure (terminal annReveals opened) := by
  refine (runFrom_commit_pure (some (.success (at_ 0))) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure (some (.success (at_ 1))) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure (some (.success (at_ 2))) (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure annReveals (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure true (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure (some (.success (at_ opened))) (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure true (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure (some (.success (at_ 1))) (by intro; rfl)).trans ?_
  refine (runFrom_commit_pure (some (.success (at_ 2))) (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure true (by intro; rfl)).trans ?_
  refine (runFrom_reveal_pure true (by intro; rfl)).trans ?_
  exact (runFrom_reveal_pure true (by intro; rfl)).trans rfl

/-- The public results of the open door, the two final doors and the car, in this order. -/
def results (outcome : PublicOutcome (program 3)) :
    PublicationResult (Door 3) × PublicationResult (Door 3) × PublicationResult (Door 3) ×
      PublicationResult (Door 3) :=
  (outcome.values.get (.there (.there (.there .here))), outcome.values.get (.there (.there .here)),
    outcome.values.get (.there .here), outcome.values.get .here)

/-- Opening the door that hides the car succeeds, and the reveal of the car then fails. Opening
Bob's pick fails at once. Either way the host is disqualified, whether or not Ann published her
pick. -/
theorem terminal_outcome : ∀ (annReveals : Bool) (opened : Fin 4), opened = 0 ∨ opened = 2 →
    ((program 3).publicOutcome (terminal annReveals opened)).disqualified =
        (if annReveals then {host} else {ann, host}) ∧
      results ((program 3).publicOutcome (terminal annReveals opened)) =
        (if opened = 0 then .success (at_ 0) else .failure,
          if annReveals then .success (at_ 1) else .failure, .success (at_ 2), .failure) := by
  decide +kernel

theorem terminal_utility (annReveals : Bool) (opened : Fin 4) (wrong : opened = 0 ∨ opened = 2)
    (who : Player) :
    utility ((), (program 3).publicOutcome (terminal annReveals opened)) who =
      match who with
      | host => 0
      | ann => if annReveals then 100 else 0
      | bob => 100 := by
  obtain ⟨disqualified, shown⟩ := terminal_outcome annReveals opened wrong
  generalize (program 3).publicOutcome (terminal annReveals opened) = outcome at disqualified shown
  simp only [results, Prod.mk.injEq] at shown
  obtain ⟨-, annFinal, bobFinal, car⟩ := shown
  have disqualified_utility (member : who ∈ outcome.disqualified) :
    utility ((), outcome) who = 0 := by
    unfold utility Setup.transfers
    exact (ite_eq_left member).trans (by simp [setup])
  have paid (active : who ∉ outcome.disqualified) :
      utility ((), outcome) who = pay (outcome.values.get .here)
        (outcome.values.get (.there (.there .here))) (outcome.values.get (.there .here)) who := by
    unfold utility Setup.transfers
    exact (ite_eq_right active).trans (publicTransfers_eq outcome who)
  rw [annFinal, bobFinal, car] at paid
  rw [disqualified] at disqualified_utility paid
  cases who <;> cases annReveals <;>
    simp_all [pay, guestPay, PublicationResult.isFailure]

/-- The host is disqualified in every case and receives nothing. Bob is paid even when Ann withheld
her pick, because only the clause that reads her pick is discharged. -/
theorem violation_outcome (annReveals : Bool) (opened : Fin 4) (wrong : opened = 0 ∨ opened = 2) :
    ((program 3).run (violation annReveals opened) (Env.empty (CellVal simpleExpr))).map
        (fun final =>
          let outcome := (program 3).publicOutcome final
          (outcome.disqualified, results outcome, fun who => utility ((), outcome) who)) =
      PMF.pure (if annReveals then {host} else {ann, host},
        (if opened = 0 then .success (at_ 0) else .failure,
          if annReveals then .success (at_ 1) else .failure, .success (at_ 2), .failure),
        fun who => match who with
          | host => 0
          | ann => if annReveals then 100 else 0
          | bob => 100) := by
  rw [violation_run]
  rw [PMF.pure_map]
  obtain ⟨disqualified, shown⟩ := terminal_outcome annReveals opened wrong
  simp only [disqualified, shown, terminal_utility annReveals opened wrong]

end Vegas.Examples.TwoGuests
