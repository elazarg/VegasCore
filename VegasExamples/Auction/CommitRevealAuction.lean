module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple
public import Vegas.Source.Choice.ValueBinding
public import GameTheory.Core.Response

@[expose] public section

/-! # Conditional withholding refutes dominant truthful bidding

Two bidders commit before either bid is revealed. Alice reveals first. The
second-price settlement ignores withheld bids and charges each withholding
bidder a forfeiture to an external seller. Bob can condition his disclosure on
Alice's public report. This source-level counterexample uses value-only
commitments and utilities of public results, for every forfeiture amount.
-/

noncomputable section

namespace Vegas.Examples.CommitRevealAuction

open SourceProgram GameTheory GameTheory.Math.Probability

inductive Player where
  | alice
  | bob
  deriving DecidableEq, Fintype

def acceptGuard {Γ : SourceCtx Player simpleExpr} (who : Player) (name : VarId) :
    SourceGuard simpleExpr Γ who name .int :=
  .single {
    schema := []
    schemaNames := by decide
    subjectFresh := by simp
    code := .constBool true
    reads := fun h => nomatch h }

/-- Both bids are bound before Alice and then Bob choose whether to disclose. -/
def program : SourceProgram Player simpleExpr [] ∅ :=
  .commit 0 .alice (by decide) (acceptGuard .alice 0) <|
  .commit 1 .bob (by decide) (acceptGuard .bob 1) <|
  .reveal 2 .alice 0 (by decide) (.there .here) (by decide) <|
  .reveal 3 .bob 1 (by decide) (.there .here) (by decide) <|
  .ret []

def setup : Setup (Player := Player) (L := simpleExpr) where
  context := []
  namesNodup := by decide
  initialDistribution := PMF.pure (Env.empty (CellVal simpleExpr))
  obligations := ∅
  program := program
  accounts := rfl
  exitTransfers := fun _ => 0

/-- Alice binds the supplied report and always discloses it. -/
def alicePolicy (report : Int) : BehavioralPolicy Player.alice program :=
  (fun _ _ _ => PMF.pure (some (.success report)),
    ((fun h => nomatch h),
      (fun _ _ _ => PMF.pure true, ((fun h => nomatch h), PUnit.unit))))

/-- Bob binds 4 and discloses precisely when Alice's public report is 5. -/
def bobPolicy : BehavioralPolicy Player.bob program :=
  ((fun h => nomatch h),
    (fun _ _ _ => PMF.pure (some (.success 4)),
      ((fun h => nomatch h),
        (fun _ view _ => PMF.pure (match view.observation.cells.get .here with
          | .failure => false
          | .success bid => decide (bid = (5 : Int))),
          PUnit.unit))))

def aliceStrategy (report : Int) : ValueBindingPolicy Player.alice program :=
  ⟨alicePolicy report, by simp [ValueBinding, program, alicePolicy]⟩

def bobStrategy : ValueBindingPolicy Player.bob program :=
  ⟨bobPolicy, by simp [ValueBinding, program, bobPolicy]⟩

def profile (report : Int) : Profile setup.valueBindingGame.sig := fun
  | .alice => aliceStrategy report
  | .bob => bobStrategy

def result (alice bob : PublicationResult Int) : PublicOutcome program :=
  ⟨Env.cons bob (Env.cons alice (Env.empty simpleExpr.Val)),
    ⟨[if bob.isFailure then some Player.bob else none,
      if alice.isFailure then some Player.alice else none, none, none]⟩⟩

/-- Net utility for a second-price sale, breaking ties toward Alice. A bidder
who withholds pays the forfeiture to the seller, with no transfer to the other
bidder. Values are exogenous analysis parameters, not chosen reports. -/
def utility (values : Player → ℝ) (forfeiture : ℝ)
    (outcome : PublicOutcome program) : Player → ℝ
  | .alice => match (outcome.values.get (.there .here) : PublicationResult Int) with
    | .failure => -forfeiture
    | .success a => match (outcome.values.get .here : PublicationResult Int) with
      | .failure => values .alice
      | .success b => if b ≤ a then values .alice - b else 0
  | .bob => match (outcome.values.get .here : PublicationResult Int) with
    | .failure => -forfeiture
    | .success b => match (outcome.values.get (.there .here) : PublicationResult Int) with
      | .failure => values .bob
      | .success a => if a < b then values .bob - a else 0

abbrev bound (report : Int) :=
  commitSuccessor 1 (acceptGuard Player.bob 1)
    (commitSuccessor 0 (acceptGuard Player.alice 0)
      (Config.initial (Env.empty (CellVal simpleExpr))) (some (.success report)))
    (some (.success 4))

abbrev disclosed (report : Int) :=
  revealSuccessor 2 (.there .here) (bound report) true

abbrev finished (report : Int) :=
  revealSuccessor 3 (.there .here) (disclosed report) (decide (report = 5))

theorem play_truthful :
    setup.valueBindingGame.play (profile 5) = PMF.pure (result (.success 5) (.success 4)) := by
  calc
    _ = (PMF.pure (finished 5)).map (publicOutcome program) := by
      simp only [Setup.publicRun, Setup.run, setup, valueBindingProfile,
        profile, aliceStrategy, bobStrategy, alicePolicy, bobPolicy, SourceProgram.run,
        program, runFrom, commitKernel, revealKernel, afterCommit, afterReveal,
        Config.initial_disqualified, Finset.notMem_empty, ↓reduceDIte, PMF.pure_bind]
      rw [dite_eq_right (by decide), PMF.pure_bind]
      rw [dite_eq_right (by decide), PMF.pure_bind]
      rw [dite_eq_right (by decide), PMF.pure_bind]
      rfl
    _ = _ := PMF.pure_map _ _

theorem play_misreport :
    setup.valueBindingGame.play (profile 6) = PMF.pure (result (.success 6) .failure) := by
  calc
    _ = (PMF.pure (finished 6)).map (publicOutcome program) := by
      simp only [Setup.publicRun, Setup.run, setup, valueBindingProfile,
        profile, aliceStrategy, bobStrategy, alicePolicy, bobPolicy, SourceProgram.run,
        program, runFrom, commitKernel, revealKernel, afterCommit, afterReveal,
        Config.initial_disqualified, Finset.notMem_empty, ↓reduceDIte, PMF.pure_bind]
      rw [dite_eq_right (by decide), PMF.pure_bind]
      rw [dite_eq_right (by decide), PMF.pure_bind]
      rw [dite_eq_right (by decide), PMF.pure_bind]
      rfl
    _ = _ := PMF.pure_map _ _

theorem update_profile (before after : Int) :
    Profile.update (profile before) .alice (aliceStrategy after) = profile after := by
  funext who
  cases who <;> simp [profile, Profile.update]

/-- Alice's exact payoffs against the same selective publication policy. -/
theorem truthful_and_misreport_payoffs (values : Player → ℝ) (forfeiture : ℝ)
    (valuation : values .alice = 5) :
    expectedUtility (utility values forfeiture) Player.alice
        (setup.valueBindingGame.play (profile 5)) = 1 ∧
      expectedUtility (utility values forfeiture) Player.alice
        (setup.valueBindingGame.play (profile 6)) = 5 := by
  rw [play_truthful, play_misreport, expectedUtility_pure, expectedUtility_pure]
  norm_num [utility, result, Env.get, Env.cons, valuation]

/-- The witness keeps the same opponent policy and improves utility from 1 to 5. -/
theorem profitable_misreport (values : Player → ℝ) (forfeiture : ℝ)
    (valuation : values .alice = 5) :
    expectedUtility (utility values forfeiture) Player.alice
        (setup.valueBindingGame.play (profile 5)) <
      expectedUtility (utility values forfeiture) Player.alice
        (setup.valueBindingGame.play (profile 6)) := by
  obtain ⟨truthful, misreport⟩ := truthful_and_misreport_payoffs values forfeiture valuation
  rw [truthful, misreport]
  norm_num

/-- Truthful binding and disclosure is not dominant, for any withholding penalty. -/
theorem truthful_not_dominant (values : Player → ℝ) (forfeiture : ℝ)
    (valuation : values .alice = 5) :
    ¬ IsDominant setup.valueBindingGame (euPreference (utility values forfeiture))
      Player.alice (aliceStrategy 5) := by
  intro dominant
  have bound := dominant (aliceStrategy 6) (profile 5)
  rw [update_profile, update_profile] at bound
  have real := (euPreference_iff _ _ _ _ (by rw [play_truthful]; exact payoffIntegrable_pure _ _)
    (by rw [play_misreport]; exact payoffIntegrable_pure _ _)).mp bound
  exact (not_le_of_gt (profitable_misreport values forfeiture valuation)) real

universe uStrategy uOutcome

/-- Every translation preserving Alice's utility at source profiles preserves
this failure of dominance. This quantifies over translations and target games,
but does not forbid changing the source settlement or disclosure order. -/
theorem translated_truthful_not_dominant
    (values : Player → ℝ) (forfeiture : ℝ) (valuation : values .alice = 5)
    (target : GameForm.{0, uStrategy, uOutcome} Player)
    (compile : (who : Player) → setup.valueBindingGame.sig.Strategy who →
      target.sig.Strategy who)
    (targetUtility : target.sig.Outcome → Player → ℝ)
    (preserves : ∀ players : Profile setup.valueBindingGame.sig,
      expectedUtility targetUtility Player.alice (target.play (Profile.map compile players)) =
        expectedUtility (utility values forfeiture) Player.alice
          (setup.valueBindingGame.play players))
    (targetIntegrable : ∀ players : Profile setup.valueBindingGame.sig,
      UtilityIntegrable targetUtility Player.alice (target.play (Profile.map compile players))) :
    ¬ IsDominant target (euPreference targetUtility) Player.alice
      (compile Player.alice (aliceStrategy 5)) := by
  intro dominant
  have bound := dominant (compile Player.alice (aliceStrategy 6))
    (Profile.map compile (profile 5))
  rw [← Profile.map_update, ← Profile.map_update] at bound
  have real := (euPreference_iff _ _ _ _ (targetIntegrable _) (targetIntegrable _)).mp bound
  rw [preserves, preserves, update_profile, update_profile] at real
  exact (not_le_of_gt (profitable_misreport values forfeiture valuation)) real

end Vegas.Examples.CommitRevealAuction
