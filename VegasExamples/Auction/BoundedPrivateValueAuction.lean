module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Auction.BoundedPaymentAuction
public import Vegas.Game.Program.AuthenticOpening
public import Vegas.Source.Language.IndependentInputs
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # A bounded auction with private initial values

Two bidders submit sealed bids in the range zero through six. Alice wins ties,
and the winner pays the other bid. True values remain owner-private initial
cells throughout execution. The allocation and payments use the second-price
rule of W. Vickrey, “Counterspeculation, Auctions, and Competitive Sealed
Tenders,” Journal of Finance 16 (1961).
-/

noncomputable section

namespace Vegas.Examples.BoundedPrivateValueAuction

open SourceProgram GameTheory GameTheory.Math.Probability
open CommitRevealAuction (Player)

abbrev Bid := BoundedPaymentAuction.Bid

def roster : Bool ≃ Player where
  toFun value := if value then .bob else .alice
  invFun | .alice => false | .bob => true
  left_inv value := by cases value <;> rfl
  right_inv value := by cases value <;> rfl

def context : SourceCtx Player simpleExpr :=
  [(4, .privateInput .alice (.range 0 6)), (5, .privateInput .bob (.range 0 6))]

def program : SourceProgram Player simpleExpr context ∅ :=
  .commit 0 .alice (by decide) (BoundedPaymentAuction.acceptGuard .alice 0) <|
  .commit 1 .bob (by decide) (BoundedPaymentAuction.acceptGuard .bob 1) <|
  .reveal 2 .alice 0 (by decide) (.there .here) (by decide) <|
  .reveal 3 .bob 1 (by decide) (.there .here) (by decide) <|
  .ret [(.alice, BoundedPaymentAuction.cashExpr 6 .alice (.var 2 (.there .here)) (.var 3 .here)),
    (.bob, BoundedPaymentAuction.cashExpr 6 .bob (.var 2 (.there .here)) (.var 3 .here))]

def initial (types : Player → Bid) : State simpleExpr context :=
  Env.cons (types .alice) (Env.cons (types .bob) (Env.empty (CellVal simpleExpr)))

def values (state : State simpleExpr context) : Player → Bid
  | .alice => state.get .here
  | .bob => state.get (.there .here)

@[simp] theorem values_initial (types : Player → Bid) : values (initial types) = types := by
  funext who
  cases who <;> rfl

theorem initial_values (state : State simpleExpr context) : initial (values state) = state := by
  funext _ _ member
  cases member with
  | here => rfl
  | there member =>
      cases member with
      | here => rfl
      | there member => cases member

def setup (prior : PMF (Player → Bid)) : Setup (Player := Player) (L := simpleExpr) where
  context := context
  namesNodup := by decide
  initialDistribution := prior.map initial
  sealedInputs := ∅
  program := program
  sealedInputs_eq := rfl
  disqualificationTransfers := fun _ => -6

def uniformPrior : PMF (Player → Bid) := uniformLaw _

theorem finiteBindingTypes : program.FiniteBindingTypes :=
  ⟨inferInstance, inferInstance, trivial⟩

instance (prior : PMF (Player → Bid)) : (setup prior).FiniteInitialSupport where
  support_finite := by
    change (prior.map initial).support.Finite
    rw [PMF.support_map]
    exact (Set.toFinite _).image _

def valuation (types : Player → Bid) (outcome : PublicOutcome program) : Player → ℝ :=
  BoundedPaymentAuction.valuation 6 (fun who => (types who).val)
    ⟨outcome.values, outcome.disqualifications⟩

def utility (outcome : (Player → Bid) × PublicOutcome program) : Player → ℝ :=
  program.payoutSumUtility (valuation outcome.1) outcome.2

theorem publicPayouts_eq (outcome : PublicOutcome program) :
    program.publicPayouts outcome =
      [(.alice, BoundedPaymentAuction.cash 6 (outcome.values.get (.there .here))
          (outcome.values.get .here) .alice),
        (.bob, BoundedPaymentAuction.cash 6 (outcome.values.get (.there .here))
          (outcome.values.get .here) .bob)] := by
  change [(Player.alice, evalExpr _ outcome.values), (Player.bob, evalExpr _ outcome.values)] = _
  rw [BoundedPaymentAuction.eval_cashExpr, BoundedPaymentAuction.eval_cashExpr]
  rfl

theorem utility_eq_economic (outcome : (Player → Bid) × PublicOutcome program) (who : Player) :
    utility outcome who =
      CommitRevealAuction.utility (fun player => (outcome.1 player).val) 6
        (CommitRevealAuction.result
          (BoundedPaymentAuction.integerPublication (outcome.2.values.get (.there .here)))
          (BoundedPaymentAuction.integerPublication (outcome.2.values.get .here))) who := by
  unfold utility
  rw [payoutSumUtility_eq]
  unfold publicTransfers
  rw [publicPayouts_eq]
  cases who <;>
    cases aliceEq : (outcome.2.values.get (.there .here) : PublicationResult Bid) <;>
    cases bobEq : (outcome.2.values.get .here : PublicationResult Bid) <;>
    simp only [Env.get] at aliceEq bobEq
  all_goals
    simp [valuation, BoundedPaymentAuction.valuation, BoundedPaymentAuction.cash,
      BoundedPaymentAuction.integerPublication, CommitRevealAuction.utility,
      CommitRevealAuction.result, transferAmount, Env.get, Env.cons, aliceEq, bobEq]
  all_goals split_ifs <;> ring

/-- Uniform values are independent. -/
theorem independentInputs : (setup uniformPrior).IndependentInputs := by
  have law (state : State simpleExpr context) : (setup uniformPrior).initialDistribution state =
      (Fintype.card (Player → Bid) : ENNReal)⁻¹ := by
    conv_lhs => rw [← initial_values state]
    exact (pmf_map_apply_of_injective _ (Function.LeftInverse.injective values_initial) _).trans
      (uniformLaw_apply _)
  intro who first second _
  rw [law, law, law, law]

/-- A bidder's payoff does not depend on the value of the other. -/
theorem failedInputsIrrelevant (prior : PMF (Player → Bid)) :
    (setup prior).FailedInputsIrrelevant values utility := by
  refine Setup.failedInputsIrrelevant_of_own fun who first _ second _ same outcome => ?_
  have own : values first who = values second who := by
    have seen := congrArg SourceObservation.cells same
    cases who with
    | alice => exact Option.some.inj (congrArg (fun cells => cells.get .here) seen)
    | bob => exact Option.some.inj (congrArg (fun cells => cells.get (.there .here)) seen)
  rw [utility_eq_economic, utility_eq_economic]
  cases who <;> simp only [CommitRevealAuction.utility, own]

def alicePolicy : BehavioralPolicy Player.alice program :=
  (fun _ view _ => PMF.pure (some (.success
      ((view.observation.cells.get .here).getD (BoundedPaymentAuction.bid 0)))),
    ((fun h => nomatch h),
      (fun _ _ _ => PMF.pure true, ((fun h => nomatch h), PUnit.unit))))

def bobPolicy : BehavioralPolicy Player.bob program :=
  ((fun h => nomatch h),
    (fun _ view _ => PMF.pure (some (.success
      ((view.observation.cells.get (.there (.there .here))).getD (BoundedPaymentAuction.bid 0)))),
      ((fun h => nomatch h), (fun _ _ _ => PMF.pure true, PUnit.unit))))

def truthful : BehavioralProfile program
  | .alice => alicePolicy
  | .bob => bobPolicy

def finalConfig (types : Player → Bid) (alice bob : Bid) :
    Config Player simpleExpr program.terminalCtx :=
  revealSuccessor 3 (.there .here)
    (revealSuccessor 2 (.there .here)
      (commitSuccessor 1 (BoundedPaymentAuction.acceptGuard .bob 1)
        (commitSuccessor 0 (BoundedPaymentAuction.acceptGuard .alice 0)
          (Config.initial (initial types)) (some (.success alice)))
          (some (.success bob))) true) true

theorem truthful_run_initial (types : Player → Bid) :
    program.run truthful (initial types) =
      PMF.pure (finalConfig types (types .alice) (types .bob)) := by
  simp only [SourceProgram.run, program, truthful, alicePolicy, bobPolicy, initial,
    runFrom, commitKernel, revealKernel, afterCommit, afterReveal, PMF.pure_bind,
    Config.initial_disqualified, Finset.notMem_empty, ↓reduceDIte]
  rw [dite_eq_right (by change Player.bob ∉ (∅ : Finset Player); decide), PMF.pure_bind]
  rw [dite_eq_right (by change Player.alice ∉ (∅ : Finset Player); decide), PMF.pure_bind]
  rw [dite_eq_right (by change Player.bob ∉ (∅ : Finset Player); decide), PMF.pure_bind]
  rfl

theorem truthful_source_distribution (prior : PMF (Player → Bid)) :
    (setup prior).run truthful = prior.map
      (fun types => finalConfig types (types .alice) (types .bob)) := by
  change (prior.map initial).bind (program.run truthful) = _
  rw [PMF.bind_map]
  simp_rw [Function.comp_def, truthful_run_initial]
  exact PMF.bind_pure_comp _ _

theorem eventCount : Vegas.eventCount program = 4 := rfl

theorem wellFormed (prior : PMF (Player → Bid)) : (setup prior).WellFormed where
  initialValues := by
    intro state _ name owner payload cell
    cases cell with
    | there cell => cases cell with
      | there absent => cases absent
  guardsSatisfiable := by
    intro state _
    exact ⟨⟨BoundedPaymentAuction.bid 0, rfl⟩, fun _ _ =>
      ⟨⟨BoundedPaymentAuction.bid 0, rfl⟩, fun _ _ => trivial⟩⟩

end Vegas.Examples.BoundedPrivateValueAuction
