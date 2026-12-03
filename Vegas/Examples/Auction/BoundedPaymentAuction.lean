module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple
public import Vegas.Game.ProgramPaymentNash
public import Vegas.Examples.Auction.CommitRevealAuction

@[expose] public section

/-! # A bounded auction whose transfers are executable instructions

Reports range from zero through six. The program evaluates a finite table of
second-price transfers, including an integer withholding charge. Valuation is
separate from cash. Conditional withholding prevents dominant truthful reporting
for every integer charge, even though transfers are evaluated by the program.
-/

noncomputable section

namespace Vegas.Examples.BoundedPaymentAuction

open SourceProgram GameTheory GameTheory.Math.Probability
open CommitRevealAuction (Player)

abbrev Bid := Val (.range 0 6)

def bid (index : Fin 7) : Bid :=
  ⟨index.val, by have := index.isLt; constructor <;> omega⟩

instance : Inhabited Bid := ⟨bid 0⟩

def publications : List (PublicationResult Bid) :=
  .failure :: (List.finRange 7).map (fun index => .success (bid index))

private theorem mem_publications (value : PublicationResult Bid) : value ∈ publications := by
  cases value with
  | failure => exact List.mem_cons_self
  | success value =>
      obtain ⟨value, bounds⟩ := value
      change (0 : Int) ≤ value ∧ value ≤ 6 at bounds
      obtain ⟨lower, upper⟩ := bounds
      let index : Fin 7 := ⟨value.toNat, by omega⟩
      have same : bid index = (⟨value, by constructor <;> omega⟩ : Bid) := by
        apply Subtype.ext
        simp only [bid, index]
        omega
      exact List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨index, List.mem_finRange _, congrArg PublicationResult.success same⟩)

def publicLiteral {Γ : CtxSimple} : PublicationResult Bid → Expr Γ (.result (.range 0 6))
  | .failure => .failure
  | .success value => .success (.constRange value)

private theorem eval_publicLiteral {Γ : CtxSimple} (env : PlainEnv Γ)
    (value : PublicationResult Bid) : evalExpr (publicLiteral value) env = value := by
  cases value <;> rfl

def tableExpr {α : Type} {Γ : CtxSimple} (test : α → Expr Γ .bool)
    (amount : α → Int) : List α → Expr Γ .int
  | [] => .constInt 0
  | key :: rest => .ite (test key) (.constInt (amount key)) (tableExpr test amount rest)

private theorem eval_tableExpr {α : Type} [DecidableEq α] {Γ : CtxSimple}
    (test : α → Expr Γ .bool) (amount : α → Int) (env : PlainEnv Γ)
    (keys : List α) (actual : α)
    (correct : ∀ key ∈ keys, evalExpr (test key) env = decide (key = actual))
    (member : actual ∈ keys) : evalExpr (tableExpr test amount keys) env = amount actual := by
  induction keys with
  | nil => cases member
  | cons key rest ih =>
      change (if evalExpr (test key) env then amount key
        else evalExpr (tableExpr test amount rest) env) = amount actual
      rw [correct key (by simp)]
      by_cases same : key = actual
      · simp [same]
      · have later : actual ∈ rest := (List.mem_cons.mp member).resolve_left (Ne.symm same)
        simp only [same, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih (fun selected selectedMember => correct selected (by simp [selectedMember])) later

/-- Signed receipts in an auction with an external seller; ties favor Alice. -/
def cash (penalty : Int) (alice bob : PublicationResult Bid) : Player → Int
  | .alice => match alice with
    | .failure => -penalty
    | .success a => match bob with
      | .failure => 0
      | .success b => if b.val ≤ a.val then -b.val else 0
  | .bob => match bob with
    | .failure => -penalty
    | .success b => match alice with
      | .failure => 0
      | .success a => if a.val < b.val then -a.val else 0

def cashExpr {Γ : CtxSimple} (penalty : Int) (who : Player)
    (alice bob : Expr Γ (.result (.range 0 6))) : Expr Γ .int :=
  tableExpr (fun pair => .andBool (.eq (publicLiteral pair.1) alice)
    (.eq (publicLiteral pair.2) bob)) (fun pair => cash penalty pair.1 pair.2 who)
    (publications.product publications)

theorem eval_cashExpr {Γ : CtxSimple} (penalty : Int) (who : Player)
    (alice bob : Expr Γ (.result (.range 0 6))) (env : PlainEnv Γ) :
    evalExpr (cashExpr penalty who alice bob) env =
      cash penalty (evalExpr alice env) (evalExpr bob env) who := by
  unfold cashExpr
  apply eval_tableExpr (actual := (evalExpr alice env, evalExpr bob env))
  · intro pair _
    change (decide (evalExpr (publicLiteral pair.1) env = evalExpr alice env) &&
      decide (evalExpr (publicLiteral pair.2) env = evalExpr bob env)) = _
    simp only [eval_publicLiteral]
    by_cases first : pair.1 = evalExpr alice env <;>
      by_cases second : pair.2 = evalExpr bob env <;> simp_all [Prod.ext_iff]
  · exact List.mem_product.mpr ⟨mem_publications _, mem_publications _⟩

def acceptGuard {Γ : SourceCtx Player simpleExpr} (who : Player) (name : VarId) :
    SourceGuard simpleExpr Γ who name (.range 0 6) where
  schema := []
  schemaNames := by decide
  subjectFresh := by simp
  code := .constBool true
  reads := fun h => nomatch h

/-- The terminal instructions compute the actual second-price receipts. -/
def program (penalty : Int) : SourceProgram Player simpleExpr [] ∅ :=
  .commit 0 .alice (by decide) (acceptGuard .alice 0) <|
  .commit 1 .bob (by decide) (acceptGuard .bob 1) <|
  .reveal 2 .alice 0 (by decide) (.there .here) (by decide) <|
  .reveal 3 .bob 1 (by decide) (.there .here) (by decide) <|
  .ret [(.alice, cashExpr penalty .alice (.var 2 (.there .here)) (.var 3 .here)),
    (.bob, cashExpr penalty .bob (.var 2 (.there .here)) (.var 3 .here))]

def setup (penalty : Int) : Setup (Player := Player) (L := simpleExpr) where
  context := []
  namesNodup := by decide
  initialDistribution := PMF.pure (Env.empty (CellVal simpleExpr))
  obligations := ∅
  program := program penalty
  accounts := rfl
  exitTransfers := fun _ => -penalty

instance (penalty : Int) : (setup penalty).FiniteInitialSupport where
  support_finite := by
    change (PMF.pure _).support.Finite
    simp

def integerPublication : PublicationResult Bid → PublicationResult Int
  | .failure => .failure
  | .success value => .success value.val

/-- Allocation value has no monetary component; the program supplies all cash. -/
def valuation (penalty : Int) (values : Player → ℝ)
    (outcome : PublicOutcome (program penalty)) : Player → ℝ
  | .alice => match (outcome.values.get (.there .here) : PublicationResult Bid) with
    | .failure => 0
    | .success a => match (outcome.values.get .here : PublicationResult Bid) with
      | .failure => values .alice
      | .success b => if b.val ≤ a.val then values .alice else 0
  | .bob => match (outcome.values.get .here : PublicationResult Bid) with
    | .failure => 0
    | .success b => match (outcome.values.get (.there .here) : PublicationResult Bid) with
      | .failure => values .bob
      | .success a => if a.val < b.val then values .bob else 0

/-- Alice reports a bounded value and discloses it. -/
def alicePolicy (penalty : Int) (report : Bid) :
    BehavioralPolicy Player.alice (program penalty) :=
  (fun _ _ _ => PMF.pure (some (.success report)),
    ((fun h => nomatch h),
      (fun _ _ _ => PMF.pure true, ((fun h => nomatch h), PUnit.unit))))

/-- Bob reports four and reveals exactly when Alice publishes five. -/
def bobPolicy (penalty : Int) : BehavioralPolicy Player.bob (program penalty) :=
  ((fun h => nomatch h),
    (fun _ _ _ => PMF.pure (some (.success (bid 4))),
      ((fun h => nomatch h),
        (fun _ view _ => PMF.pure (match view.observation.cells.get .here with
          | .failure => false
          | .success report => decide (report = bid 5)), PUnit.unit))))

end Vegas.Examples.BoundedPaymentAuction
