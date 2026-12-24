module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Setup
public import Vegas.Game.ConditionedSourceBayes
public import Vegas.Source.Exclusion

@[expose] public section

/-! # A common private initial bit in a genuine two-player source game

Each player initially observes its own private copy of one common bit. Both
players subsequently make fresh Boolean commitments and reveal them, with the
Odds–Evens settlement. The bit is never inserted into a public observation.
-/

noncomputable section

namespace Vegas.Examples.CorrelatedInitialBits

open SourceProgram GameTheory.Protocol GameTheory.Math.Probability
open scoped ENNReal

abbrev Player := Bool

def context : SourceCtx Player simpleExpr :=
  [(0, .privateInput false .bool), (1, .privateInput true .bool)]

def sourceState (first second : Bool) : State simpleExpr context :=
  Env.cons first (Env.cons second (Env.empty _))

def sourceInitial (bit : Bool) := sourceState bit bit

def program : SourceProgram Player simpleExpr context ∅ :=
  .commit 2 false (by decide) (OddsEvens.acceptGuard false 2) <|
  .commit 3 true (by decide) (OddsEvens.acceptGuard true 3) <|
  .reveal 4 false 2 (by decide) (.there .here) (by decide) <|
  .reveal 5 true 3 (by decide) (.there .here) (by decide) <|
  .ret [(false, OddsEvens.cashExpr false (.var 4 (.there .here)) (.var 5 .here)),
    (true, OddsEvens.cashExpr true (.var 4 (.there .here)) (.var 5 .here))]

def setup : Setup (Player := Player) (L := simpleExpr) where
  context := context
  namesNodup := by decide
  initialDistribution := mix (1 / 2) (by norm_num) (by norm_num)
    (PMF.pure (sourceInitial false)) (PMF.pure (sourceInitial true))
  obligations := ∅
  program := program
  accounts := rfl
  exitTransfers := fun _ => 0

def signal (initial : State simpleExpr context) : Bool := initial.get .here

theorem sourceState_eq_iff (first second otherFirst otherSecond : Bool) :
    sourceState first second = sourceState otherFirst otherSecond ↔
      first = otherFirst ∧ second = otherSecond := by
  constructor
  · intro same
    exact ⟨congrArg (fun state : State simpleExpr context => state.get .here) same,
      congrArg (fun state : State simpleExpr context => state.get (.there .here)) same⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem sourceState_exists (initial : State simpleExpr context) :
    ∃ first second, sourceState first second = initial := by
  refine ⟨initial.get .here, initial.get (.there .here), ?_⟩
  funext name kind cell
  cases cell with
  | here => rfl
  | there cell =>
      cases cell with
      | here => rfl
      | there cell => cases cell

private theorem pure_sourceState_apply (first second otherFirst otherSecond : Bool) :
    (PMF.pure (sourceState otherFirst otherSecond)) (sourceState first second) =
      if first = otherFirst ∧ second = otherSecond then 1 else 0 := by
  classical
  by_cases same : first = otherFirst ∧ second = otherSecond
  · have states := (sourceState_eq_iff first second otherFirst otherSecond).mpr same
    have atom := (congrArg (fun state =>
      (PMF.pure (sourceState otherFirst otherSecond)) state) states).trans
        (PMF.pure_apply_self _)
    exact atom.trans (ite_eq_left same).symm
  · have different : sourceState first second ≠ sourceState otherFirst otherSecond :=
      fun states => same ((sourceState_eq_iff first second otherFirst otherSecond).mp states)
    exact (PMF.pure_apply_of_ne _ _ different).trans (ite_eq_right same).symm

theorem initialDistribution_apply (first second : Bool) :
    setup.initialDistribution (sourceState first second) = if first = second then 1 / 2 else 0 := by
  classical
  calc
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        (PMF.pure (sourceInitial false)) (sourceState first second) +
      ENNReal.ofReal (1 - 1 / 2 : ℝ) *
        (PMF.pure (sourceInitial true)) (sourceState first second) := rfl
    _ = ENNReal.ofReal (1 / 2 : ℝ) *
        (if first = false ∧ second = false then 1 else 0) +
      ENNReal.ofReal (1 - 1 / 2 : ℝ) *
        (if first = true ∧ second = true then 1 else 0) :=
      congrArg₂ (fun x y => ENNReal.ofReal (1 / 2 : ℝ) * x +
        ENNReal.ofReal (1 - 1 / 2 : ℝ) * y)
        (pure_sourceState_apply first second false false)
        (pure_sourceState_apply first second true true)
    _ = _ := by
      have half : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      cases first <;> cases second <;> norm_num [half]

theorem initialDistribution_support (initial : State simpleExpr context)
    (member : initial ∈ setup.initialDistribution.support) :
    ∃ bit, sourceInitial bit = initial := by
  obtain ⟨first, second, rfl⟩ := sourceState_exists initial
  have same : first = second := by
    by_contra different
    have nonzero := (PMF.mem_support_iff _ _).mp member
    exact nonzero ((initialDistribution_apply first second).trans (ite_eq_right different))
  subst second
  exact ⟨first, rfl⟩

theorem signal_supported (bit : Bool) : bit ∈ (setup.initialDistribution.map signal).support := by
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨sourceInitial bit, ?_, rfl⟩
  rw [PMF.mem_support_iff]
  change setup.initialDistribution (sourceState bit bit) ≠ 0
  exact ne_of_eq_of_ne (initialDistribution_apply bit bit) (by norm_num)

instance : setup.FiniteInitialSupport where
  support_finite := (Set.finite_range sourceInitial).subset fun initial member =>
    initialDistribution_support initial member

theorem finiteBindingTypes : program.FiniteBindingTypes :=
  ⟨inferInstance, inferInstance, trivial⟩

instance : Finite setup.intendedProtocol.History := setup.intended_finite_history finiteBindingTypes

theorem wellFormed : setup.WellFormed where
  initialValues := by
    intro initial _ name owner payload cell
    cases cell with
    | there cell =>
        cases cell with
        | there cell => cases cell
  guardsSatisfiable := by
    intro initial _
    exact ⟨⟨false, rfl⟩, fun _ _ => ⟨⟨false, rfl⟩, fun _ _ => trivial⟩⟩

end Vegas.Examples.CorrelatedInitialBits
