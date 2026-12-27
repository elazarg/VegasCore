module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Finite.AssessmentCertificate
public import Tools.FiniteClientRows

@[expose] public section

/-! # Loading and checking rational assessment witnesses against a finite ledger protocol -/

namespace Tools.FiniteClientWitness

open Lean GameTheory.Protocol GameTheory.Protocol.InformationModel FiniteClientTables

def rational (j : Json) : Except String ℚ := do
  if let .num _ := j then return (← j.getInt? : Int)
  FiniteClientRows.rational j

structure SubmittedRow where
  action : Array ℚ
  belief : Array ℚ
  order : Array ℕ
  weight : Array ℚ
  minimum : ℕ

def SubmittedRow.parse (row : Json) : Except String SubmittedRow := do
  let rationals (field : String) := do
    (← (← row.getObjVal? field).getArr?).mapM rational
  return ⟨← rationals "action", ← rationals "belief",
    ← (← (← row.getObjVal? "order").getArr?).mapM Json.getNat?, ← rationals "weight",
    ← (← row.getObjVal? "minimum").getNat?⟩

def vector {A B : Type} [FinEnum A] (xs : Array B) (h : xs.size = FinEnum.card A) (a : A) : B :=
  xs[Fin.cast h.symm (FinEnum.equiv a)]

variable {ι K : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [FinEnum (Site M)] [∀ i (s : M.InformationSite i), FinEnum (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), FinEnum (M.InformationHistory i s.1)]

/-- Decode a game entry in the same site, action and history order as the table exporter. -/
def decode (entry : Json) : Except String (M.RationalAssessmentWitness) := do
  let rows ← (← entry.getArr?).mapM SubmittedRow.parse
  if count : rows.size = FinEnum.card (Site M) then
    let atSite := vector (A := Site M) rows count
    if sizes : ∀ s : Site M,
        (atSite s).action.size = FinEnum.card (M.Choice s.1 s.2.1) ∧
        (atSite s).belief.size = FinEnum.card (M.InformationHistory s.1 s.2.1) ∧
        (atSite s).order.size = FinEnum.card (M.Choice s.1 s.2.1) ∧
        (atSite s).weight.size = FinEnum.card (M.Choice s.1 s.2.1) then
      return {
        action := fun ⟨i, s, c⟩ => vector _ (sizes ⟨i, s⟩).1 c
        belief := fun ⟨i, s, h⟩ => vector _ (sizes ⟨i, s⟩).2.1 h
        order := fun ⟨i, s, c⟩ => vector _ (sizes ⟨i, s⟩).2.2.1 c
        weight := fun ⟨i, s, c⟩ => vector _ (sizes ⟨i, s⟩).2.2.2 c
        minimum := fun i s => (atSite ⟨i, s⟩).minimum }
    throw "assessment witness has the wrong action or history dimensions"
  throw "assessment witness has the wrong number of decision sites"

variable [FinEnum ι] [∀ i, Fintype (M.InformationSite i)]
  [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
  [DecidableEq M.ActionCoordinate]

/-- A checked game entry contains the evidence for the ledger equilibrium theorem.
The chance and payoff tables come from the caller's game. -/
def check (table : ChanceTable E K) (value : K → ℚ) (fuel : ℕ) (payoff : ι → E.History → ℚ)
    (entry : Json) : Except String
      {w : M.RationalAssessmentWitness // w.Valid M table value fuel payoff} := do
  let w ← decode M entry
  if h : w.Valid M table value fuel payoff then return ⟨w, h⟩
  throw "assessment fails normalization, common tremble beliefs, or a pure one-shot comparison"

end Tools.FiniteClientWitness
