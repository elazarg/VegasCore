module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.FiniteEquilibrium
public import Mathlib.Data.FinEnum
public import Lean.Data.Json.Basic
public import Lean.Data.Json.FromToJson.Basic

@[expose] public section

/-! # Export indexed protocol histories, action rows and belief fibers for exact synthesis -/

namespace Tools.FiniteClientTables

open Lean GameTheory.Protocol GameTheory.Protocol.InformationModel

def index {A : Type} [FinEnum A] (a : A) : Nat := (FinEnum.equiv a).val

variable {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E)

abbrev Site := (i : ι) × M.InformationSite i

variable [FinEnum ι] [FinEnum E.History] [FinEnum (Site M)]
  [∀ i (s : M.InformationSite i), FinEnum (M.Choice i s.1)]
  [∀ i (s : M.InformationSite i), FinEnum (M.InformationHistory i s.1)]

/-- The numeric row and action slots used by the callback table and fidelity equations. -/
def actionIndex (a : M.ActionCoordinate) : Nat × Nat :=
  (index (⟨a.1, a.2.1⟩ : Site M), index a.2.2)

/-- A posterior atom uses its position in that site's history fiber. -/
def beliefIndex (v : M.BeliefCoordinate) : Nat × Nat :=
  (index (⟨v.1, v.2.1⟩ : Site M), index v.2.2)

def factors (xs : List (Nat ⊕ M.ActionCoordinate)) : Json :=
  toJson (xs.map fun atom => match atom with
    | .inl c => Json.arr #[toJson "c", toJson c]
    | .inr a => let (r, k) := actionIndex M a
                Json.arr #[toJson "a", toJson r, toJson k])

/-- Export the genuine game at a bounded horizon. Chance and payoff entries are
indices into the caller's common table of rational or isolated algebraic constants. -/
def game [DecidablePred E.terminal] (fuel : Nat) (equilibrium : Bool)
    (chance : ∀ s, {j : ∀ i, Option (E.Action i) // E.Legal s j} → E.State → Nat)
    (payoff : ι → E.History → Nat) : Json :=
  let table : ChanceTable E Nat :=
    ⟨FinEnum.toList ι, FinEnum.nodup_toList, FinEnum.mem_toList, chance⟩
  let histories := FinEnum.toList E.History
  let rows := (FinEnum.toList (Site M)).map fun ⟨i, s⟩ => Json.mkObj
    [("player", toJson (index i)), ("choices", toJson (FinEnum.card (M.Choice i s.1))),
     ("histories", toJson ((FinEnum.toList (M.InformationHistory i s.1)).map
       fun (h : M.InformationHistory i s.1) => index h.1))]
  let reach := histories.map fun h => factors M (M.reachFactors table.players chance h.trace)
  let runs := histories.map fun start => histories.filterMap fun final =>
    (M.continuationFactors table fuel start final).map fun xs =>
      Json.arr #[toJson (index final), factors M xs]
  let payoffs := (FinEnum.toList ι).map fun i => histories.map fun h =>
    Json.arr #[toJson "c", toJson (payoff i h)]
  Json.mkObj [("equilibrium", toJson equilibrium), ("rows", toJson rows), ("reach", toJson reach),
    ("runs", toJson runs), ("payoffs", toJson payoffs)]

end Tools.FiniteClientTables
