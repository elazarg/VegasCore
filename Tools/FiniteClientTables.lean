module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Finite.Equilibrium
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

/-- The numeric row and action slots used by the activation table and fidelity equations. -/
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

/-- Tabulate a projected law using only the finite image of its observation map.
The supplied coefficient is the prescribed mass of the *whole* observation fiber. -/
def observed {A O : Type} [FinEnum A] [DecidableEq O] (observe : A → O) (mass : O → Nat) :
    Json × Json :=
  let atoms := FinEnum.toList A
  let labels := (atoms.map observe).eraseDups
  (toJson (atoms.map fun a => labels.idxOf (observe a)),
    toJson (labels.map fun o => Json.arr #[toJson "c", toJson (mass o)]))

/-- A fixed source action law at a particular ledger site, in the export order. -/
def prescribed (s : Site M) (mass : M.Choice s.1 s.2.1 → Nat) : Json :=
  Json.arr #[toJson (index s), toJson ((FinEnum.toList (M.Choice s.1 s.2.1)).map fun c =>
    Json.arr #[toJson "c", toJson (mass c)])]

/-- A source belief constraint on the partial replay of ledger histories. -/
def replay {O : Type} [DecidableEq O] (s : Site M)
    (observe : M.InformationHistory s.1 s.2.1 → O) (mass : O → Nat) : Json :=
  let (labels, masses) := observed observe mass
  Json.arr #[toJson (index s), labels, masses]

/-- A clean-boundary constraint at a starting history. -/
def boundary {O : Type} [DecidableEq O] (start : E.History) (read : E.History → O)
    (mass : O → Nat) : Json :=
  let (labels, masses) := observed read mass
  Json.arr #[toJson (index start), labels, masses]

/-- The initialized terminal configuration and realized settlement, with forbidden endpoints
supplied by the fixed default and count-charge tests. -/
def root {O : Type} [DecidableEq O] (start : E.History) (forbidden : E.History → Bool)
    (read : E.History → O) (mass : O → Nat) : Json :=
  let (labels, masses) := observed read mass
  let excluded := (FinEnum.toList E.History).filter forbidden
  Json.mkObj [("start", toJson (index start)), ("forbidden", toJson (excluded.map index)),
    ("readout", labels), ("masses", masses)]

variable {T : ExecutionProtocol ι} (N : InformationModel T) [FinEnum (Site N)]
  [∀ i (s : N.InformationSite i), FinEnum (N.Choice i s.1)]
  [∀ i (s : N.InformationSite i), FinEnum (N.InformationHistory i s.1)]

/-- Enumerate inclusions of all retained action and posterior rows. -/
def inclusion (site : ∀ i, M.InformationSite i → N.InformationSite i)
    (choice : ∀ i s, M.Choice i s.1 → N.Choice i (site i s).1)
    (history : ∀ i s, M.InformationHistory i s.1 → N.InformationHistory i (site i s).1) : Json :=
  toJson ((FinEnum.toList (Site M)).map fun ⟨i, s⟩ => Json.arr #[
    toJson (index (⟨i, site i s⟩ : Site N)),
    toJson ((FinEnum.toList (M.Choice i s.1)).map fun c => index (choice i s c)),
    toJson ((FinEnum.toList (M.InformationHistory i s.1)).map fun h => index (history i s h))])

/-- Enumerate the raw-to-effective site and history maps. The canonical action
map goes from the normalized row back to the raw row. -/
def normalization (site : ∀ i, M.InformationSite i → N.InformationSite i)
    (canonical : ∀ i s, N.Choice i (site i s).1 → M.Choice i s.1)
    (history : ∀ i s, M.InformationHistory i s.1 → N.InformationHistory i (site i s).1) : Json :=
  toJson ((FinEnum.toList (Site M)).map fun ⟨i, s⟩ => Json.arr #[
    toJson (index (⟨i, site i s⟩ : Site N)),
    toJson ((FinEnum.toList (N.Choice i (site i s).1)).map fun c => index (canonical i s c)),
    toJson ((FinEnum.toList (M.InformationHistory i s.1)).map fun h => index (history i s h))])

end Tools.FiniteClientTables
