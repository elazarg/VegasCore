module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Tools.FiniteClientWitness

@[expose] public section

/-! # Replaying a rational witness against an indexed finite-client presentation -/

namespace Tools.IndexedClientWitness

open Lean GameTheory.Protocol GameTheory.Protocol.InformationModel
open Tools.FiniteClientWitness (rational)

abbrev Check := Except String

def atIndex {A : Type} (xs : Array A) (i : Nat) : Check A :=
  match xs[i]? with
  | some x => .ok x
  | none => .error s!"index {i} outside table of size {xs.size}"

def items (j : Json) (n : Nat) : Check (Array Json) := do
  let xs ← j.getArr?
  unless xs.size = n do throw s!"expected {n} entries, received {xs.size}"
  return xs

def scalar (constants : Array ℚ) (j : Json) : Check ℚ := do
  if let .arr _ := j then
    let xs ← items j 2
    unless (← xs[0]!.getStr?) = "c" do throw "expected a constant"
    return ← atIndex constants (← xs[1]!.getNat?)
  rational j

structure Site where
  player : Nat
  histories : Array Nat
  input : FiniteClientWitness.SubmittedRow

structure Action where
  site : Nat
  choice : Nat
  probability : ℚ
  order : ℕ
  weight : ℚ
  deriving Inhabited

abbrev Path := List (ℚ ⊕ Action)

def path (constants : Array ℚ) (sites : Array Site) (j : Json) : Check Path := do
  (← j.getArr?).toList.mapM fun atom => do
    let xs ← atom.getArr?
    match xs.toList with
    | [.str "c", k] =>
      let p ← atIndex constants (← k.getNat?)
      unless 0 ≤ p && p ≤ 1 do throw "chance probability outside the unit interval"
      return .inl p
    | [.str "a", row, choice] =>
      let r ← row.getNat?
      let c ← choice.getNat?
      let s := (← atIndex sites r).input
      return .inr ⟨r, c, ← atIndex s.action c, s.order[c]?.getD 0, s.weight[c]?.getD 0⟩
    | _ => throw "invalid path factor"

structure Game where
  sites : Array Site
  reach : Array Path
  runs : Array (Array (Nat × Path))
  payoffs : Array (Array ℚ)
  equilibrium : Bool

def parseGame (constants : Array ℚ) (spec entry : Json) : Check Game := do
  let equilibrium ← (← spec.getObjVal? "equilibrium").getBool?
  let reach ← (← spec.getObjVal? "reach").getArr?
  unless 0 < reach.size do throw "missing initial history"
  let payoffs ← (← (← spec.getObjVal? "payoffs").getArr?).mapM fun row => do
    (← items row reach.size).mapM (scalar constants)
  let desc ← (← spec.getObjVal? "rows").getArr?
  let witness ← items entry desc.size
  let sites ← (desc.zip witness).mapM fun (row, w) => do
    let player ← (← row.getObjVal? "player").getNat?
    let _ ← atIndex payoffs player
    let choices ← (← row.getObjVal? "choices").getNat?
    let histories ← (← (← row.getObjVal? "histories").getArr?).mapM Json.getNat?
    unless choices > 0 && histories.size > 0 && histories.toList.Nodup &&
        histories.all (· < reach.size) do throw "invalid move menu or history fiber"
    let input ← if equilibrium then FiniteClientWitness.SubmittedRow.parse w else do
      let a ← (← (← w.getObjVal? "action").getArr?).mapM rational
      let b ← (← (← w.getObjVal? "belief").getArr?).mapM rational
      pure ⟨a, b, #[], #[], 0⟩
    unless input.action.size = choices && input.belief.size = histories.size &&
        (!equilibrium || (input.order.size = choices && input.weight.size = choices)) do
      throw "witness row has the wrong dimensions"
    return (⟨player, histories, input⟩ : Site)
  let runs ← (← items (← spec.getObjVal? "runs") reach.size).mapM fun row => do
    let edges ← (← row.getArr?).mapM fun edge => do
      let pair ← items edge 2
      let target ← pair[0]!.getNat?
      let _ ← atIndex reach target
      return (target, ← path constants sites pair[1]!)
    unless (edges.map Prod.fst).toList.Nodup do throw "duplicate continuation endpoint"
    return edges
  return ⟨sites, ← reach.mapM (path constants sites), runs, payoffs, equilibrium⟩

def Game.score (g : Game) (s : Site) (action : Action → ℚ) : ℚ :=
  let payoff := g.payoffs[s.player]?.getD #[]
  ∑ j : Fin s.input.belief.size,
    let start := s.histories[j.val]?.getD 0
    let edges := g.runs[start]?.getD #[]
    s.input.belief[j] * (edges.toList.map fun (h, p) =>
      evalFactors id action p * (payoff[h]?.getD 0)).sum

/-- The submitted action masses, changed to choose `choice` for sure at the row `site`. -/
def oneShot (site choice : Nat) (action : Action) : ℚ :=
  if action.site = site then (if action.choice = choice then 1 else 0) else action.probability

/-- The total mass of the continuations that the table lists for a history. -/
def Game.continuationMass (g : Game) (start : Nat) (action : Action → ℚ) : ℚ :=
  ((g.runs[start]?.getD #[]).toList.map fun (_, p) => evalFactors id action p).sum

/-- The listed continuations of each history have mass one under the submitted actions, and at each
decision also after every pure change of the action that is taken there. A table that leaves out a
continuation of positive probability fails this test. -/
def Game.complete (g : Game) : Bool :=
  (List.range g.runs.size).all (g.continuationMass · Action.probability == 1) &&
    (List.range g.sites.size).all fun r => match g.sites[r]? with
      | none => true
      | some s => s.histories.all fun h => (List.range s.input.action.size).all fun a =>
          g.continuationMass h (oneShot r a) == 1

/-- Use the same finite predicate as the ledger checker, with the exported ordering. -/
def Game.row (g : Game) (r : Fin g.sites.size) :
    AssessmentRow (Fin g.sites[r].input.action.size) (Fin g.sites[r].input.belief.size) :=
  let s := g.sites[r]
  let p (h : Fin s.input.belief.size) := g.reach[s.histories[h.val]?.getD 0]?.getD []
  { action := fun a => s.input.action[a]
    order := fun a => s.input.order[a.val]?.getD 0
    weight := fun a => s.input.weight[a.val]?.getD 0
    belief := fun h => s.input.belief[h]
    minimum := s.input.minimum
    historyOrder := fun h => trembleOrder Action.order (p h)
    coefficient := fun h => evalFactors id Action.weight (p h)
    score := g.score s Action.probability
    pureScore := fun a => g.score s (oneShot r a) }

/-- At a decision site, the owner recalls the same earlier own sites and choices
on every history of its fiber. The trace factors are in chronological order. -/
def Game.recalls (g : Game) (s : Site) : Bool :=
  let records := s.histories.map fun h => (g.reach[h]?.getD []).filterMap fun
    | .inl _ => none
    | .inr v => if (g.sites[v.site]?.map Site.player) = some s.player then
        some (v.site, v.choice) else none
  records.all fun record => some record == records[0]?

def normalized (xs : Array ℚ) : Bool :=
  xs.all (0 ≤ ·) && xs.toList.sum == 1

def Game.Valid (g : Game) : Prop := ∀ r : Fin g.sites.size,
  if g.equilibrium then g.recalls g.sites[r] = true ∧ (g.row r).Valid
  else normalized g.sites[r].input.action = true ∧ normalized g.sites[r].input.belief = true

instance (g : Game) : Decidable g.Valid := by unfold Game.Valid; infer_instance

/-- A certified row comparison for every ledger site discharges all equilibrium
tests on the ledger witness. The enumerations may order actions and histories differently. -/
theorem Game.Valid.ledgerValid {ι K : Type} {E : GameTheory.Protocol.ExecutionProtocol ι}
    (M : GameTheory.Protocol.InformationModel E)
    [DecidableEq ((i : ι) × M.InformationSite i)] [DecidableEq M.ActionCoordinate]
    [Fintype E.History] [DecidableEq E.History] [DecidablePred E.terminal]
    [∀ i (s : M.InformationSite i), Fintype (M.Choice i s.1)]
    [∀ i (s : M.InformationSite i), Fintype (M.InformationHistory i s.1)]
    (table : ChanceTable E K) (value : K → ℚ) (fuel : ℕ) (payoff : ι → E.History → ℚ)
    {g : Game} (valid : g.Valid) (required : g.equilibrium = true) (w : M.RationalAssessmentWitness)
    (index : ∀ i, M.InformationSite i → Fin g.sites.size)
    (actions : ∀ i s, M.Choice i s.1 ≃ Fin g.sites[index i s].input.action.size)
    (histories : ∀ i s, M.InformationHistory i s.1 ≃ Fin g.sites[index i s].input.belief.size)
    (rows : ∀ i s, (g.row (index i s)).reindex (actions i s) (histories i s) =
      w.row M table value fuel payoff i s) : w.Valid M table value fuel payoff := by
  apply (w.valid_iff_rows M table value fuel payoff).mpr
  intro i s
  rw [← rows]
  have checked := valid (index i s)
  simp only [required, ite_true] at checked
  exact checked.2.reindex _ _

def Game.runMass (g : Game) (start target : Nat) : Check ℚ := do
  let edges ← atIndex g.runs start
  let _ ← atIndex g.reach target
  return (edges.findSome? fun (h, p) =>
    if h = target then some (evalFactors id Action.probability p) else none).getD 0

def Game.runRow (g : Game) (start : Nat) : Check (Array ℚ) := do
  (Array.range g.reach.size).mapM (g.runMass start)

end Tools.IndexedClientWitness
