module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Tools.IndexedClientWitness
public import GameTheoryExtensions.Math.Probability.FiniteObservation

@[expose] public section

/-! # Checking a complete rational finite-client witness and its activation projection -/

namespace Tools.IndexedClientWitness

open Lean GameTheory.Math.Probability
open Tools.FiniteClientWitness (rational)

/-- The explicit equalities discharged for the submitted joint witness. A
pushforward compares the entire target vector, including labels outside the image. -/
inductive Comparison where
  | equal (actual expected : Array ℚ)
  | image {n m : Nat} (label : Fin n → Fin m) (source : Fin n → ℚ) (target : Fin m → ℚ)

def Comparison.Holds : Comparison → Prop
  | .equal actual expected => actual = expected
  | .image label source target => checkPushforward label source target = true

instance (c : Comparison) : Decidable c.Holds := by
  cases c <;> unfold Comparison.Holds <;> infer_instance

abbrev Collection := StateT (Array (String × Comparison)) Check

def emit (name : String) (c : Comparison) : Collection Unit := modify (·.push (name, c))

def imageMatches (name : String) (source target : Array ℚ) (map : Json) : Collection Unit := do
  let labels ← (← items map source.size).mapM fun j => do
    let o ← j.getNat?
    if h : o < target.size then pure (⟨o, h⟩ : Fin target.size)
    else throw "pushforward label outside the target"
  if h : labels.size = source.size then
    emit name (.image (fun a : Fin source.size => labels[a.cast h.symm])
      (fun a => source[a]) (fun o : Fin target.size => target[o]))
  else throw "pushforward map has the wrong length"

def fidelityComparisons (constants : Array ℚ) (games : Array Game) (f : Json) :
    Collection Unit := do
  let game (key : String) := do atIndex games (← (← f.getObjVal? key).getNat?)
  let onePacket ← game "onePacket"
  let effective ← game "effective"
  let raw ← game "raw"
  unless onePacket.equilibrium && raw.equilibrium do
    throw "missing one-packet or raw equilibrium test"
  let rows (key : String) := do (← f.getObjVal? key).getArr?
  let masses (j : Json) : Check (Array ℚ) := do (← j.getArr?).mapM (scalar constants)
  for query in ← rows "prescribed" do
    let q ← items query 2
    let site ← atIndex onePacket.sites (← q[0]!.getNat?)
    emit "prescribed source action" (.equal site.input.action (← masses q[1]!))
  for query in ← rows "replay" do
    let q ← items query 3
    let site ← atIndex onePacket.sites (← q[0]!.getNat?)
    imageMatches "replay" site.input.belief (← masses q[2]!) q[1]!
  for query in ← rows "boundaries" do
    let q ← items query 3
    imageMatches "boundary" (← onePacket.runRow (← q[0]!.getNat?)) (← masses q[2]!) q[1]!
  let inclusions ← items (← f.getObjVal? "inclusion") onePacket.sites.size
  for (site, query) in onePacket.sites.zip inclusions do
    let q ← items query 3
    let other ← atIndex effective.sites (← q[0]!.getNat?)
    unless site.player == other.player do throw "inclusion changes the row owner"
    imageMatches "retained action" site.input.action other.input.action q[1]!
    imageMatches "retained belief" site.input.belief other.input.belief q[2]!
  let norms ← items (← f.getObjVal? "normalization") raw.sites.size
  for (site, query) in raw.sites.zip norms do
    let q ← items query 3
    let other ← atIndex effective.sites (← q[0]!.getNat?)
    unless site.player == other.player do throw "normalization changes the row owner"
    imageMatches "raw action" other.input.action site.input.action q[1]!
    imageMatches "raw belief" site.input.belief other.input.belief q[2]!
  let root ← f.getObjVal? "root"
  let law ← raw.runRow (← (← root.getObjVal? "start").getNat?)
  for h in ← (← root.getObjVal? "forbidden").getArr? do
    emit "forbidden endpoint" (.equal #[← atIndex law (← h.getNat?)] #[0])
  imageMatches "root" law (← masses (← root.getObjVal? "masses")) (← root.getObjVal? "readout")

/-- Evaluate an optional equality in the original input against the same joint assignment. -/
def term (constants : Array ℚ) (games : Array Game) (fuel : Nat) (j : Json) : Check ℚ := do
  match j with
  | .arr xs =>
    let op ← (← atIndex xs 0).getStr?
    if op = "+" || op = "*" then
      match fuel with
      | 0 => throw "expression exceeds its size bound"
      | n + 1 =>
        let values ← (xs.extract 1 xs.size).mapM (term constants games n)
        return if op = "+" then values.toList.sum else values.toList.prod
    if op = "c" then return ← scalar constants j
    let q ← items j 4
    let g ← atIndex games (← q[1]!.getNat?)
    let i ← q[2]!.getNat?
    let k ← q[3]!.getNat?
    if op = "run" then return ← g.runMass i k
    let row := (← atIndex g.sites i).input
    if op = "action" then return ← atIndex row.action k
    if op = "belief" then return ← atIndex row.belief k
    throw s!"unknown equality operation {op}"
  | _ => rational j

/-- All nonfinal cumulative probabilities are determined by the accepted action row. -/
def cumulativeRow (actions : Array ℚ) : Array ℚ := Id.run do
  let mut result := #[]
  let mut total := 0
  for p in actions.extract 0 (actions.size - 1) do
    total := total + p
    result := result.push total
  return result

def comparisons (input : Json) (constants : Array ℚ) (data : Array Game) :
    Check (Array (String × Comparison)) := (build.run #[]).map Prod.snd where
  build : Collection Unit := do
    if let .ok f := input.getObjVal? "fidelity" then fidelityComparisons constants data f
    if let .ok eqs := input.getObjVal? "equalities" then
      for pair in ← eqs.getArr? do
        let q ← items pair 2
        let eval (j : Json) := term constants data (j.compress.length + 1) j
        emit "supplied equality" (.equal #[← eval q[0]!] #[← eval q[1]!])

def requestedRows (input : Json) (data : Array Game) : Check (Array (Array ℚ)) := do
  let requested : Array (Nat × Nat) ← match input.getObjVal? "clients" with
    | .ok selection => do
      (← selection.getArr?).mapM fun row => do
        let q ← items row 2
        return (← q[0]!.getNat?, ← q[1]!.getNat?)
    | .error _ => do
      let f ← input.getObjVal? "fidelity"
      let g ← (← f.getObjVal? "raw").getNat?
      pure ((Array.range (← atIndex data g).sites.size).map (g, ·))
  requested.mapM fun (g, r) => do
    let game ← atIndex data g
    return cumulativeRow (← atIndex game.sites r).input.action

def parsePresentation (input witness : Json) : Check (Array ℚ × Array Game) := do
  let constants ← (← (← input.getObjVal? "constants").getArr?).mapM rational
  let specs ← (← input.getObjVal? "games").getArr?
  let candidates ← items (← witness.getObjVal? "games") specs.size
  let games ← (specs.zip candidates).mapM fun (spec, entry) => parseGame constants spec entry
  return (constants, games)

def claimedRows (witness : Json) : Check (Array (Array ℚ)) := do
  (← (← witness.getObjVal? "clients").getArr?).mapM fun row => do (← row.getArr?).mapM rational

/-- Acceptance ties every finite comparison and returned activation to the submitted files. -/
structure CheckedWitness (input witness : Json) where
  constants : Array ℚ
  games : Array Game
  parsed : parsePresentation input witness = .ok (constants, games)
  complete : ∀ i : Fin games.size, games[i].complete = true
  valid : ∀ i : Fin games.size, games[i].Valid
  tests : Array (String × Comparison)
  extracted : comparisons input constants games = .ok tests
  satisfied : ∀ i : Fin tests.size, tests[i].2.Holds
  clients : Array (Array ℚ)
  projected : requestedRows input games = .ok clients
  claimed : claimedRows witness = .ok clients

def checkedValue {A : Type} (x : Check A) : Check {a // x = .ok a} :=
  match x with
  | .error e => .error e
  | .ok a => .ok ⟨a, rfl⟩

/-- Recompute equilibrium rows, source fidelity, additional constraints and the
requested activation projection from the original indexed presentation. -/
def check (input witness : Json) : Check (CheckedWitness input witness) := do
  let ⟨(constants, games), hp⟩ ← checkedValue (parsePresentation input witness)
  if hm : ∀ i : Fin games.size, games[i].complete = true then
    if hg : ∀ i : Fin games.size, games[i].Valid then
      let ⟨tests, hx⟩ ← checkedValue (comparisons input constants games)
      if ht : ∀ i : Fin tests.size, tests[i].2.Holds then
        let ⟨clients, hr⟩ ← checkedValue (requestedRows input games)
        let ⟨claimed, hc⟩ ← checkedValue (claimedRows witness)
        if same : claimed = clients then
          return ⟨constants, games, hp, hm, hg, tests, hx, ht, clients, hr, same ▸ hc⟩
        throw "activation thresholds differ from the accepted action rows"
      let failed := tests.findSome? fun (name, test) => if test.Holds then none else some name
      throw s!"failed {failed.getD "finite comparison"}"
    throw "failed normalization, decision recall, common tremble beliefs, or a pure deviation test"
  throw "the listed continuations of a history do not have mass one"

end Tools.IndexedClientWitness
