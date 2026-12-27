module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.CheckedAlgebraicRow
public import Tools.FiniteClientTables
public import Lean.Data.Json.Parser

@[expose] public section

/-! # Loading standalone algebraic activation rows emitted by finite synthesis -/

namespace Tools.FiniteClientRows

open Lean Vegas.AlgebraicCut

def rational (j : Json) : Except String ℚ := do
  let text ← j.getStr?
  let parts := text.splitOn "/"
  let parseInt (s : String) : Except String Int :=
    match s.toInt? with
    | some n => .ok n
    | none => .error "expected an integer coefficient"
  match parts with
  | [p] => return (← parseInt p)
  | [p, q] =>
    let num ← parseInt p
    let den ← parseInt q
    if den = 0 then throw "zero denominator"
    return (num : ℚ) / den
  | _ => throw "invalid rational coefficient"

def cut (j : Json) : Except String Cut := do
  if let .str _ := j then return .rational (← rational j)
  let coeff ← (← (← j.getObjVal? "coefficients").getArr?).mapM rational
  return .root coeff.toList (← rational (← j.getObjVal? "lower"))
    (← rational (← j.getObjVal? "upper"))

def parseRows (text : String) : Except String (Array (Array Cut)) := do
  let rows ← (← Json.parse text).getArr?
  rows.mapM fun row => do (← row.getArr?).mapM cut

/-- Load rows only when all their cumulative cuts and order comparisons check. -/
def load (text : String) (depth : Nat := 16) : Except String (Array (Array Cut)) := do
  let rows ← parseRows text
  match rows.findIdx? (fun row => !checkRow row depth) with
  | none => return rows
  | some i => throw s!"could not certify the cumulative probabilities in row {i} at depth {depth}"

/-- A successful load provides the hypothesis of the finite sampler law for every row. -/
theorem checkRow_of_load {text : String} {depth : Nat} {rows : Array (Array Cut)}
    (loaded : load text depth = .ok rows) (i : Fin rows.size) :
    checkRow rows[i] depth = true := by
  cases h : parseRows text with
  | error e => simp [load, h, bind, Except.bind] at loaded
  | ok parsed =>
    cases checked : parsed.findIdx? (fun row => !checkRow row depth) with
    | some k => simp [load, h, checked, bind, Except.bind] at loaded
    | none =>
      have eq : parsed = rows := by
        simpa [load, h, checked, bind, Except.bind, pure, Except.pure] using loaded
      subst rows
      simpa using (Array.findIdx?_eq_none_iff.mp checked) _ (Array.getElem_mem i.isLt)

/-- For a prescribed law it suffices to check the finite scalar equations and
strict brackets at its cumulative masses. Loading discharges root uniqueness. -/
theorem wordLaw_of_load {text : String} {depth : Nat} {rows : Array (Array Cut)}
    (loaded : load text depth = .ok rows) (i : Fin rows.size) (law : PMF (Fin (rows[i].size + 1)))
    (coordinates : ∀ j : Fin rows[i].size, rows[i][j].Matches (cumulative law (j.val + 1))) :
    (∀ a, Filter.Tendsto (fun n => (((Row.ofCumulative rows[i]).wordLaw n) (some a)).toReal)
      Filter.atTop (nhds (law a).toReal)) ∧
    Filter.Tendsto (fun n => (((Row.ofCumulative rows[i]).wordLaw n) none).toReal)
      Filter.atTop (nhds 0) := by
  have checked := checkRow_of_load loaded i
  simp only [checkRow, Bool.and_eq_true, Array.all_eq_true] at checked
  exact ofCumulative_wordLaw _ law fun j =>
    (Cut.represents_iff_matches (checked.1 j.val j.isLt) _).mpr (coordinates j)

/-- Evaluate one indexed activation on its fair-bit prefix. The index of a
completed response is in the action enumeration used by the exporter. -/
def read (rows : Array (Array Cut)) (site : Fin rows.size) (bits : List Bool) : Option Nat :=
  ((Row.ofCumulative rows[site]).readBits bits).map Fin.val

open GameTheory.Protocol FiniteClientTables

variable {ι : Type} {E : ExecutionProtocol ι} (M : InformationModel E)
  [FinEnum (Site M)] [∀ i (s : M.InformationSite i), FinEnum (M.Choice i s.1)]

/-- Return an actual menu choice from an exported site. Check the table and
menu dimensions before interpreting an action index. -/
def readSite (rows : Array (Array Cut)) (s : Site M) (bits : List Bool) :
    Except String (Option (M.Choice s.1 s.2.1)) := do
  if rows.size != FinEnum.card (Site M) then throw "wrong number of decision rows"
  let some cuts := rows[index s]? | throw "missing decision row"
  if size : cuts.size + 1 = FinEnum.card (M.Choice s.1 s.2.1) then
    return ((Row.ofCumulative cuts).readBits bits).map fun c => FinEnum.equiv.symm (Fin.cast size c)
  else throw "wrong number of action cuts"

/-- Look up an activation using its observed information. All genuine sites have
table entries. Other observations receive the supplied legal default choice. -/
def readPolicy [DecidableEq ι] [∀ i, DecidableEq (M.InfoState i)]
    (rows : Array (Array Cut)) (fallback : ∀ i info, M.Choice i info)
    (i : ι) (info : M.InfoState i) (bits : List Bool) :
    Except String (Option (M.Choice i info)) := do
  let found := (FinEnum.toList (Site M)).findSome? fun node => do
    if same : node.1 = i then
      let s : M.InformationSite i := same ▸ node.2
      if seen : s.1 = info then return (⟨s, seen⟩ : { s : M.InformationSite i // s.1 = info })
    none
  match found with
  | none => return some (fallback i info)
  | some s =>
    let response ← readSite M rows ⟨i, s.1⟩ bits
    return response.map fun c => s.2 ▸ c

end Tools.FiniteClientRows
