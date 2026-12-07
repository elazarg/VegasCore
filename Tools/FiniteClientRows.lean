module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.AlgebraicRow
public import Tools.FiniteClientTables
public import Lean.Data.Json.Parser

@[expose] public section

/-! # Loading standalone algebraic callback rows emitted by finite synthesis -/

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

def load (text : String) : Except String (Array (Array Cut)) := do
  let rows ← (← Json.parse text).getArr?
  rows.mapM fun row => do (← row.getArr?).mapM cut

/-- Evaluate one indexed callback on its fair-bit prefix. The index of a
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

/-- Look up a callback using its observed information. All genuine sites have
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
