module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.AlgebraicIsolation
public import Vegas.Foundation.AlgebraicRow

@[expose] public section

/-! # Validating cumulative probability rows before executing a finite client -/

namespace Vegas.AlgebraicCut

/-- Search for a rational separator by bisecting the supplied bounds. -/
def Cut.separated (a b : Cut) (lo hi : ℚ) : Nat → Bool
  | 0 => false
  | n + 1 =>
    let m := (lo + hi) / 2
    if a.below m then b.below m && a.separated b m hi n
    else if b.below m || b.equal m then true else a.separated b lo m n

/-- Compare rational endpoints directly. For algebraic endpoints, also recognize
a common isolating polynomial and overlapping intervals containing the same root. -/
def Cut.checkLE (a b : Cut) (depth : Nat) : Bool :=
  match a, b with
  | .rational q, _ => b.below q || b.equal q
  | _, .rational q => !a.below q
  | .root f left right, .root g lo hi =>
    !a.below lo || b.below right || b.equal right || (f == g && !a.below hi) ||
      a.separated b (max left lo) (min right hi) depth

/-- Add the implicit zero and one cumulative endpoints, extending by one past the menu. -/
def endpoint (cuts : Array Cut) : Nat → Cut
  | 0 => .rational 0
  | k + 1 => cuts[k]?.getD (.rational 1)

/-- Check every interior cut and each adjacent inequality, including the unit bounds. -/
def checkRow (cuts : Array Cut) (depth : Nat) : Bool :=
  cuts.all (fun c => c.isIsolated depth) && (List.range (cuts.size + 1)).all
    (fun k => (endpoint cuts k).checkLE (endpoint cuts (k + 1)) depth)

end Vegas.AlgebraicCut
