module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.CheckedAlgebraicRow

@[expose] public section

namespace VegasTests.AlgebraicRow

open Vegas.AlgebraicCut

def sqrtHalf := Cut.root [-1, 0, 2] (1/2) (3/4)

-- Shared irrational cuts in different isolating intervals give a zero-mass action.
example : checkRow #[.rational 0, sqrtHalf, .root [-1, 0, 2] (2/3) 1, .rational 1] 4 = true := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel

-- Opposite endpoint signs also occur across three distinct roots.
example : (Cut.root [0, -1, 0, 1] (-2) 2).isIsolated 4 = false := by
  decide +kernel

-- Subdivision can both isolate a simple root and recognize a root shared at a split.
example : (Cut.root [-1, 0, 0, 2] 0 1).isIsolated 0 = false := by decide +kernel
example : (Cut.root [-1, 0, 0, 2] 0 1).isIsolated 1 = true := by decide +kernel
example : (Cut.root [0, 1, 0, 1] (-2) 2).isIsolated 3 = true := by decide +kernel

-- A zero endpoint and a reversed interval each violate the cut contract.
example : (Cut.root [0, 1] 0 1).isIsolated 4 = false := by
  decide +kernel
example : (Cut.root [0, 1] 1 (-1)).isIsolated 4 = false := by
  decide +kernel

-- An empty row means one action. Unit bounds and decreasing cuts are checked.
example : checkRow #[] 0 = true := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel
example : checkRow #[.rational (-1/8)] 2 = false := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel
example : checkRow #[.rational (9/8)] 2 = false := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel
example : checkRow #[sqrtHalf, .rational (1/2)] 4 = false := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel

-- These overlapping brackets require comparing the roots of different polynomials.
example : checkRow #[.root [-1, 0, 3] (1/2) 1, sqrtHalf] 5 = true := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel
example : checkRow #[sqrtHalf, .root [-1, 0, 3] (1/2) 1] 5 = false := by
  rw [checkRow, ← Array.all_toList]
  decide +kernel

end VegasTests.AlgebraicRow
