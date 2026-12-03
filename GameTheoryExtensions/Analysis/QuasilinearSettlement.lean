module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.TerminalAudit
public import GameTheoryExtensions.Math.Transfers

@[expose] public section

/-! # Monetary settlement evaluated by quasi-linear utility

The transfer vector records money received by each player. Valuations are
separate analysis data and are added only when evaluating a realized outcome.
Audit randomness changes transfers, not valuations; the identities below retain
the joint realized vector and require no independence between verdicts.
-/

noncomputable section

namespace GameTheory

open Math.Probability

/-- Utility of an outcome paired with its realized monetary receipts. -/
def monetaryUtility {Player Outcome : Type*} (valuation : Outcome → Player → ℝ)
    (realized : Outcome × (Player → ℝ)) (who : Player) : ℝ :=
  valuation realized.1 who + realized.2 who

/-- Retain the entire outcome while converting actual receipts to utility. -/
def utilityReadout {Player Outcome : Type*} (valuation : Outcome → Player → ℝ)
    (realized : Outcome × (Player → ℝ)) : Outcome × (Player → ℝ) :=
  (realized.1, monetaryUtility valuation realized)

/-- Recover actual receipts from utility without discarding any outcome data. -/
def receiptReadout {Player Outcome : Type*} (valuation : Outcome → Player → ℝ)
    (realized : Outcome × (Player → ℝ)) : Outcome × (Player → ℝ) :=
  (realized.1, fun who => realized.2 who - valuation realized.1 who)

@[simp] theorem receiptReadout_utilityReadout {Player Outcome : Type*}
    (valuation : Outcome → Player → ℝ) (realized : Outcome × (Player → ℝ)) :
    receiptReadout valuation (utilityReadout valuation realized) = realized := by
  dsimp only [receiptReadout, utilityReadout, monetaryUtility]
  apply Prod.ext
  · rfl
  · funext who
    ring

@[simp] theorem utilityReadout_receiptReadout {Player Outcome : Type*}
    (valuation : Outcome → Player → ℝ) (realized : Outcome × (Player → ℝ)) :
    utilityReadout valuation (receiptReadout valuation realized) = realized := by
  dsimp only [receiptReadout, utilityReadout, monetaryUtility]
  apply Prod.ext
  · rfl
  · funext who
    change valuation realized.1 who + (realized.2 who - valuation realized.1 who) =
      realized.2 who
    ring

/-- The joint utility law retains enough information to recover the receipt law. -/
@[simp] theorem map_utilityReadout_receiptReadout {Player Outcome : Type*}
    (valuation : Outcome → Player → ℝ) (law : PMF (Outcome × (Player → ℝ))) :
    (law.map (utilityReadout valuation)).map (receiptReadout valuation) = law := by
  have inverse : receiptReadout valuation ∘ utilityReadout valuation = id := by
    funext realized
    exact receiptReadout_utilityReadout valuation realized
  rw [PMF.map_comp, inverse, PMF.map_id]

/-- Converting receipts to utility also recovers every joint utility law. -/
@[simp] theorem map_receiptReadout_utilityReadout {Player Outcome : Type*}
    (valuation : Outcome → Player → ℝ) (law : PMF (Outcome × (Player → ℝ))) :
    (law.map (receiptReadout valuation)).map (utilityReadout valuation) = law := by
  have inverse : utilityReadout valuation ∘ receiptReadout valuation = id := by
    funext realized
    exact utilityReadout_receiptReadout valuation realized
  rw [PMF.map_comp, inverse, PMF.map_id]

namespace Enforcement.TerminalAudit

variable {Player Outcome Observation : Type}

end Enforcement.TerminalAudit
end GameTheory
