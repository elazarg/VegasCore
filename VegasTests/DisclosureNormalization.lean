module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Choice.DisclosureBehavioral
public import Vegas.Expr.Simple

@[expose] public section

/-! # Guard-aware source disclosure normalization

An authentic binding whose guard rejects is withheld by the compiled policy.
The source step keeps the same values and the record of disqualifications; its owner's
private intention distinguishes the attempted opening from withholding.
-/

namespace VegasTests.DisclosureNormalization

open Vegas Vegas.SourceProgram GameTheory.Math.Probability

noncomputable section

def rejectGuard : SourceGuard (Player := Unit) simpleExpr [] () 0 .bool :=
  .single {
    schema := []
    schemaNames := by decide
    subjectFresh := by decide
    code := .constBool false
    reads := fun h => nomatch h }

def rejectedOpening : SourceProgram Unit simpleExpr [] ∅ :=
  .commit 0 () (by decide) rejectGuard <|
  .reveal 1 () 0 (by decide) .here (by decide) <|
  .ret []

def rejectedPolicy : BehavioralPolicy (who := ()) rejectedOpening :=
  (fun _ _ _ => PMF.pure (some (.success true)), fun _ _ _ => PMF.pure true, PUnit.unit)

def bound : Config Unit simpleExpr [(0, .commitment () .bool)] :=
  commitSuccessor 0 rejectGuard (Config.initial (Env.empty (CellVal simpleExpr)))
    (some (.success true))

private theorem bound_active : () ∉ bound.disqualified := by
  simp [bound, commitSuccessor, Config.initial, Config.disqualified, Disqualifications.disqualified,
    Disqualifications.record]

example : ((rejectedPolicy.normalizeDisclosures rejectedOpening).2.1 rfl
    (bound.view ()) bound_active) =
    PMF.pure false := by
  change (PMF.pure true).map (fun disclose =>
    effectiveDisclosureView 1 (name := 0) .here bound.registry bound.revelations
      (bound.view ()) disclose) = PMF.pure false
  rw [PMF.pure_map, effectiveDisclosureView_observe]
  rfl

example :
    let attempted := revealSuccessor 1 (name := 0) .here bound true
    let withheld := revealSuccessor 1 (name := 0) .here bound false
    (attempted.state, attempted.disqualifications) = (withheld.state, withheld.disqualifications) :=
      by
  rfl

example :
    (revealSuccessor 1 (name := 0) .here bound true).history () ≠
      (revealSuccessor 1 (name := 0) .here bound false).history () := by
  simp [revealSuccessor, bound, commitSuccessor, Config.initial, Config.disqualified,
    Disqualifications.disqualified, Disqualifications.record]

end
end VegasTests.DisclosureNormalization
