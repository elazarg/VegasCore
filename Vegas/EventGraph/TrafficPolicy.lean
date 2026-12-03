module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.CanonicalStep

@[expose] public section

/-! # Behavioral policies from observation-conditional traffic

At each canonical prefix, native traffic may convey information already present
in the focal player's graph observation and may supply additional randomness.
If its conditional law depends only on that observation, a traffic-dependent
choice can be mixed into a behavioral action at the corresponding event.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- A single canonical graph step from a numeric prefix runs its next event. -/
theorem runPlan_one_at_prefix {g : Vegas.EventGraph Player L} (reference : g.BehavioralProfile)
    (config : g.Config) (event : g.EventId) (ordered : config.cut.IsPrefix event.val) :
    g.runPlan (g.policyPlan reference g.canonicalScheduler) 1 config =
      eventStep reference config event (ordered.ready event.isLt) := by
  have ready := ordered.ready event.isLt
  rw [runPlan_canonical_succ reference 0 config ready.not_terminal event ready
    (fun other enabled => Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt fun earlier =>
      enabled.1 ((ordered.2 other).mpr earlier)))]
  simp only [runPlan, PMF.bind_pure]

end Vegas.EventGraph
