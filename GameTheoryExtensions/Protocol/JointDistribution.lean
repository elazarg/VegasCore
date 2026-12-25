module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.Information

@[expose] public section

/-! # Joint behavioral laws and their player marginals -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability

variable {ι : Type*} {E : ExecutionProtocol ι} (M : InformationModel E)

/-- For finitely many players, forgetting legality gives the product of their
local action laws, including the forced choices of inactive players. -/
theorem behavioralJoint_map_val_eq_product [Fintype ι]
    (policies : ∀ i, M.BehavioralPolicy i) {state : E.State}
    (trace : E.Trace state) (running : ¬ E.terminal state) :
    (M.behavioralJoint policies trace running).map Subtype.val =
      independentProduct (fun i => (policies i (M.infoOf i trace)).map Subtype.val) := by
  rw [M.behavioralJoint_eq_independentProduct, PMF.map_comp, ← independentProduct_map]
  rfl

end GameTheory.Protocol.InformationModel
