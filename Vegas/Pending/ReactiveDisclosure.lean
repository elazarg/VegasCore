module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactivePolicy
public import Vegas.Pending.EventBindingInvariant

@[expose] public section

/-! # Authentic compiled disclosures

An active owner can transmit the authentic value of its accepted binding.
The handler evaluates public guards, so authentic disclosure can still fail.
These facts require no prediction that the resulting publication succeeds.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem reactiveResolutionPacket_opening {owner : Player}
    (who : Player) (event : graph.EventId) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (action : graph.Action event) (view : PlayerView graph)
    (active : who ∉ view.publicView.observation.defaulted)
    (discloses : cast (congrArg EventField.Action outputEq) action = true)
    (value : L.Val payload)
    (stored : binding.get? view.observation.store = some (.success value))
    (candidate : Handle graph)
    (associated : view.publicView.accepted binding.field = some candidate)
    (owned : candidate.1 = who) :
    reactiveResolutionPacket who event payload binding checks outputEq action view =
      some (.opening event candidate ⟨payload, value⟩) := by
  simp only [reactiveResolutionPacket, ite_eq_right active, discloses, ↓reduceIte,
    stored, associated, owned]

end Vegas.EventGraphRuntime
