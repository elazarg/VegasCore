module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Network.Basic

@[expose] public section

/-! # Pending-observation kernels -/

namespace Interaction.MessageNetwork

variable {Principal Payload : Type}

/-- Every observer and pending pool yields the empty selected-identifier set
with probability one. This is stronger than learning no fresh packet from a
particular pool. -/
def LeakRule.DeliversNothing (leaks : LeakRule Principal Payload) : Prop :=
  ∀ who context, leaks who context = PMF.pure ∅

/-- Select every pending identifier. The network learns only fresh foreign messages. -/
noncomputable def LeakRule.allPending [DecidableEq Principal] :
    LeakRule Principal Payload :=
  fun _ context => PMF.pure ((context.pending.map Message.id).toFinset)

instance [DecidableEq Principal] : LeakRule.FiniteSupport
    (LeakRule.allPending (Principal := Principal) (Payload := Payload)) where
  support_finite _ _ := by
    rw [LeakRule.allPending, PMF.support_pure]
    exact Set.finite_singleton _

end Interaction.MessageNetwork
