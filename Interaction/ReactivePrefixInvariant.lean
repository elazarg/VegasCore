module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseEvaluation
public import Interaction.ReactivePolicyInvariant

@[expose] public section

/-! # Execution invariants on supported unilateral prefixes -/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

/-- Every physical policy invariant holds on supported histories of its admitted clients. -/
theorem run_restrict_support_invariant
    (physical : Principal → app.Policy)
    (covered : ∀ who, menu.Admissible initial horizon scheduler who (physical who))
    (predicate : app.Execution → Prop) (invariant : app.PolicyInvariant physical predicate)
    (initially : ∀ state ∈ initial.support, predicate (Execution.initial app state))
    (fuel : Nat) (history : (menu.protocol initial horizon scheduler).History)
    (supported : history ∈ ((menu.information initial horizon scheduler).runBehavioral
      (fun who => menu.restrictPolicy initial horizon scheduler who (physical who))
      fuel).support) :
    executionInvariant predicate history.state := by
  have law := menu.run_restrict_control_steps initial horizon scheduler physical covered fuel
    (menu.protocol initial horizon scheduler).initHistory
  let advance (law : PMF app.ProtocolState) :=
    law.bind (app.controlStep initial horizon scheduler physical)
  have holds : ∀ (n : Nat) (current : app.ProtocolState),
      current ∈ (advance^[n] (PMF.pure none)).support → executionInvariant predicate current := by
    intro n
    induction n with
    | zero =>
      intro current reached
      change current ∈ (PMF.pure none).support at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      trivial
    | succ n ih =>
      intro current reached
      rw [Function.iterate_succ_apply'] at reached
      obtain ⟨before, supportedBefore, stepped⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      exact invariant.controlStep initial horizon scheduler initially before current
        (ih before supportedBefore) stepped
  apply holds fuel
  have state := (PMF.mem_support_map_iff History.state _ history.state).mpr
    ⟨history, supported, rfl⟩
  exact (congrArg (fun law => history.state ∈ law.support) law).mp state

end Interaction.ReactiveApplication.ResponseMenu
