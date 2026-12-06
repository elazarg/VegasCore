module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseMenu
public import Interaction.ReactiveServiceInvariant

@[expose] public section

/-! # Execution invariants for response-menu instances

Player obligations cover every legal menu action, including off-path deviations.
Environment obligations cover every supported command and transition of the
fixed scheduler. No prescribed strategy enters the certificate.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu)

structure ServiceInvariant (scheduler : app.Scheduler)
    (predicate : app.Execution → Prop) : Prop where
  respond : ∀ execution who action, predicate execution →
    action ∈ menu.actions who (execution.logs who) (execution.observe app who) →
    predicate (execution.respond app who action)
  environment : ∀ execution next command, predicate execution →
    command ∈ (scheduler execution.environmentRecall
      (execution.observeEnvironment app)).support →
    next ∈ (execution.environmentStep app command).support → predicate next

variable {menu} {scheduler : app.Scheduler} {predicate : app.Execution → Prop}

/-- A menu invariant may first become true after initialization. Once true it
survives each realized step, including deviations outside the prescribed profile. -/
theorem ServiceInvariant.transition_from_control
    (invariant : menu.ServiceInvariant scheduler predicate)
    (initial : PMF app.State) (horizon : Nat)
    (control : app.Control) (after : app.ProtocolState) (joint : Principal → Option app.Action)
    (valid : predicate control.execution)
    (legal : (menu.protocol initial horizon scheduler).Legal (some control) joint)
    (reached : after ∈ (app.transition initial horizon scheduler (some control) joint).support) :
    ∃ next, after = some next ∧ predicate next.execution := by
  rcases control with ⟨remaining, actor, execution⟩
  cases actor with
  | some who =>
      have localLegal := legal.2 who
      cases selected : joint who with
      | none => simp [selected, protocol, ReactiveApplication.actor] at localLegal
      | some action =>
          rw [selected] at localLegal
          cases (PMF.mem_support_pure_iff _ _).mp reached
          refine ⟨_, rfl, ?_⟩
          simpa only [selected, Option.getD_some] using
            invariant.respond execution who action valid localLegal.2
  | none =>
      cases remaining with
      | zero => cases (PMF.mem_support_pure_iff _ _).mp reached; exact ⟨_, rfl, valid⟩
      | succ remaining =>
          obtain ⟨command, selected, moved⟩ :=
            Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
          obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
          exact ⟨_, rfl, invariant.environment execution next command valid selected supported⟩

theorem ServiceInvariant.transition (invariant : menu.ServiceInvariant scheduler predicate)
    (initial : PMF app.State) (horizon : Nat)
    (setup : ∀ state ∈ initial.support, predicate (Execution.initial app state))
    (before after : app.ProtocolState) (joint : Principal → Option app.Action)
    (valid : serviceInvariant predicate before)
    (legal : (menu.protocol initial horizon scheduler).Legal before joint)
    (reached : after ∈ (app.transition initial horizon scheduler before joint).support) :
    serviceInvariant predicate after := by
  cases before with
  | none =>
      obtain ⟨state, supported, rfl⟩ := PMF.support_map .. ▸ reached
      exact setup state supported
  | some control =>
    obtain ⟨_, rfl, good⟩ := invariant.transition_from_control initial horizon control after joint
      valid legal reached
    exact good

theorem ServiceInvariant.history (invariant : menu.ServiceInvariant scheduler predicate)
    (initial : PMF app.State) (horizon : Nat)
    (setup : ∀ state ∈ initial.support, predicate (Execution.initial app state)) :
    ∀ {state} (_trace : (menu.protocol initial horizon scheduler).Trace state),
      serviceInvariant predicate state
  | _, .start => trivial
  | _, .extend prior joint legal reached =>
      invariant.transition initial horizon setup _ _ joint
        (invariant.history initial horizon setup prior) legal reached

end Interaction.ReactiveApplication.ResponseMenu
