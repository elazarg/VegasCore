module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveProtocol

@[expose] public section

/-! # Invariants of a run at every legal history

Player responses are unrestricted. Environment obligations cover the commands
supported by the chosen observation-local builder. The resulting invariant
therefore holds at off-path subgame roots as well as during prescribed play.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

structure RunInvariant (builder : app.Builder)
    (predicate : app.Execution → Prop) : Prop where
  respond : ∀ execution who action, predicate execution →
    predicate (execution.respond app who action)
  environment : ∀ execution next command, predicate execution →
    command ∈ (builder execution.environmentRecall
      (execution.observeEnvironment app)).support →
    next ∈ (execution.environmentStep app command).support → predicate next

variable {app} {builder : app.Builder} {predicate : app.Execution → Prop}

def runInvariant (predicate : app.Execution → Prop) : app.ProtocolState → Prop
  | none => True
  | some control => predicate control.execution

theorem RunInvariant.transition (invariant : app.RunInvariant builder predicate)
    (initial : PMF app.State) (horizon : Nat)
    (setup : ∀ state ∈ initial.support, predicate (Execution.initial app state))
    (before after : app.ProtocolState) (joint : Principal → Option app.Action)
    (valid : runInvariant predicate before)
    (reached : after ∈ (app.transition initial horizon builder before joint).support) :
    runInvariant predicate after := by
  cases before with
  | none =>
      obtain ⟨state, supported, rfl⟩ := PMF.support_map .. ▸ reached
      exact setup state supported
  | some control =>
      rcases control with ⟨remaining, actor, execution⟩
      cases actor with
      | some who =>
          cases (PMF.mem_support_pure_iff _ _).mp reached
          exact invariant.respond execution who _ valid
      | none =>
          cases remaining with
          | zero => cases (PMF.mem_support_pure_iff _ _).mp reached; exact valid
          | succ remaining =>
              obtain ⟨command, selected, moved⟩ :=
                Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
              obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
              exact invariant.environment execution next command valid selected supported

theorem RunInvariant.history (invariant : app.RunInvariant builder predicate)
    (initial : PMF app.State) (horizon : Nat)
    (setup : ∀ state ∈ initial.support, predicate (Execution.initial app state)) :
    ∀ {state} (_trace : (app.protocol initial horizon builder).Trace state),
      runInvariant predicate state
  | _, .start => trivial
  | _, .extend prior joint _ reached =>
      invariant.transition initial horizon setup _ _ joint
        (invariant.history initial horizon setup prior) reached

end Interaction.ReactiveApplication
