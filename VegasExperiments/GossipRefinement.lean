module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.GossipArrival
public import Interaction.ReactiveResponseMenu

@[expose] public section

/-! # Refining delivery inside a decision window

A physical transport may run many ordered events before a client acts.
Only its conditional distribution of useful arrivals enters this adapter.
The transport can depend on the full preceding execution.
-/

noncomputable section

namespace VegasExperiments.GossipArrival

open Interaction GameTheory.Protocol

variable {Player : Type} [DecidableEq Player] (app : ReactiveApplication Player)

/-- The arrivals by a decision boundary, conditional on the preceding
execution. A transport can obtain the law by running and projecting an
interleaved event process. -/
abbrev WindowLaw := app.Execution → Player → PMF (Finset (MessageId Player))

variable (delivery : WindowLaw app) (initial : PMF app.State) (horizon : Nat)
  (scheduler : app.Scheduler)

def transition : app.ProtocolState → (Player → Option app.Action) → PMF app.ProtocolState
  | none, joint => app.transition initial horizon scheduler none joint
  | some control, joint =>
    match control.actor, control.remaining with
    | none, remaining + 1 =>
      let execution := control.execution
      (scheduler execution.environmentRecall (execution.observeEnvironment app)).bind fun command =>
        let law := match command with
          | .activate who => (delivery execution who).map (execution.sampledActivation app who)
          | _ => execution.environmentStep app command
        law.map fun next => some ⟨remaining, command.actor? app, next⟩
    | _, _ => app.transition initial horizon scheduler (some control) joint

def protocol (menu : app.ResponseMenu) : ExecutionProtocol Player :=
  { menu.protocol initial horizon scheduler with
    step := fun state joint => transition app delivery initial horizon scheduler state joint.1 }

/-- Compare the delivered view, after deduplicating what is already known.
This equality can hold for history-dependent transports with distinct
internal timing and repeat arrivals. It is independent of player policies. -/
def Matches : Prop := ∀ execution who,
  (delivery execution who).map (fresh execution.network who) =
    (app.observePending who (execution.observationContext _)).map (fresh execution.network who)

theorem transition_eq (matched : Matches app delivery) :
    transition app delivery initial horizon scheduler =
      app.transition initial horizon scheduler := by
  funext state joint
  cases state with
  | none => rfl
  | some control =>
    rcases control with ⟨remaining, actor, execution⟩
    cases actor with
    | some who => rfl
    | none =>
      cases remaining with
      | zero => rfl
      | succ remaining =>
        dsimp only [transition, ReactiveApplication.transition]
        congr 1
        funext command
        cases command with
        | wait | «include» _ | application _ => rfl
        | activate who =>
          simp only [decision_delivery_law app execution who _ (matched execution who)]

/-- A transport with the same decision-window observations implements the
same bounded raw game. In particular it can reuse a compiled assessment. -/
theorem protocol_eq (menu : app.ResponseMenu) (matched : Matches app delivery) :
    protocol app delivery initial horizon scheduler menu =
      menu.protocol initial horizon scheduler := by
  simp only [protocol, transition_eq app delivery initial horizon scheduler matched]
  rfl

/-- A stateful transport can record only first delivery. This changes its
sample when an already-known packet appears while leaving every legal move
and every player's recall intact. -/
theorem firstDelivery_matches :
    Matches app (fun execution who =>
      (app.observePending who (execution.observationContext _)).map
        (fresh execution.network who)) := by
  intro execution who
  rw [PMF.map_comp]
  congr 1
  funext sample
  ext id
  simp only [Function.comp_apply, fresh, Finset.mem_filter]
  tauto

end VegasExperiments.GossipArrival
