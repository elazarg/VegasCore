module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TimedEquilibrium
public import Interaction.ReactiveLocalContinuation

@[expose] public section

/-! # Running decoded clients against an independent service driver -/

noncomputable section

namespace VegasExperiments.TimedRuntime

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] (app : ReactiveApplication Player)
  (driver : Driver app) (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

def clientStep (clients : Player → app.Policy) (state : app.ProtocolState) :
    PMF app.ProtocolState :=
  match app.actor state with
  | none => transition app driver initial horizon scheduler state (fun _ => none)
  | some who => match state with
    | none => PMF.pure none
    | some control => (clients who (control.execution.logs who)
        (control.execution.observe app who)).bind fun action =>
          transition app driver initial horizon scheduler state (fun observer =>
            if observer = who then some action else none)

/-- Run physical client policies, querying only the active client's own
view. The service at each boundary is the supplied driver. -/
def playClients (clients : Player → app.Policy) : PMF app.ProtocolState :=
  (fun law => law.bind (clientStep app driver initial horizon scheduler clients))^[2 * horizon + 1]
    (PMF.pure none)

variable (agrees : ∀ {state : app.ProtocolState},
    (app.protocol initial horizon scheduler).Trace state →
    ∀ joint : Player → Option app.Action, app.transition initial horizon scheduler state joint =
      transition app driver initial horizon scheduler state joint)

include agrees in
theorem clientStep_eq (clients : Player → app.Policy) {state : app.ProtocolState}
    (trace : (app.protocol initial horizon scheduler).Trace state) :
    clientStep app driver initial horizon scheduler clients state =
      app.controlStep initial horizon scheduler clients state := by
  cases active : app.actor state with
  | none => simp only [clientStep, controlStep, active, ← agrees trace]
  | some who =>
      cases state with
      | none => cases active
      | some control => simp only [clientStep, controlStep, active, ← agrees trace]

variable [Finite Player] (menu : app.ResponseMenu)

include agrees in
/-- Decoded clients run on the driver with the exact state law of its own
behavioral game, including the network and receipts used for settlement. -/
theorem playClients_decodeProfile
    (profile : Profile (menu.information initial horizon scheduler).behavioralSignature) :
    playClients app driver initial horizon scheduler
        (menu.decodeProfile initial horizon scheduler profile) =
      ((information app driver initial horizon scheduler menu).runBehavioral profile
        (2 * horizon + 1)).map History.state := by
  let clients := menu.decodeProfile initial horizon scheduler profile
  let reference := menu.information initial horizon scheduler
  let runBase (law : PMF app.ProtocolState) := law.bind
    (app.controlStep initial horizon scheduler clients)
  let runTarget (law : PMF app.ProtocolState) := law.bind
    (clientStep app driver initial horizon scheduler clients)
  have baseLaw (steps : Nat) :
      (runBase^[steps] (PMF.pure none)) =
        (reference.runBehavioral profile steps).map History.state :=
    (menu.run_map_controlSteps initial horizon scheduler profile steps
      (menu.protocol initial horizon scheduler).initHistory).symm
  have law (steps : Nat) : runTarget^[steps] (PMF.pure none) = runBase^[steps] (PMF.pure none) := by
    induction steps with
    | zero => rfl
    | succ steps ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        apply bind_congr_on_support _
        intro state supported
        rw [baseLaw, PMF.support_map] at supported
        obtain ⟨history, _, rfl⟩ := supported
        exact clientStep_eq app driver initial horizon scheduler agrees clients
          (menu.toRawTrace initial horizon scheduler history.trace)
  unfold playClients
  rw [show _ = runTarget^[(2 * horizon + 1)] (PMF.pure none) from rfl,
    law, baseLaw, run_state_eq_of_step_agreement app driver initial horizon scheduler menu agrees]

end VegasExperiments.TimedRuntime
