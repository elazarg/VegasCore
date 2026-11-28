module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.TimedDelivery
public import Interaction.ReactiveResponseMenu

@[expose] public section

/-! # Clock-dependent delivery in the execution kernel -/

noncomputable section

namespace VegasExperiments.TimedRuntime

open Interaction GameTheory.Protocol GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] (app : ReactiveApplication Player)

/-- A channel chooses a delay when the authenticated envelope is emitted.
The choice can depend on its recipient, payload, and emission observation. -/
structure Delivery where
  clock : app.PublicObservation → Nat
  delay : Player → app.TrafficRecord → Nat

variable (delivery : Delivery app)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

/-- The transport retains the authentic emission records that have arrived
by this callback. Their envelope identities are unchanged. -/
def Delivery.arrived (execution : app.Execution) (who : Player) : List app.TrafficRecord :=
  (app.executionTraffic execution).filter fun record =>
    delivery.clock record.observation + delivery.delay who record ≤
      delivery.clock (app.observePublic execution.application)

/-- Player pending observations are arrivals that remain pending. -/
def Delivery.sample (execution : app.Execution) (who : Player) : Finset (MessageId Player) :=
  ((delivery.arrived app execution who).map (Message.id ∘ TrafficRecord.envelope)).toFinset ∩
    (execution.network.pending.map Message.id).toFinset

/-- Player activation uses arrivals by the callback clock. The other commands
use the contract's usual submission, inclusion and application mechanics. -/
def environmentStep (execution : app.Execution) : app.Command → PMF app.Execution
  | .activate who =>
      PMF.pure (execution.sampledActivation app who (delivery.sample app execution who))
  | .wait => execution.environmentStep app .wait
  | .include id => execution.environmentStep app (.include id)
  | .application command => execution.environmentStep app (.application command)

def transition : app.ProtocolState → (Player → Option app.Action) → PMF app.ProtocolState
  | none, joint => app.transition initial horizon scheduler none joint
  | some control, joint =>
      match control.actor with
      | some _ => app.transition initial horizon scheduler (some control) joint
      | none =>
          match control.remaining with
          | 0 => app.transition initial horizon scheduler (some control) joint
          | remaining + 1 =>
              (scheduler control.execution.environmentRecall
                (control.execution.observeEnvironment app)).bind fun command =>
                  (environmentStep app delivery control.execution command).map fun next =>
                    some ⟨remaining, command.actor? app, next⟩

/-- An independent raw protocol with timed arrivals on every actual callback. -/
def protocol : ExecutionProtocol Player :=
  { app.protocol initial horizon scheduler with
    step := fun state joint => transition app delivery initial horizon scheduler state joint.1 }

/-- The finite-menu game retains the same response syntax and admissibility,
with the timed kernel governing actual execution. -/
def menuProtocol (menu : app.ResponseMenu) : ExecutionProtocol Player :=
  { menu.protocol initial horizon scheduler with
    step := fun state joint => transition app delivery initial horizon scheduler state joint.1 }

def signals (menu : app.ResponseMenu) :
    InfoSignals (menuProtocol app delivery initial horizon scheduler menu) where
  PublicSignal := Unit
  PrivateSignal _ := app.Info
  initialPublic := ()
  initialPrivate _ := none
  publicSignal _ := ()
  privateSignal who event := app.observe who event.target
  InfoState _ := app.Info
  initInfo _ view _ := view
  pushInfo _ _ _ view _ := view

theorem infoOf (menu : app.ResponseMenu) (who : Player) :
    ∀ {state} (trace : (menuProtocol app delivery initial horizon scheduler menu).Trace state),
      (signals app delivery initial horizon scheduler menu).infoOf who trace =
        app.observe who state
  | _, .start => rfl
  | _, .extend _ _ _ _ => rfl

def information (menu : app.ResponseMenu) :
    InformationModel (menuProtocol app delivery initial horizon scheduler menu) where
  toInfoSignals := signals app delivery initial horizon scheduler menu
  menu who info := (menu.information initial horizon scheduler).menu who info
  menu_adequate := by
    intro who state trace choice
    rw [infoOf app delivery initial horizon scheduler]
    cases state with
    | none =>
        cases choice <;>
          simp [ReactiveApplication.observe, LegalOption, menuProtocol,
            ResponseMenu.protocol, ReactiveApplication.actor, ResponseMenu.information]
    | some control =>
        by_cases active : control.actor = some who
        all_goals cases choice
        all_goals simp [ReactiveApplication.observe, active, LegalOption,
          menuProtocol, ResponseMenu.protocol, ReactiveApplication.actor, ResponseMenu.available,
          ResponseMenu.information]

end VegasExperiments.TimedRuntime
