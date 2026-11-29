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
  /-- The first public release clock, when the recipient may read this stream.
  An unrestricted route can deliver immediately upon emission. -/
  release : Player → List app.PublicObservation → app.PublicObservation → Option Nat :=
    fun _ _ _ => some 0

variable (delivery : Delivery app)

def Delivery.releaseAt (execution : app.Execution) (who : Player) : Option Nat :=
  delivery.release who (execution.environmentRecall.map (fun entry =>
    entry.beforeView.application)) (app.observePublic execution.application)

/-- The transport retains the authentic emission records that have arrived
by this callback. Their envelope identities are unchanged. -/
def Delivery.arrived (execution : app.Execution) (who : Player) : List app.TrafficRecord :=
  let current := app.observePublic execution.application
  match delivery.releaseAt app execution who with
  | none => []
  | some opened =>
    (app.executionTraffic execution).filter fun record =>
      max (delivery.clock record.observation) opened + delivery.delay who record ≤
        delivery.clock current

/-- Player pending observations are arrivals that remain pending. -/
def Delivery.sample (execution : app.Execution) (who : Player) : Finset (MessageId Player) :=
  ((delivery.arrived app execution who).map (Message.id ∘ TrafficRecord.envelope)).toFinset ∩
    (execution.network.pending.map Message.id).toFinset

/-- After release an earlier packet can be learned at any callback for which
the actual route has delivered it and it remains pending. -/
theorem Delivery.mem_sample_iff (execution : app.Execution) (who : Player)
    (id : MessageId Player) (opened : Nat)
    (released : delivery.releaseAt app execution who = some opened) :
    id ∈ delivery.sample app execution who ↔
      (∃ record ∈ app.executionTraffic execution, record.envelope.id = id ∧
        max (delivery.clock record.observation) opened + delivery.delay who record ≤
          delivery.clock (app.observePublic execution.application)) ∧
      id ∈ (execution.network.pending.map Message.id).toFinset := by
  simp only [Delivery.sample, Delivery.arrived, released, Finset.mem_inter, List.mem_toFinset,
    List.mem_map, Function.comp_apply, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨record, ⟨written, timely⟩, same⟩, remaining⟩
    exact ⟨⟨record, written, same, timely⟩, remaining⟩
  · rintro ⟨⟨record, written, same, timely⟩, remaining⟩
    exact ⟨⟨record, ⟨written, timely⟩, same⟩, remaining⟩

/-- Player activation uses arrivals by the callback clock. The other commands
use the contract's usual submission, inclusion and application mechanics. -/
def environmentStep (execution : app.Execution) : app.Command → PMF app.Execution
  | .activate who =>
      PMF.pure (execution.sampledActivation app who (delivery.sample app execution who))
  | .wait => execution.environmentStep app .wait
  | .include id => execution.environmentStep app (.include id)
  | .application command => execution.environmentStep app (.application command)

/-- The service chooses a command and executes it before the next client
boundary. A driver can run transport and builder steps in their own order. -/
abbrev Driver := app.Execution → PMF (app.Command × app.Execution)

/-- Run an external scheduler followed by a specified environment action. -/
def drive (scheduler : app.Scheduler) (step : app.Execution → app.Command → PMF app.Execution) :
    Driver app := fun execution =>
  (scheduler execution.environmentRecall (execution.observeEnvironment app)).bind fun command =>
    (step execution command).map (Prod.mk command)

variable (driver : Driver app) (initial : PMF app.State) (horizon : Nat)
  (scheduler : app.Scheduler)

def transition (state : app.ProtocolState) (joint : Player → Option app.Action) :
    PMF app.ProtocolState :=
  match state with
  | none => app.transition initial horizon scheduler none joint
  | some control =>
      match control.actor with
      | some _ => app.transition initial horizon scheduler (some control) joint
      | none =>
          match control.remaining with
          | 0 => app.transition initial horizon scheduler (some control) joint
          | remaining + 1 => (driver control.execution).map fun (command, next) =>
              some ⟨remaining, command.actor? app, next⟩

/-- An independent raw protocol with timed arrivals on every actual callback. -/
def protocol : ExecutionProtocol Player :=
  { app.protocol initial horizon scheduler with
    step := fun state joint => transition app driver initial horizon scheduler state joint.1 }

/-- The finite-menu game retains the same response syntax and admissibility,
with the timed kernel governing actual execution. -/
def menuProtocol (menu : app.ResponseMenu) : ExecutionProtocol Player :=
  { menu.protocol initial horizon scheduler with
    step := fun state joint => transition app driver initial horizon scheduler state joint.1 }

def signals (menu : app.ResponseMenu) :
    InfoSignals (menuProtocol app driver initial horizon scheduler menu) where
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
    ∀ {state} (trace : (menuProtocol app driver initial horizon scheduler menu).Trace state),
      (signals app driver initial horizon scheduler menu).infoOf who trace =
        app.observe who state
  | _, .start => rfl
  | _, .extend _ _ _ _ => rfl

def information (menu : app.ResponseMenu) :
    InformationModel (menuProtocol app driver initial horizon scheduler menu) where
  toInfoSignals := signals app driver initial horizon scheduler menu
  menu who info := (menu.information initial horizon scheduler).menu who info
  menu_adequate := by
    intro who state trace choice
    rw [infoOf app driver initial horizon scheduler]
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
