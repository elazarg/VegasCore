module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TimedRuntime
public import GameTheoryExtensions.Protocol.MenuRestriction
public import GameTheoryExtensions.Math.Probability.Support

@[expose] public section

/-! # Transport when delivered samples reproduce a reference kernel -/

noncomputable section

namespace VegasExperiments.TimedRuntime

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] (app : ReactiveApplication Player)
  (driver : Driver app) (initial : PMF app.State) (horizon : Nat)
  (scheduler : app.Scheduler)

local notation "kernel" => app.transition initial horizon scheduler
local notation "raw" => app.protocol initial horizon scheduler

theorem transition_eq_of_driver_agreement
    (agrees : ∀ (control : app.Control), (raw).Trace (some control) →
      driver control.execution = drive app scheduler
        (fun execution command => execution.environmentStep app command) control.execution)
    {state} (trace : (raw).Trace state) (joint : Player → Option app.Action) :
    kernel state joint = transition app driver initial horizon scheduler state joint := by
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
              simp only [ReactiveApplication.transition, transition]
              rw [agrees ⟨remaining + 1, none, execution⟩ trace]
              simp only [drive, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Deliveries need agree only at reads reached with legal responses.
The other commands use the shared application and publication mechanics. -/
theorem transition_eq_of_activation_agreement (delivery : Delivery app)
    (agrees : ∀ (control : app.Control), (raw).Trace (some control) →
      ∀ who, (.activate who : app.Command) ∈
        (scheduler control.execution.environmentRecall
          (control.execution.observeEnvironment app)).support →
      app.observePending who (control.execution.observationContext _) =
        PMF.pure (delivery.sample app control.execution who))
    {state} (trace : (raw).Trace state) (joint : Player → Option app.Action) :
    kernel state joint = transition app (drive app scheduler (environmentStep app delivery))
      initial horizon scheduler state joint := by
  refine transition_eq_of_driver_agreement _ _ _ _ _ ?_ trace joint
  intro control prior
  unfold drive
  apply bind_congr_on_support _
  intro command selected
  cases command with
  | wait | «include» _ | application _ => rfl
  | activate who =>
      dsimp only
      simp only [environmentStep, Execution.activation_samples, agrees _ prior who selected,
        PMF.pure_map]

local notation "timedKernel" => transition app driver initial horizon scheduler

variable (agrees : ∀ {state : app.ProtocolState},
    (app.protocol initial horizon scheduler).Trace state →
    ∀ joint : Player → Option app.Action, app.transition initial horizon scheduler state joint =
      transition app driver initial horizon scheduler state joint)
  (menu : app.ResponseMenu)

/-- Map raw timed histories back to the reference when the kernels agree
on all legal prefixes. -/
def recoverRawTrace : ∀ {state},
    (protocol app driver initial horizon scheduler).Trace state → (raw).Trace state
  | _, .start => .start
  | target, .extend (source := state) prior joint legal realized => by
      let source := recoverRawTrace prior
      refine .extend source joint legal ?_
      change target ∈ ((kernel) state joint).support
      rw [agrees source joint]
      exact realized

local notation "base" => menu.protocol initial horizon scheduler
local notation "baseModel" => menu.information initial horizon scheduler
local notation "timed" => menuProtocol app driver initial horizon scheduler menu
local notation "timedModel" => information app driver initial horizon scheduler menu

def transportTrace : ∀ {state}, (base).Trace state → (timed).Trace state
  | _, .start => .start
  | target, .extend (source := state) prior joint legal realized => by
      refine .extend (transportTrace prior) joint legal ?_
      change target ∈ ((timedKernel) state joint).support
      rw [← agrees (menu.toRawTrace initial horizon scheduler prior) joint]
      exact realized

def recoverTrace : ∀ {state}, (timed).Trace state → (base).Trace state
  | _, .start => .start
  | target, .extend (source := state) prior joint legal realized => by
      let source := recoverTrace prior
      refine .extend source joint legal ?_
      change target ∈ ((kernel) state joint).support
      rw [agrees (menu.toRawTrace initial horizon scheduler source) joint]
      exact realized

@[simp] theorem recover_transport :
    ∀ {state} (trace : (base).Trace state),
      recoverTrace app driver initial horizon scheduler agrees menu
        (transportTrace app driver initial horizon scheduler agrees menu trace) = trace
  | _, .start => rfl
  | _, .extend prior joint _ _ => by
      simp only [recoverTrace, transportTrace, Trace.extend.injEq]
      exact ⟨trivial, heq_of_eq (recover_transport prior), trivial⟩

@[simp] theorem transport_recover :
    ∀ {state} (trace : (timed).Trace state),
      transportTrace app driver initial horizon scheduler agrees menu
        (recoverTrace app driver initial horizon scheduler agrees menu trace) = trace
  | _, .start => rfl
  | _, .extend prior joint _ _ => by
      simp only [recoverTrace, transportTrace, Trace.extend.injEq]
      exact ⟨trivial, heq_of_eq (transport_recover prior), trivial⟩

@[simp] theorem transport_length :
    ∀ {state} (trace : (base).Trace state),
      (transportTrace app driver initial horizon scheduler agrees menu trace).length =
        trace.length
  | _, .start => rfl
  | _, .extend prior _ _ _ => congrArg Nat.succ (transport_length prior)

/-- The laws agree on all legal histories, including those missing from the
prescribed profile. The history map is onto the timed histories. -/
def historyEquiv : (base).History ≃ (timed).History where
  toFun history := ⟨history.state,
    transportTrace app driver initial horizon scheduler agrees menu history.trace⟩
  invFun history := ⟨history.state,
    recoverTrace app driver initial horizon scheduler agrees menu history.trace⟩
  left_inv history := by cases history; simp
  right_inv history := by cases history; simp

/-- Literal menu and observation correspondence instantiates the existing
local-step restriction interface. Every target choice has a preimage. -/
def exactRestriction : (baseModel).ActionRestriction (timedModel) := by
  classical
  let history := (historyEquiv app driver initial horizon scheduler agrees menu).toEmbedding
  have observed (who : Player) (original : (base).History) :
      (timedModel).infoOf who (history original).trace =
        (baseModel).infoOf who original.trace := by
    change (signals app driver initial horizon scheduler menu).infoOf who _ =
      (menu.signals initial horizon scheduler).infoOf who original.trace
    rw [infoOf, menu.info]
    rfl
  refine {
    history := history
    information := fun _ => Function.Embedding.refl _
    choice := fun _ _ => Function.Embedding.refl _
    initial := rfl
    length := fun original => transport_length app driver initial horizon scheduler agrees
      menu original.trace
    terminal := fun _ => Iff.rfl
    active := fun _ _ => Iff.rfl
    observed := observed
    step := ?_ }
  intro original choices
  let targetChoices (who : Player) :
      (timedModel).Choice who ((timedModel).infoOf who (history original).trace) :=
    Eq.mp (congrArg ((timedModel).Choice who) (observed who original).symm) (choices who)
  change ((baseModel).localStep original choices).map history =
    (timedModel).localStep (history original) targetChoices
  by_cases stopped : (base).terminal original.state
  · have targetStopped : (timed).terminal (history original).state := stopped
    simp only [InformationModel.localStep, dite_eq_left stopped, dite_eq_left targetStopped,
      PMF.pure_map]
  · let joint := fun who => (choices who).1
    have allowed : (base).Legal original.state joint :=
      legal_of_legalOption stopped fun who =>
        ((baseModel).menu_adequate who original.trace (choices who).1).mp (choices who).2
    have targetRunning : ¬ (timed).terminal (history original).state := stopped
    have targetAllowed : (timed).Legal (history original).state joint := allowed
    rw [(baseModel).localStep_eq_of_joint original choices stopped joint allowed (fun _ => rfl)]
    rw [(timedModel).localStep_eq_of_joint (history original) targetChoices targetRunning joint
      targetAllowed ?_]
    · rw [map_bindOnSupport]
      apply bindOnSupport_congr_measure
      · exact agrees (menu.toRawTrace initial horizon scheduler original.trace) joint
      · intro target fromBase fromTimed
        rw [PMF.pure_map]
        rfl
    · intro who
      exact (timedModel).choice_cast_val (observed who original).symm
        (congrArg ((timedModel).Choice who) (observed who original).symm) (choices who)

end VegasExperiments.TimedRuntime
