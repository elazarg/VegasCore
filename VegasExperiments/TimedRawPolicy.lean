module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TimedClientExecution

@[expose] public section

/-! # Execution of unrestricted raw policies -/

noncomputable section

namespace VegasExperiments.TimedRuntime

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] (app : ReactiveApplication Player)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)
  (clients : Player → app.Policy)

local notation "reference" => app.protocol initial horizon scheduler
local notation "step" => app.controlStep initial horizon scheduler clients

private theorem next_hasTrace {before after : app.ProtocolState}
    (prior : (reference).Trace before) (moved : after ∈ (step before).support) :
    Nonempty ((reference).Trace after) := by
  by_cases stopped : app.terminal before
  · cases before with
    | none => exact stopped.elim
    | some control =>
        rcases control with ⟨remaining, actor, execution⟩
        rcases stopped with ⟨rfl, rfl⟩
        change after ∈ (PMF.pure _).support at moved
        cases (PMF.mem_support_pure_iff _ _).mp moved
        exact ⟨prior⟩
  · cases active : app.actor before with
    | none =>
        have legal : (reference).Legal before (fun _ => none) := by
          refine ⟨stopped, fun who => ?_⟩
          change app.actor before ≠ some who
          simp [active]
        rw [ReactiveApplication.controlStep, active] at moved
        exact ⟨prior.extend (fun _ => none) legal moved⟩
    | some owner =>
        cases before with
        | none => cases active
        | some control =>
            simp only [ReactiveApplication.controlStep, active] at moved
            obtain ⟨action, _, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp moved
            let joint (who : Player) := if who = owner then some action else none
            have legal : (reference).Legal (some control) joint := by
              refine ⟨stopped, fun who => ?_⟩
              by_cases same : who = owner
              · subst who
                simpa [joint, IsLegalJoint, ReactiveApplication.protocol] using active
              · simp [joint, same, ReactiveApplication.protocol, active, Ne.symm same]
            exact ⟨prior.extend joint legal reached⟩

local notation "rounds" => (fun (law : PMF app.ProtocolState) => PMF.bind law step)

private theorem trace_of_iteration (n : Nat) (state : app.ProtocolState)
    (supported : state ∈ (rounds^[n] (PMF.pure none)).support) :
    Nonempty ((reference).Trace state) := by
  induction n generalizing state with
  | zero =>
      change state ∈ (PMF.pure none).support at supported
      cases (PMF.mem_support_pure_iff _ _).mp supported
      exact ⟨.start⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply'] at supported
      let law : PMF app.ProtocolState := rounds^[n] (PMF.pure none)
      change state ∈ (law.bind step).support at supported
      obtain ⟨before, reached, moved⟩ := (PMF.mem_support_bind_iff law step state).mp supported
      obtain ⟨trace⟩ := ih before reached
      exact next_hasTrace app initial horizon scheduler clients trace moved

variable (driver : Driver app)
  (agrees : ∀ {state : app.ProtocolState},
    (app.protocol initial horizon scheduler).Trace state →
    ∀ joint : Player → Option app.Action, app.transition initial horizon scheduler state joint =
      transition app driver initial horizon scheduler state joint)

private def runLaw (kernel : app.ProtocolState → PMF app.ProtocolState) :
    Nat → PMF app.ProtocolState
  | 0 => PMF.pure none
  | n + 1 => (runLaw kernel n).bind kernel

omit [DecidableEq Player] in
private theorem runLaw_eq_iterate (kernel : app.ProtocolState → PMF app.ProtocolState) (n : Nat) :
    runLaw app kernel n =
      (fun (law : PMF app.ProtocolState) => law.bind kernel)^[n] (PMF.pure none) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runLaw, Function.iterate_succ_apply', ih]

include agrees in
private theorem law_eq (n : Nat) :
    runLaw app (clientStep app driver initial horizon scheduler clients) n = runLaw app step n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [runLaw, ih]
      apply bind_congr_on_support (runLaw app step n)
      intro state supported
      rw [runLaw_eq_iterate] at supported
      obtain ⟨trace⟩ := trace_of_iteration app initial horizon scheduler clients n state supported
      exact clientStep_eq app driver initial horizon scheduler agrees clients trace

include agrees in
/-- The comparison holds against every raw client policy, including policies
that cannot be represented by the bounded response menu. -/
theorem playClients_eq_finish :
    playClients app driver initial horizon scheduler clients =
      app.finish initial horizon scheduler clients none := by
  rw [playClients, ← runLaw_eq_iterate, law_eq app initial horizon scheduler clients driver agrees,
    runLaw_eq_iterate]
  exact app.iterate_eq_finish initial horizon scheduler clients (2 * horizon + 1) none le_rfl

end VegasExperiments.TimedRuntime
