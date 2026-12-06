module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRounds
public import GameTheoryExtensions.Math.Probability.FiniteRational

@[expose] public section

/-! # Exact rational laws for bounded physical execution -/

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- A bounded execution with finite rational nature and response laws has finite rational
terminal probabilities. The bounds and denominators may differ at every callback. -/
theorem finish_finiteRational {initial : PMF app.State} (horizon : Nat)
    {scheduler : app.Scheduler} {players : Principal → app.Policy}
    (start : FiniteRational initial)
    (schedule : ∀ past view, FiniteRational (scheduler past view))
    (environment : ∀ state cmd, FiniteRational (app.environment state cmd))
    (pending : ∀ who ctx, FiniteRational (app.observePending who ctx))
    (response : ∀ who past view, FiniteRational (players who past view))
    (state : app.ProtocolState) : FiniteRational (app.finish initial horizon scheduler players
      state) := by
  have resume (actor : Option Principal) (e : app.Execution) :
      FiniteRational (app.resume players actor e) := by
    cases actor with
    | none => exact .pure _
    | some who => exact (response who _ _).map _
  have step (e : app.Execution) (cmd : app.Command) :
      FiniteRational (e.environmentStep app cmd) := by
    unfold Execution.environmentStep
    apply FiniteRational.map
    cases cmd with
    | activate who => exact (pending who _).map _
    | application cmd => exact (environment _ cmd).map _
    | wait | «include» => exact .pure _
  have rounds (n : Nat) (e : app.Execution) :
      FiniteRational (app.runRounds scheduler players n e) := by
    induction n generalizing e with
    | zero => exact .pure _
    | succ n ih =>
      apply FiniteRational.bind _ (fun _ _ => ih _)
      apply (schedule _ _).bind
      exact fun cmd _ => (step e cmd).bind fun _ _ => resume _ _
  cases state with
  | none => exact start.bind fun _ _ => (rounds _ _).map _
  | some c => exact ((resume _ _).bind fun _ _ => rounds _ _).map _

end Interaction.ReactiveApplication
