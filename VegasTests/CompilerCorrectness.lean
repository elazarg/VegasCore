module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Correctness
public import Vegas.Game.Program.ProtocolNash
public import VegasExamples.ProgramPayouts.Ledger

@[expose] public section

/-! # Failed binding and withholding on the actual bounded ledger

The clients execute omission, opaque admission, Boolean value bindings and
attempt choices in the same checked payout ledger. The exact terminal configuration
retains typed variables, public disqualification timing and executable payouts jointly.
-/

noncomputable section

namespace VegasTests.CompilerCorrectness

open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.ProgramPayouts
open Vegas.Examples.ProgramPayoutsLedger

def chosenProfile (bonus : Int) (binding : Option (PublicationResult Bool))
    (attempt : Bool) :
    BehavioralProfile (program bonus) := fun _ =>
  (fun _ _ _ => PMF.pure binding, (fun _ _ _ => PMF.pure attempt, PUnit.unit))

def fullRules (bonus : Int) : AdmissionRules (program bonus) :=
  AdmissionRules.full (program bonus)

private theorem permitted (bonus : Int) (binding : Option (PublicationResult Bool))
    (attempt : Bool)
    (who : Player) :
    (chosenProfile bonus binding attempt who).Admitted (program bonus) (fullRules bonus) := by
  constructor
  · intro _ _ _ selected _
    cases selected with
    | none => trivial
    | some result => cases result <;> trivial
  · trivial

def terminal (bonus : Int) (binding : Option (PublicationResult Bool)) (attempt : Bool) :
    State simpleExpr (program bonus).terminalCtx × Disqualifications Player :=
  (Env.cons (if attempt then binding.getD .failure else .failure)
      (Env.cons (binding.getD .failure) initial),
    ⟨[if binding.isNone then none else
        if attempt && (binding.getD .failure).isSuccess then none else some .alice,
      if binding.isNone then some .alice else none]⟩)

/-- Includes successful bindings, omission, opaque admission, and voluntary withholding,
with their full typed output and executable payout in the bounded raw menu. -/
example (bonus : Int) (binding : Option (PublicationResult Bool)) (attempt : Bool) :
    let source := (setup bonus).encodeBehavioralProfile (fullRules bonus)
      (chosenProfile bonus binding attempt) (permitted bonus binding attempt)
    ((ledger bonus).rawMenu.information (ledgerInitialDistribution (setup bonus) (setup
      bonus).programOrderDependencies)
      (ledger bonus).horizon (ledger bonus).builder).runBehavioral
      ((ledger bonus).clientProfile (fullRules bonus) (ledger bonus).rawMenu
        (firstTurnTiming (turns := 1)) source)
      (2 * (ledger bonus).horizon + 1) |>.map
        (fun history => (ledgerSourceConfig? (setup bonus) (setup bonus).programOrderDependencies
          (ledger bonus).duration (leaks bonus) history.state).map fun output =>
            ((output.state, output.disqualifications),
              (program bonus).evaluatePayouts output.state)) =
      PMF.pure (some (terminal bonus binding attempt,
        (program bonus).evaluatePayouts (terminal bonus binding attempt).1)) := by
  dsimp only
  have law := (ledger bonus).firstTurnClientProfile_outcome_distribution (fullRules bonus)
    1
    ((setup bonus).encodeBehavioralProfile (fullRules bonus)
      (chosenProfile bonus binding attempt) (permitted bonus binding attempt))
    (fun output => (output, (program bonus).evaluatePayouts output.1))
  change _ = ((setup bonus).run ((setup bonus).decodeBehavioralProfile (fullRules bonus)
    ((setup bonus).encodeBehavioralProfile (fullRules bonus)
      (chosenProfile bonus binding attempt) (permitted bonus binding attempt)))).map
      (fun output => some ((output.state, output.disqualifications),
        (program bonus).evaluatePayouts output.state)) at law
  rw [Setup.decodeBehavioralProfile_encodeBehavioralProfile] at law
  have run : ((setup bonus).run (chosenProfile bonus binding attempt)).map
      (fun final => (final.state, final.disqualifications)) =
        PMF.pure (terminal bonus binding attempt) := by
    change ((PMF.pure initial).bind _).map _ = _
    rw [PMF.pure_bind]
    change ((PMF.pure binding).bind _).map _ = _
    rw [PMF.pure_bind]
    cases binding with
    | none =>
        change ((PMF.pure false).bind _).map _ = _
        rw [PMF.pure_bind]
        change (PMF.pure _).map _ = _
        rw [PMF.pure_map]
        cases attempt <;> rfl
    | some result =>
        change ((PMF.pure attempt).bind _).map _ = _
        rw [PMF.pure_bind]
        change (PMF.pure _).map _ = _
        rw [PMF.pure_map]
        cases result with
        | failure => cases attempt <;> rfl
        | success value => cases value <;> cases attempt <;> rfl
  have projected := congrArg (PMF.map (fun output =>
    some (output, (program bonus).evaluatePayouts output.1))) run
  simp only [PMF.map_comp, Function.comp_def, PMF.pure_map] at projected
  rw [projected] at law
  exact law

end VegasTests.CompilerCorrectness
