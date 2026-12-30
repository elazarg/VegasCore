module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.InitialState
public import GameTheoryExtensions.Math.Probability.Expectation
public import Vegas.Expr.Simple
public import GameTheoryExtensions.Math.Probability.Uniform

@[expose] public section

/-! # A client facing two source opponents in a private-bit prediction game -/

noncomputable section

namespace Vegas.Examples.CoalitionPrediction

open SourceProgram GameTheory.Math.Probability

abbrev Player := Fin 3
abbrev sender : Player := 0
abbrev receiver : Player := 1
abbrev client : Player := 2

def context : SourceCtx Player simpleExpr :=
  [(0, .privateInput sender .bool), (1, .commitment receiver .bool), (2, .commitment client .bool)]

def program : SourceProgram Player simpleExpr context {1, 2} :=
  .reveal 3 receiver 1 (by decide) (.there .here) (by decide) <|
  .reveal 4 client 2 (by decide) (.there (.there (.there .here))) (by decide) <|
  .ret []

def draw (bit : Bool) : State simpleExpr context :=
  Env.cons bit (Env.cons (.success true) (Env.cons (.success true) (Env.empty _)))

def setup (prior : PMF Bool) : Setup (Player := Player) (L := simpleExpr) where
  context := context
  namesNodup := by decide
  initialDistribution := prior.map draw
  sealedInputs := {1, 2}
  program := program
  sealedInputs_eq := by decide
  disqualificationTransfers := fun _ => 0

/-- The receiver predicts true by opening. The client always opens its own commitment. -/
def instructions (guess : Bool) : BehavioralProfile program := fun _ =>
  ⟨fun _ _ _ => PMF.pure guess, fun _ _ _ => PMF.pure true, PUnit.unit⟩

structure Result where
  bit : Bool
  prediction : Bool
  clientOpened : Bool

def result (state : State simpleExpr program.terminalCtx) : Result :=
  ⟨state.get (.there (.there .here)), !((state.get (.there .here)).isFailure),
    !((state.get .here).isFailure)⟩

/-- A wrong prediction rewards the client only if it opens its own commitment. -/
def Result.win (r : Result) : Bool := r.clientOpened && (r.prediction != r.bit)

/-- The win predicate uses only the initial parameter and the two public publications. -/
theorem wins_parameterOutcome (prior : PMF Bool) (terminal : Config Player simpleExpr
    program.terminalCtx) :
    let outcome := (setup prior).parameterOutcome (fun initial => initial.get .here) terminal
    (result terminal.state).win = (!((outcome.2.values.get .here).isFailure) &&
      ((!((outcome.2.values.get (.there .here)).isFailure)) != outcome.1)) := rfl

def reward (won : Bool) : ℝ := if won then 1 else 0

private def firstView (bit : Bool) := (Config.initial (draw bit)).view receiver

private theorem sameView (bit : Bool) : firstView bit = firstView false := by
  suffices equal : sourceObserve receiver (draw bit) = sourceObserve receiver (draw false) by
    exact congrArg (fun observation => DecisionView.mk observation ⟨[]⟩ []) equal
  apply congrArg SourceObservation.mk
  funext name kind member
  cases member with
  | here => rfl
  | there member =>
    cases member with
    | here => rfl
    | there member =>
      cases member with
      | here => rfl
      | there member => cases member

private def decision (profile : BehavioralProfile program) : PMF Bool :=
  (profile receiver).1 rfl (firstView false) (by decide)

private theorem client_run {α : Type} (observe : Result → α) (profile : BehavioralProfile program)
    (opens : profile client = instructions false client) (bit : Bool) :
    (SourceProgram.run program profile (draw bit)).map (fun z => observe (result z.state)) =
      (decision profile).map (fun guess => observe ⟨bit, guess, true⟩) := by
  let initial := Config.initial (draw bit)
  have active : receiver ∉ initial.disqualified := by cases bit <;> decide
  have choice : (profile receiver).1 rfl (firstView bit) (by exact active) = decision profile := by
    exact congrArg (fun v : {v : DecisionView receiver context // receiver ∉ v.disqualified} =>
      (profile receiver).1 rfl v.1 v.2)
      (Subtype.ext (a1 := ⟨firstView bit, active⟩) (a2 := ⟨firstView false, by decide⟩)
        (sameView bit))
  simp only [SourceProgram.run, program, runFrom, PMF.map_bind, revealKernel]
  change ((profile receiver).1 rfl (firstView bit) _).bind _ = _
  rw [choice]
  change _ = (decision profile).bind (fun guess => PMF.pure (observe ⟨bit, guess, true⟩))
  apply congrArg (PMF.bind (decision profile))
  funext guess
  have live : client ∉ (revealSuccessor 3 HasVar.here.there (Config.initial (draw bit))
      guess).disqualified := by cases bit <;> cases guess <;> decide
  simp only [afterReveal, opens, instructions, dite_eq_right live, PMF.pure_bind, PMF.pure_map]
  cases guess <;> cases bit <;> rfl

/-- Every pair of behavioral source opponents gives the opening client a fair win,
including opponents that randomize or withhold. -/
theorem source_client_value (profile : BehavioralProfile program)
    (opens : profile client = instructions false client) :
    expect (((setup (uniformLaw Bool)).run profile).map (fun z => (result z.state).win)) reward =
      1 / 2 := by
  simp only [Setup.run, setup, PMF.bind_map, PMF.map_bind, Function.comp_def,
    client_run Result.win profile opens]
  change expect ((uniformLaw Bool).bind fun bit => (decision profile).bind
    fun guess => PMF.pure (guess != bit)) reward = _
  rw [PMF.bind_comm, expect_bind_of_finite]
  have fair (guess : Bool) : expect ((uniformLaw Bool).bind fun bit =>
      PMF.pure (guess != bit)) reward = 1 / 2 := by
    rw [expect_bind_of_finite]
    cases guess <;> norm_num [expect_pure, expect_eq_sum, Fintype.sum_bool,
      toReal_uniformDistribution_apply, reward]
  simp only [fair, expect_constant]

/-- With a fixed correct prediction the source client earns zero for either draw,
regardless of the sender's policy. -/
theorem correct_prediction (bit : Bool) (policy : BehavioralPolicy sender program) :
    ((setup (PMF.pure bit)).run (Function.update (instructions bit) sender policy)).map
      (fun z => some (result z.state)) = PMF.pure (some ⟨bit, bit, true⟩) := by
  let profile := Function.update (instructions bit) sender policy
  have opens : profile client = instructions false client := by
    rw [show profile client = instructions bit client from Function.update_of_ne (by decide) ..]
    apply Prod.ext
    · funext impossible; exact (by decide : receiver ≠ client) impossible |>.elim
    · rfl
  have fixed : decision profile = PMF.pure bit := by
    simp only [decision, profile, Function.update_of_ne (by decide : receiver ≠ sender)]
    rfl
  have known := client_run some profile opens bit
  simp only [fixed, PMF.pure_map] at known
  simpa only [Setup.run, setup, PMF.pure_map, PMF.pure_bind] using known

end Vegas.Examples.CoalitionPrediction
