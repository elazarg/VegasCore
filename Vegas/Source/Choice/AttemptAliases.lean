module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.PublicObservation

@[expose] public section

/-! # Ineffective attempt choices are private action aliases

A rejected attempt and withholding have the same typed cells, obligations,
and publication status. Only the owner's action history differs. Whether a
attempt would be effective is determined by that owner's observation and
the registry and publication status fixed at the program point.

These are operational facts about the source executor. They do not
assert that an arbitrary strategy can discard its private action history.
-/

noncomputable section

namespace Vegas

variable {Player : Type} [DecidableEq Player] {L : IExpr}

/-- Complete an observation to evaluate guards. Hidden cells receive arbitrary
values; the completed state is never supplied to a strategic activation. -/
def SourceObservation.guardState {who : Player} {Γ : SourceCtx Player L}
    (view : SourceObservation L who Γ) : State L Γ := fun _ cell selected =>
  match cell with
  | .publicData _ | .publication _ => view.cells.get selected
  | .commitment _ _ => (view.cells.get selected).getD .failure
  | .privateInput _ payload => (view.cells.get selected).getD (L.someValue payload)

theorem SourceObservation.observe_guardState {who : Player} {Γ : SourceCtx Player L}
    (state : State L Γ) :
    sourceObserve who (sourceObserve who state).guardState = sourceObserve who state := by
  apply sourceObserve_congr
  · intro name payload selected
    rfl
  · intro name payload selected
    rfl
  · intro name payload selected
    simp only [guardState, Env.get, sourceObserve, ↓reduceIte, Option.getD_some]
  · intro name payload selected
    simp only [guardState, Env.get, sourceObserve, ↓reduceIte, Option.getD_some]

end Vegas

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr}
  {Γ : SourceCtx Player L} {name : VarId} {owner : Player} {payload : L.Ty}

/-- The reveal's publication, including disqualification and deferred guard checks. -/
def attemptResult (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (config : Config Player L Γ) (attempt : Bool) : PublicationResult (L.Val payload) :=
  (revealSuccessor published source config attempt).state.get .here

@[simp] theorem attemptResult_false (published : VarId)
    (source : HasVar Γ name (.commitment owner payload)) (config : Config Player L Γ) :
    attemptResult published source config false = .failure := by
  simp [attemptResult, revealSuccessor]

/-- Guard rejection is observable before choosing, without reading any other
player's unpublished binding or private input. -/
theorem attemptResult_observation_congr (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (left right : Config Player L Γ)
    (registry : left.registry = right.registry)
    (revelations : @left.revelations = @right.revelations)
    (sameView : left.view owner = right.view owner)
    (attempt : Bool) :
    attemptResult published source left attempt =
      attemptResult published source right attempt := by
  have observed := congrArg DecisionView.observation sameView
  have disqualifications := congrArg DecisionView.disqualified sameView
  change left.disqualified = right.disqualified at disqualifications
  have own : left.state.get source = right.state.get source := by
    have same := congrArg (fun view => view.cells.get source) observed
    change (if owner = owner then some (left.state.get source) else none) =
      (if owner = owner then some (right.state.get source) else none) at same
    simpa only [ite_true, Option.some.injEq] using same
  have publicEq {x τ} (cell : HasVar Γ x (.publicData τ)) :
      left.state.get cell = right.state.get cell :=
    congrArg (fun view => view.cells.get cell) observed
  have publicationEq {x τ} (cell : HasVar Γ x (.publication τ)) :
      left.state.get cell = right.state.get cell :=
    congrArg (fun view => view.cells.get cell) observed
  have accepted (proposal : PublicationResult (L.Val payload)) :
      (right.registry.completedBy (published := published) right.revelations source).all
          (·.accepts (Revelations.reveal (published := published) right.revelations source)
            (Env.cons (Val := CellVal (Player := Player) L) (x := published)
              (τ := .publication payload) proposal left.state)) =
        (right.registry.completedBy (published := published) right.revelations source).all
          (·.accepts (Revelations.reveal (published := published) right.revelations source)
            (Env.cons (Val := CellVal (Player := Player) L) (x := published)
              (τ := .publication payload) proposal right.state)) := by
    refine congrArg (List.all _) (funext fun obligation => ?_)
    exact Obligation.accepts_congr obligation _ _ _
      (fun cell => match cell with | .there prior => publicEq prior)
      (fun cell => match cell with
        | .here => rfl
        | .there prior => publicationEq prior)
  simp only [attemptResult, revealSuccessor, Env.cons_get_here, registry, revelations, own,
    disqualifications]
  rw [accepted]

/-- The canonical Boolean choice suppresses an ineffective request to reveal. -/
def effectiveAttempt (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (config : Config Player L Γ) (attempt : Bool) : Bool :=
  match attemptResult published source config attempt with
  | .failure => false
  | .success _ => true

@[simp] theorem effectiveAttempt_false (published : VarId)
    (source : HasVar Γ name (.commitment owner payload)) (config : Config Player L Γ) :
    effectiveAttempt published source config false = false := by
  rw [effectiveAttempt, attemptResult_false]

theorem effectiveAttempt_observation_congr (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (left right : Config Player L Γ)
    (registry : left.registry = right.registry)
    (revelations : @left.revelations = @right.revelations)
    (observed : left.view owner = right.view owner)
    (attempt : Bool) :
    effectiveAttempt published source left attempt =
      effectiveAttempt published source right attempt := by
  unfold effectiveAttempt
  rw [attemptResult_observation_congr published source left right registry revelations
    observed attempt]

theorem attemptResult_effectiveAttempt (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (config : Config Player L Γ) (attempt : Bool) :
    attemptResult published source config
        (effectiveAttempt published source config attempt) =
      attemptResult published source config attempt := by
  cases attempt with
  | false => rw [effectiveAttempt_false]
  | true =>
    cases result : attemptResult published source config true with
    | failure => simp only [effectiveAttempt, result, attemptResult_false]
    | success value => simp only [effectiveAttempt, result]

theorem effectiveAttempt_idempotent (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (config : Config Player L Γ) (attempt : Bool) :
    effectiveAttempt published source config
        (effectiveAttempt published source config attempt) =
      effectiveAttempt published source config attempt := by
  exact congrArg (fun result : PublicationResult (L.Val payload) =>
      match result with | .failure => false | .success _ => true)
    (attemptResult_effectiveAttempt published source config attempt)

/-- The owner computes the effective choice from its actual view and the static
guard registry and publication positions at this instruction. -/
def effectiveAttemptView (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (registry : Registry Γ) (revelations : Revelations Γ)
    (view : DecisionView owner Γ) (attempt : Bool) : Bool :=
  effectiveAttempt published source
    ⟨view.observation.guardState, registry, revelations, fun _ => view.history,
      view.disqualifications⟩
    attempt

theorem effectiveAttemptView_observe (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (config : Config Player L Γ) (attempt : Bool) :
    effectiveAttemptView published source config.registry config.revelations
        (config.view owner) attempt =
      effectiveAttempt published source config attempt := by
  unfold effectiveAttemptView
  have sameView := congrArg (fun observed =>
      (⟨observed, config.disqualifications, config.history owner⟩ : DecisionView owner Γ))
    (SourceObservation.observe_guardState config.state)
  exact effectiveAttempt_observation_congr published source
    ⟨(sourceObserve owner config.state).guardState, config.registry,
      config.revelations, fun _ => config.history owner, config.disqualifications⟩ config rfl rfl
    sameView attempt

@[simp] theorem effectiveAttemptView_false (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (registry : Registry Γ) (revelations : Revelations Γ)
    (view : DecisionView owner Γ) :
    effectiveAttemptView published source registry revelations view false = false :=
  effectiveAttempt_false ..

theorem effectiveAttemptView_idempotent (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (registry : Registry Γ) (revelations : Revelations Γ)
    (view : DecisionView owner Γ) (attempt : Bool) :
    effectiveAttemptView published source registry revelations view
        (effectiveAttemptView published source registry revelations view attempt) =
      effectiveAttemptView published source registry revelations view attempt :=
  effectiveAttempt_idempotent ..

/-- An effective true choice contains an authentic binding value. -/
theorem effectiveAttemptView_authentic (published : VarId)
    (source : HasVar Γ name (.commitment owner payload))
    (registry : Registry Γ) (revelations : Revelations Γ)
    (view : DecisionView owner Γ) (attempt : Bool) :
    (effectiveAttemptView published source registry revelations view attempt &&
        ((view.observation.cells.get source).getD .failure).isSuccess) =
      effectiveAttemptView published source registry revelations view attempt := by
  cases binding : (view.observation.cells.get source).getD .failure with
  | success value => simp only [PublicationResult.isSuccess, Bool.and_true]
  | failure =>
      let config : Config Player L Γ :=
        ⟨view.observation.guardState, registry, revelations, fun _ => view.history,
          view.disqualifications⟩
      have unopenable : config.state.get source = .failure := binding
      have rejected : attemptResult published source config attempt = .failure := by
        simp only [attemptResult, revealSuccessor, Env.cons_get_here, unopenable, ite_self]
      change (effectiveAttempt published source config attempt &&
        PublicationResult.failure.isSuccess) = effectiveAttempt published source config attempt
      simp only [effectiveAttempt, rejected, PublicationResult.isSuccess, Bool.and_false]

end Vegas.SourceProgram
