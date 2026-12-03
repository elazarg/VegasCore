module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Reply
public import Vegas.Game.SourceServiceCompletion
public import Interaction.ReactiveRoundCongruence

@[expose] public section

/-! # The receiver's native binding and opening policy

After expiry the policy binds a selected answer and publishes it at the next
callback. It is admissible at every raw callback history.
-/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

/-- The receiver binds after expiry, opens at the next callback, then stays silent. -/
def replyPlayers (answer : Answer) (who : Player) : app.Policy := fun past _ => PMF.pure
  ⟨if who = bob then match past.length with
      | 1 => some (bindAnswer answer)
      | 2 => some (openAnswer answer)
      | _ => none
    else none⟩

def bobCall (execution : app.Execution) (submission : app.Submission) : app.Execution :=
  (recorded execution (.activate bob) execution.application).respond app bob ⟨some submission⟩

def receipt (execution : app.Execution) (serial : Nat) : app.Execution :=
  let id := (bob, serial)
  { execution.includePending app id with environmentRecall := execution.environmentRecall ++
      [⟨execution.observeEnvironment app, .include id⟩] }

theorem bob_activation_no_sample (execution : app.Execution)
    (clock : execution.application.clock ≠ 1) :
    execution.environmentStep app (.activate bob) =
      PMF.pure (recorded execution (.activate bob) execution.application) := by
  rw [ReactiveApplication.Execution.activation_samples]
  change (leaks bob _).map _ = _
  have quiet : leaks bob (execution.observationContext app) = PMF.pure ∅ := by
    unfold leaks
    simp only [show (execution.observationContext app).clock ≠ 1 from clock, and_false, ↓reduceIte]
  rw [quiet, PMF.pure_map]
  simp only [ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn_empty, recorded]

def sentBinding (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :=
  bobCall (afterExpiry bit label slot false) (bindAnswer answer)

def boundExecution (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :=
  receipt (sentBinding bit label slot answer) 0

def sentOpening (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :=
  bobCall (boundExecution bit label slot answer) (openAnswer answer)

def settledExecution (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :=
  receipt (sentOpening bit label slot answer) 1

def bindingMessage : Message Player app.Payload :=
  ⟨(bob, 0), ⟨.commitment bobBindEvent answerCandidate, none, some ⟨bobBindEvent⟩⟩⟩

def answerMessage (answer : Answer) : Message Player app.Payload :=
  ⟨(bob, 1), ⟨.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩,
    some ⟨answerCandidate, ⟨.range 0 5, answer⟩⟩, some ⟨bobRevealEvent⟩⟩⟩

theorem replyPlayers_admissible (q : Chance) (index : Fin 6) (who : Player) :
    menu.Admissible initial horizon (scheduler q) who (replyPlayers (answerValue index) who) := by
  intro control _ _ action supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  have covered : (⟨.range 0 5, answerValue index⟩ : Raw simpleExpr) ∈ bounds.values :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩)
  rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  by_cases isBob : who = bob
  · subst who
    simp only [ite_true]
    generalize (control.execution.logs bob).length = n
    cases n with
    | zero => trivial
    | succ n => cases n with
      | zero =>
        exact (bounds.submissions_mem _ _).mpr ⟨⟨by change 0 < horizon; decide, covered⟩, trivial⟩
      | succ n => cases n with
        | zero =>
          have capacity : 0 < horizon := by decide
          apply (bounds.submissions_mem _ (openAnswer (answerValue index))).mpr
          exact ⟨⟨⟨capacity, covered⟩, trivial⟩, capacity, covered⟩
        | succ _ => trivial
  · simp only [isBob, ↓reduceIte]

section
variable (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer)

local notation "start" => afterExpiry bit label slot false
local notation "bindingSent" => sentBinding bit label slot answer
local notation "bound" => boundExecution bit label slot answer
local notation "sent" => sentOpening bit label slot answer
local notation "endState" => settledExecution bit label slot answer

end

end Vegas.Examples.LateOpeningLedger
