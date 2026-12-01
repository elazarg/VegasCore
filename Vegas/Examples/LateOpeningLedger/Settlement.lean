module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Reply
public import Vegas.Game.SourceServiceCompletion
public import Interaction.ReactiveRoundCongruence

@[expose] public section

/-! # Two attainable settlements following the same omitted opening -/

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

theorem sentBinding_pending (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    (sentBinding bit label slot answer).network.pending = [openingMessage bit, bindingMessage] := by
  change (beforeLottery bit label slot (slot == 0)).network.pending ++
    [⟨(bob, ((afterExpiry bit label slot false).network.nextSerial bob)),
      app.packet (registeredAnswer bit label false answer) bob _ (bindAnswer answer)⟩] = _
  rw [beforeLottery_pending, answer_binding_packet]
  fin_cases slot <;> rfl

theorem boundExecution_physical (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    (boundExecution bit label slot answer).application = boundAnswer bit label false answer := by
  let sent := sentBinding bit label slot answer
  have found : sent.network.lookup (bob, 0) = some bindingMessage := by
    rw [MessageNetwork.lookup, show sent.network.pending = _ from sentBinding_pending ..]
    rfl
  change (sent.includePending app (bob, 0)).application = _
  unfold ReactiveApplication.Execution.includePending
  rw [MessageNetwork.includePending, found]
  change (app.handle (registeredAnswer bit label false answer) bindingMessage).getD _ = _
  rw [bindingMessage, answer_binding_accepts]
  rfl

theorem boundExecution_network (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    (boundExecution bit label slot answer).network.pending = [openingMessage bit] ∧
    (boundExecution bit label slot answer).network.nextSerial bob = 1 := by
  let sent := sentBinding bit label slot answer
  have found : sent.network.lookup (bob, 0) = some bindingMessage := by
    rw [MessageNetwork.lookup, show sent.network.pending = _ from sentBinding_pending ..]
    rfl
  change (sent.includePending app (bob, 0)).network.pending = _ ∧
    (sent.includePending app (bob, 0)).network.nextSerial bob = 1
  unfold ReactiveApplication.Execution.includePending
  rw [MessageNetwork.includePending, found]
  change MessagePool.removeFirst (bob, 0) sent.network.pending = _ ∧ sent.network.nextSerial bob = 1
  rw [show sent.network.pending = _ from sentBinding_pending ..]
  fin_cases slot <;> exact ⟨rfl, rfl⟩

theorem sentOpening_pending (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    (sentOpening bit label slot answer).network.pending =
      [openingMessage bit, answerMessage answer] := by
  let bound := boundExecution bit label slot answer
  change bound.network.pending ++ [⟨(bob, bound.network.nextSerial bob),
    app.packet (app.submit bound.application bob (openAnswer answer)) bob _
      (openAnswer answer)⟩] = _
  obtain ⟨pending, serial⟩ := boundExecution_network bit label slot answer
  change bound.network.pending = _ at pending
  change bound.network.nextSerial bob = _ at serial
  rw [pending, serial, show bound.application = _ from boundExecution_physical ..,
    answer_opening_packet]
  rfl

theorem settledExecution_physical (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    (settledExecution bit label slot answer).application =
      settledAnswer bit label false answer := by
  let sent := sentOpening bit label slot answer
  have found : sent.network.lookup (bob, 1) = some (answerMessage answer) := by
    rw [MessageNetwork.lookup, show sent.network.pending = _ from sentOpening_pending ..]
    rfl
  change (sent.includePending app (bob, 1)).application = _
  unfold ReactiveApplication.Execution.includePending
  rw [MessageNetwork.includePending, found]
  change (app.handle (boundExecution bit label slot answer).application (answerMessage answer)).getD
    _ = _
  rw [boundExecution_physical, answerMessage, answer_opening_accepts]
  rfl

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

private theorem receipt_law (execution : app.Execution) (serial : Nat) :
    execution.environmentStep app (.include (bob, serial)) =
      PMF.pure (receipt execution serial) := by
  simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
  rfl

section
variable (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer)

local notation "start" => afterExpiry bit label slot false
local notation "bindingSent" => sentBinding bit label slot answer
local notation "bound" => boundExecution bit label slot answer
local notation "sent" => sentOpening bit label slot answer
local notation "endState" => settledExecution bit label slot answer

private theorem binding_activation :
    app.round (scheduler q) (replyPlayers answer) start = PMF.pure bindingSent := by
  rw [fixed_round q _ start (recorded start (.activate bob) (start).application) 11 (.activate bob)
    rfl rfl (bob_activation_no_sample start (by change 3 ≠ 1; decide))]
  change (PMF.pure _).map _ = _
  rw [PMF.pure_map]
  rfl

private theorem binding_receipt :
    app.round (scheduler q) (replyPlayers answer) bindingSent = PMF.pure bound := by
  have pick : includeLatest bob ((bindingSent).observeEnvironment app) = .include (bob, 0) := by
    unfold includeLatest
    change (match (bindingSent).network.pending.reverse.find? (fun m => m.sender == bob) with
      | none => (.wait : app.Command) | some m => .include m.id) = _
    rw [show (bindingSent).network.pending = _ from sentBinding_pending ..]
    rfl
  rw [fixed_round q _ bindingSent bound 12 (.include (bob, 0)) rfl
    (congrArg PMF.pure pick) (receipt_law bindingSent 0)]
  rfl

private theorem stored :
    bobBindEvent ∈ (bound).application.publicView.observation.completionOrder := by
  rw [show (bound).application = _ from boundExecution_physical ..]
  change bobBindEvent ∈ [aliceEvent, bobBindEvent]
  simp

private theorem clock_bound : (bound).application.clock = 3 := by
  rw [show (bound).application = _ from boundExecution_physical ..]
  rfl

private theorem opening_activation :
    app.round (scheduler q) (replyPlayers answer) bound = PMF.pure sent := by
  rw [fixed_round q _ bound (recorded bound (.activate bob) (bound).application) 13 (.activate bob)
    rfl (congrArg PMF.pure (ite_eq_left (stored bit label slot answer)))
    (bob_activation_no_sample bound (by rw [clock_bound bit label slot answer]; decide))]
  have past : ((bound).logs bob).length = 2 := by
    change ((((bindingSent).includePending app (bob, 0)).logs) bob).length = 2
    rw [ReactiveApplication.Execution.includePending_recall]
    rfl
  change (PMF.pure (⟨if bob = bob then (match ((bound).logs bob).length with
    | 1 => some (bindAnswer answer) | 2 => some (openAnswer answer) | _ => none)
      else none⟩ : app.Action)).map _ = _
  rw [past, PMF.pure_map]
  rfl

private theorem opening_receipt :
    app.round (scheduler q) (replyPlayers answer) sent = PMF.pure endState := by
  have pick : includeLatest bob ((sent).observeEnvironment app) = .include (bob, 1) := by
    unfold includeLatest
    change (match (sent).network.pending.reverse.find? (fun m => m.sender == bob) with
      | none => (.wait : app.Command) | some m => .include m.id) = _
    rw [show (sent).network.pending = _ from sentOpening_pending ..]
    rfl
  have seen : bobBindEvent ∈
      ((sent).observeEnvironment app).application.observation.completionOrder :=
    stored bit label slot answer
  have selected : command q 14 ((sent).observeEnvironment app) = PMF.pure (.include (bob, 1)) := by
    change PMF.pure (if bobBindEvent ∈ _ then includeLatest bob _ else _) = _
    rw [ite_eq_left seen, pick]
  rw [fixed_round q _ sent endState 14 (.include (bob, 1)) rfl selected (receipt_law sent 1)]
  rfl

end

theorem reply_rounds (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    app.runRounds (scheduler q) (replyPlayers answer) 4 (afterExpiry bit label slot false) =
      PMF.pure (settledExecution bit label slot answer) := by
  rw [ReactiveApplication.runRounds, binding_activation q bit label slot answer, PMF.pure_bind,
    ReactiveApplication.runRounds, binding_receipt q bit label slot answer, PMF.pure_bind,
    ReactiveApplication.runRounds, opening_activation q bit label slot answer, PMF.pure_bind,
    ReactiveApplication.runRounds, opening_receipt q bit label slot answer, PMF.pure_bind,
    ReactiveApplication.runRounds]


private theorem terminal_tail (q : Chance) (players : Player → app.Policy) (first rest : Nat)
    (start middle final : app.Execution)
    (prefixLaw : app.runRounds (scheduler q) players first start = PMF.pure middle)
    (complete : middle.application.config.cut.Terminal)
    (supported : final ∈ (app.runRounds (scheduler q) players (first + rest) start).support) :
    final.application.config = middle.application.config := by
  rw [ReactiveApplication.runRounds_add, prefixLaw, PMF.pure_bind] at supported
  exact runRounds_config_eq_of_terminal (setup := setup) (deps := setup.informationDependencies)
    (duration := deadlines.duration) (leaks := leaks) (scheduler q) players rest
    middle final complete supported

private theorem settled_complete (bit : Bool) (label : Fin 3) (answer : Answer) :
    (settledAnswer bit label false answer).config.cut.Terminal := by
  change insert bobRevealEvent (insert bobBindEvent {aliceEvent}) = Finset.univ
  decide

theorem realized_reply_config (q : Chance) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) (answer : Answer) (final : app.Execution)
    (supported : final ∈ (app.runRounds (scheduler q) (replyPlayers answer) 15
      (afterExpiry bit label slot false)).support) :
    final.application.config = (settledAnswer bit label false answer).config := by
  have config := congrArg State.config (settledExecution_physical bit label slot answer)
  have complete : (settledExecution bit label slot answer).application.config.cut.Terminal :=
    config.symm ▸ settled_complete bit label answer
  exact (terminal_tail q (replyPlayers answer) 4 11 (afterExpiry bit label slot false)
    (settledExecution bit label slot answer) final (reply_rounds q bit label slot answer)
    complete supported).trans config

end Vegas.Examples.LateOpeningLedger
