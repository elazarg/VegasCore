module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateOpeningLedger.Expiry

@[expose] public section

/-! # The receiver's ledger response after the publication lottery -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph Ledger Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningSource

abbrev answerCandidate : Handle ledgerGraph := (bob, .prepared 0)
abbrev answerField : FieldRef ledgerGraph.layout (.binding bob (.range 0 5)) :=
  ⟨.inr bobBindEvent, rfl⟩

def bindAnswer (answer : Answer) : app.Submission :=
  bindingSubmission bob bobBindEvent (.range 0 5) (.success answer) 0

def openAnswer (answer : Answer) : app.Submission :=
  attemptSubmission (.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩)

/-- The two lottery branches differ in the publication and in the time when the receiver's
binding became ready. Both reach the answer activation at clock three. -/
def postLotteryState (bit : Bool) (label : Fin 3) (published : Bool) : app.State :=
  let before : app.State := { initialLedger bit label with clock := if published then 2 else 3 }
  { before.complete aliceEvent (initial_opening_ready bit label) published
      (if published then .success bit else .failure) with clock := 3 }

theorem expiry_ledger (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool) :
    (afterExpiry bit label slot published).application = postLotteryState bit label published := by
  cases published
  · rfl
  · change { (acceptedLottery bit label slot (slot == 0)).application with
      clock := (acceptedLottery bit label slot (slot == 0)).application.clock + 1 } = _
    rw [acceptedLottery_ledger]
    rfl

def registeredAnswer (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer) :
    app.State :=
  app.submit (postLotteryState bit label published) bob (bindAnswer answer)

theorem answer_ready (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer) :
    (registeredAnswer bit label published answer).config.cut.Ready bobBindEvent := by
  change bobBindEvent ∉ ({aliceEvent} : Finset ledgerGraph.EventId) ∧
    ledgerGraph.order.predecessors bobBindEvent ⊆ {aliceEvent}
  decide

def boundAnswer (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer) :
    app.State :=
  let s := registeredAnswer bit label published answer
  { s.complete bobBindEvent (answer_ready bit label published answer) (some (.success answer))
      (.success answer) with
    accepted := Function.update s.accepted (.inr bobBindEvent) (some answerCandidate)
    candidates := s.candidates.freeze answerCandidate }

theorem answer_binding_packet (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer)
    (known : List (Message Player app.Payload)) :
    app.packet (registeredAnswer bit label published answer) bob known (bindAnswer answer) =
      ⟨.commitment bobBindEvent answerCandidate, none, some ⟨bobBindEvent⟩⟩ := by
  rfl

theorem answer_binding_accepts (bit : Bool) (label : Fin 3) (published : Bool)
    (answer : Answer) :
    app.handle (registeredAnswer bit label published answer)
        ⟨(bob, 0), ⟨.commitment bobBindEvent answerCandidate, none, some ⟨bobBindEvent⟩⟩⟩ =
      some (boundAnswer bit label published answer) := by
  let s := registeredAnswer bit label published answer
  have result : s.bindingResult answerCandidate (.range 0 5) = .success answer :=
    submit_commitment_bindingResult (postLotteryState bit label published) bob bobBindEvent
      (.range 0 5) (.success answer) 0 rfl
  have unused : s.HandleUnused answerCandidate := by
    intro field
    let inputs := setup.eventInputs (sourceInitial bit label)
    change (State.initial (graph := ledgerGraph) inputs).accepted field ≠ some answerCandidate
    intro accepted
    obtain ⟨_, _, _, _, _, same⟩ := State.initial_accepted_eq_some _ _ _ accepted
    cases same
  rw [reactiveApplication_handle_of_credentialValid deadlines leaks _ _ rfl]
  change (handle deadlines s ⟨(bob, 0), .commitment bobBindEvent answerCandidate⟩).map _ = _
  rw [handle_commitment_eq deadlines s (bob, 0) bobBindEvent answerCandidate bob (.range 0 5)
    rfl rfl (nodeView_eq_bind rfl rfl) (answer_ready bit label published answer)
    (by change 3 - (if published then 2 else 3) < 3; cases published <;> decide)
    (by cases published
        · exact (by decide : bob ∉ ({alice} : Finset Player))
        · exact Finset.notMem_empty bob)
    rfl rfl rfl unused, result, Option.map_some]
  apply congrArg some
  apply (boundAnswer bit label published answer).drain_eq_of_clear
  intro event automatic
  change Fin 3 at event
  fin_cases event
  · exact automatic.1.1 (by change aliceEvent ∈ insert bobBindEvent {aliceEvent}; decide)
  · exact (show bob ∉ (boundAnswer bit label published answer).config.disqualified by
        cases published
        · exact (by decide : bob ∉ ({alice} : Finset Player))
        · exact Finset.notMem_empty bob) automatic.2
  · exact (show bob ∉ (boundAnswer bit label published answer).config.disqualified by
        cases published
        · exact (by decide : bob ∉ ({alice} : Finset Player))
        · exact Finset.notMem_empty bob) automatic.2

theorem bound_candidate (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer) :
    (boundAnswer bit label published answer).candidates.lookup answerCandidate =
      .openable ⟨.range 0 5, answer⟩ := by
  change (((((postLotteryState bit label published).candidates.prepare bob (.prepared 0)
    ⟨.range 0 5, answer⟩).freeze answerCandidate).freeze answerCandidate).lookup _) = _
  simp only [CommitmentCandidates.lookup_freeze_self, CommitmentCandidates.lookup_prepare_self]
  rfl

theorem answer_opening_packet (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer)
    (known : List (Message Player app.Payload)) :
    app.packet (app.submit (boundAnswer bit label published answer) bob (openAnswer answer))
        bob known (openAnswer answer) =
      ⟨.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩,
        some ⟨answerCandidate, ⟨.range 0 5, answer⟩⟩, some ⟨bobRevealEvent⟩⟩ := by
  change app.packet (boundAnswer bit label published answer) bob known
    (attemptSubmission (.opening bobRevealEvent answerCandidate _)) = _
  rw [windowOpening_packet deadlines leaks bob bobRevealEvent answerCandidate _ _ known rfl
    (bound_candidate bit label published answer)]
  rfl

theorem answer_open_ready (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer) :
    (boundAnswer bit label published answer).config.cut.Ready bobRevealEvent := by
  change bobRevealEvent ∉ insert bobBindEvent ({aliceEvent} : Finset ledgerGraph.EventId) ∧
    ledgerGraph.order.predecessors bobRevealEvent ⊆ insert bobBindEvent {aliceEvent}
  decide

def settledAnswer (bit : Bool) (label : Fin 3) (published : Bool) (answer : Answer) :
    app.State :=
  (boundAnswer bit label published answer).complete bobRevealEvent
    (answer_open_ready bit label published answer) true (.success answer)

theorem answer_opening_accepts (bit : Bool) (label : Fin 3) (published : Bool)
    (answer : Answer) :
    app.handle (boundAnswer bit label published answer)
        ⟨(bob, 1), ⟨.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩,
          some ⟨answerCandidate, ⟨.range 0 5, answer⟩⟩, some ⟨bobRevealEvent⟩⟩⟩ =
      some (settledAnswer bit label published answer) := by
  let s := boundAnswer bit label published answer
  rw [reactiveApplication_handle_of_credentialValid deadlines leaks _ _ rfl]
  change (handle deadlines s ⟨(bob, 1), .opening bobRevealEvent answerCandidate
    ⟨.range 0 5, answer⟩⟩).map _ = _
  have active : bob ∉ s.config.disqualified := by
    cases published
    · exact (by decide : bob ∉ ({alice} : Finset Player))
    · exact Finset.notMem_empty bob
  let checks := match (ledgerGraph.nodes bobRevealEvent :
      EventCode ledgerGraph.layout (.publication (.range 0 5))) with
    | .resolve _ _ _ checks => checks
  rw [handle_opening_eq deadlines s (bob, 1) bobRevealEvent answerCandidate bob (.range 0 5)
    answerField checks rfl rfl (nodeView_eq_resolve rfl rfl)
    (answer_open_ready bit label published answer) (by change 3 - 3 < 4; decide) active
    rfl rfl (by change Function.update (registeredAnswer bit label published answer).accepted
                  (.inr bobBindEvent)
                  (some answerCandidate) (.inr bobBindEvent) = _;
                rw [Function.update_self]) answer (bound_candidate bit label published answer) rfl
    (.success answer) rfl, Option.map_some]
  apply congrArg some
  apply (settledAnswer bit label published answer).drain_eq_of_clear
  intro event automatic
  apply automatic.1.1
  change event ∈ insert bobRevealEvent (insert bobBindEvent {aliceEvent})
  change Fin 3 at event
  fin_cases event <;> decide

theorem reply_terminalConfig {execution : app.Execution} (bit : Bool) (label : Fin 3)
    (published : Bool)
    (answer : Answer)
    (onLedger : execution.application.config = (settledAnswer bit label published answer).config) :
    sourceConfig? setup deadlines leaks (app.finished execution) =
      some (finalConfig bit label published answer true) := by
  change ledgerSourceConfig? _ _ _ _ (some _) = _
  rw [ledgerSourceConfig?_eq_decode]
  change decodeConfig? program program _ _ _ _ execution.application.config.store
    execution.application.config.history = _
  rw [onLedger, decodeConfig?]
  have read : decodeState? (terminalRefs program)
      (settledAnswer bit label published answer).config.store =
        some (finalState bit label published answer true) := by
    apply decodeState?_eq_some
    intro name kind member
    cases member with
    | here => rfl
    | there member => cases member with
      | here => rfl
      | there member => cases member with
        | here => rfl
        | there member => cases member with
          | here => rfl
          | there member => cases member with
            | here => rfl
            | there member => cases member
  change (decodeState? (terminalRefs program) _).map _ = _
  rw [read, Option.map_some]
  apply congrArg some
  cases published <;> congr 1 <;> funext who <;> fin_cases who <;> rfl

/-- After the same disqualification and initial draw, the two bit guesses change the sender's
payoff by exactly the reward, independently of the forfeit. -/
theorem reply_payoff_difference (reward forfeit : ℝ) (bit : Bool)
    {guessOne guessZero : app.Execution}
    (one : guessOne.application.config = (settledAnswer bit 0 false (answerValue 5)).config)
    (zero : guessZero.application.config = (settledAnswer bit 0 false (answerValue 4)).config) :
    payoff reward forfeit (fun _ => 0) (app.finished guessOne) alice -
      payoff reward forfeit (fun _ => 0) (app.finished guessZero) alice = reward := by
  simp only [payoff, GameTheory.Enforcement.TerminalAudit.utility, mul_zero, sub_zero]
  change (sourceConfig? setup deadlines leaks (app.finished guessOne)).elim _ _ -
    (sourceConfig? setup deadlines leaks (app.finished guessZero)).elim _ _ = _
  rw [reply_terminalConfig _ _ _ _ one, reply_terminalConfig _ _ _ _ zero]
  change (reward - forfeit * (1 : Nat)) - (0 - forfeit * (1 : Nat)) = reward
  ring

end Vegas.Examples.LateOpeningLedger
