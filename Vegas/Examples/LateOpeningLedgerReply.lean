module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerExpiry

@[expose] public section

/-! # The receiver's native response after the sender defaults -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

abbrev answerCandidate : Handle nativeGraph := (bob, .prepared 0)
abbrev answerField : FieldRef nativeGraph.layout (.binding bob (.range 0 5)) :=
  ⟨.inr bobBindEvent, rfl⟩

def bindAnswer (answer : Answer) : app.Submission :=
  bindingSubmission bob bobBindEvent (.range 0 5) (.success answer) 0

def openAnswer (answer : Answer) : app.Submission :=
  disclosureSubmission (.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩)

def registeredAnswer (bit : Bool) (label : Fin 3) (answer : Answer) : app.State :=
  app.submit (failedPhysical bit label) bob (bindAnswer answer)

theorem answer_ready (bit : Bool) (label : Fin 3) (answer : Answer) :
    (registeredAnswer bit label answer).config.cut.Ready bobBindEvent := by
  change bobBindEvent ∉ ({aliceEvent} : Finset nativeGraph.EventId) ∧
    nativeGraph.order.predecessors bobBindEvent ⊆ {aliceEvent}
  decide

def boundAnswer (bit : Bool) (label : Fin 3) (answer : Answer) : app.State :=
  let s := registeredAnswer bit label answer
  { s.complete bobBindEvent (answer_ready bit label answer) (some (.success answer))
      (.success answer) with
    accepted := Function.update s.accepted (.inr bobBindEvent) (some answerCandidate)
    candidates := s.candidates.freeze answerCandidate }

theorem answer_binding_packet (bit : Bool) (label : Fin 3) (answer : Answer)
    (known : List (Message Player app.Payload)) :
    app.packet (registeredAnswer bit label answer) bob known (bindAnswer answer) =
      ⟨.commitment bobBindEvent answerCandidate, none, some ⟨bobBindEvent⟩⟩ := by
  rfl

theorem answer_binding_accepts (bit : Bool) (label : Fin 3) (answer : Answer) :
    app.handle (registeredAnswer bit label answer)
        ⟨(bob, 0), ⟨.commitment bobBindEvent answerCandidate, none, some ⟨bobBindEvent⟩⟩⟩ =
      some (boundAnswer bit label answer) := by
  let s := registeredAnswer bit label answer
  have result : s.bindingResult answerCandidate (.range 0 5) = .success answer :=
    submit_commitment_bindingResult (failedPhysical bit label) bob bobBindEvent (.range 0 5)
      (.success answer) 0 rfl
  have unused : s.HandleUnused answerCandidate := by
    intro field
    let inputs := setup.eventInputs (sourceInitial bit label)
    change (State.initial (graph := nativeGraph) inputs).accepted field ≠ some answerCandidate
    intro accepted
    obtain ⟨_, _, _, _, _, same⟩ := State.initial_accepted_eq_some _ _ _ accepted
    cases same
  rw [reactiveApplication_handle_of_tokenValid deadlines leaks _ _ rfl]
  change (handle deadlines s ⟨(bob, 0), .commitment bobBindEvent answerCandidate⟩).map _ = _
  rw [handle_commitment_eq deadlines s (bob, 0) bobBindEvent answerCandidate bob (.range 0 5)
    rfl rfl (nodeView_eq_bind rfl rfl) (answer_ready bit label answer)
    (by change 3 - 3 < 3; decide) (by change bob ∉ ({alice} : Finset Player); decide)
    rfl rfl rfl unused, result, Option.map_some]
  apply congrArg some
  apply (boundAnswer bit label answer).drain_eq_of_clear
  intro event automatic
  change Fin 3 at event
  fin_cases event
  · exact automatic.1.1 (by change aliceEvent ∈ insert bobBindEvent {aliceEvent}; decide)
  · exact (show bob ∉ ({alice} : Finset Player) by decide) automatic.2
  · exact (show bob ∉ ({alice} : Finset Player) by decide) automatic.2

theorem bound_candidate (bit : Bool) (label : Fin 3) (answer : Answer) :
    (boundAnswer bit label answer).candidates.lookup answerCandidate =
      .openable ⟨.range 0 5, answer⟩ := by
  change (((((failedPhysical bit label).candidates.prepare bob (.prepared 0)
    ⟨.range 0 5, answer⟩).freeze answerCandidate).freeze answerCandidate).lookup _) = _
  simp only [CommitmentCandidates.lookup_freeze_self, CommitmentCandidates.lookup_prepare_self]
  rfl

theorem answer_opening_packet (bit : Bool) (label : Fin 3) (answer : Answer)
    (known : List (Message Player app.Payload)) :
    app.packet (app.submit (boundAnswer bit label answer) bob (openAnswer answer))
        bob known (openAnswer answer) =
      ⟨.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩,
        some ⟨answerCandidate, ⟨.range 0 5, answer⟩⟩, some ⟨bobRevealEvent⟩⟩ := by
  change app.packet (boundAnswer bit label answer) bob known
    (disclosureSubmission (.opening bobRevealEvent answerCandidate _)) = _
  rw [windowOpening_packet deadlines leaks bob bobRevealEvent answerCandidate _ _ known rfl
    (bound_candidate bit label answer)]
  rfl

theorem answer_open_ready (bit : Bool) (label : Fin 3) (answer : Answer) :
    (boundAnswer bit label answer).config.cut.Ready bobRevealEvent := by
  change bobRevealEvent ∉ insert bobBindEvent ({aliceEvent} : Finset nativeGraph.EventId) ∧
    nativeGraph.order.predecessors bobRevealEvent ⊆ insert bobBindEvent {aliceEvent}
  decide

def settledAnswer (bit : Bool) (label : Fin 3) (answer : Answer) : app.State :=
  (boundAnswer bit label answer).complete bobRevealEvent (answer_open_ready bit label answer)
    true (.success answer)

theorem answer_opening_accepts (bit : Bool) (label : Fin 3) (answer : Answer) :
    app.handle (boundAnswer bit label answer)
        ⟨(bob, 1), ⟨.opening bobRevealEvent answerCandidate ⟨.range 0 5, answer⟩,
          some ⟨answerCandidate, ⟨.range 0 5, answer⟩⟩, some ⟨bobRevealEvent⟩⟩⟩ =
      some (settledAnswer bit label answer) := by
  let s := boundAnswer bit label answer
  rw [reactiveApplication_handle_of_tokenValid deadlines leaks _ _ rfl]
  change (handle deadlines s ⟨(bob, 1), .opening bobRevealEvent answerCandidate
    ⟨.range 0 5, answer⟩⟩).map _ = _
  let checks := match (nativeGraph.nodes bobRevealEvent :
      EventCode nativeGraph.layout (.publication (.range 0 5))) with
    | .resolve _ _ _ checks => checks
  rw [handle_opening_eq deadlines s (bob, 1) bobRevealEvent answerCandidate bob (.range 0 5)
    answerField checks rfl rfl (nodeView_eq_resolve rfl rfl) (answer_open_ready bit label answer)
    (by change 3 - 3 < 4; decide) (by change bob ∉ ({alice} : Finset Player); decide)
    rfl rfl (by change Function.update (registeredAnswer bit label answer).accepted
                  (.inr bobBindEvent)
                  (some answerCandidate) (.inr bobBindEvent) = _;
                rw [Function.update_self]) answer (bound_candidate bit label answer) rfl
    (.success answer) rfl, Option.map_some]
  apply congrArg some
  apply (settledAnswer bit label answer).drain_eq_of_clear
  intro event automatic
  apply automatic.1.1
  change event ∈ insert bobRevealEvent (insert bobBindEvent {aliceEvent})
  change Fin 3 at event
  fin_cases event <;> decide

theorem reply_readout {execution : app.Execution} (bit : Bool) (label : Fin 3) (answer : Answer)
    (physical : execution.application.config = (settledAnswer bit label answer).config) :
    sourceReadout setup deadlines leaks (app.finished execution) =
      some (finalConfig bit label false answer true) := by
  change serviceSourceReadout _ _ _ _ (some _) = _
  rw [serviceSourceReadout_eq_decode]
  change decodeConfig? program program _ _ _ _ execution.application.config.store
    execution.application.config.history = _
  rw [physical, decodeConfig?]
  have read : decodeState? (terminalRefs program) (settledAnswer bit label answer).config.store =
      some (finalState bit label false answer true) := by
    apply decodeState?_eq_some
    intro name cell member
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
  congr 1
  funext who
  fin_cases who <;> rfl

/-- After the same default and initial draw, the two bit guesses change the sender's
payoff by exactly the reward, independently of the forfeit. -/
theorem reply_payoff_difference (reward forfeit : ℝ) (bit : Bool)
    {guessOne guessZero : app.Execution}
    (one : guessOne.application.config = (settledAnswer bit 0 (answerValue 5)).config)
    (zero : guessZero.application.config = (settledAnswer bit 0 (answerValue 4)).config) :
    payoff reward forfeit (fun _ => 0) (app.finished guessOne) alice -
      payoff reward forfeit (fun _ => 0) (app.finished guessZero) alice = reward := by
  simp only [payoff, GameTheory.Enforcement.TerminalAudit.utility, mul_zero, sub_zero]
  change (sourceReadout setup deadlines leaks (app.finished guessOne)).elim _ _ -
    (sourceReadout setup deadlines leaks (app.finished guessZero)).elim _ _ = _
  rw [reply_readout _ _ _ one, reply_readout _ _ _ zero]
  change (reward - forfeit * (1 : Nat)) - (0 - forfeit * (1 : Nat)) = reward
  ring

end Vegas.Examples.LateOpeningLedger
