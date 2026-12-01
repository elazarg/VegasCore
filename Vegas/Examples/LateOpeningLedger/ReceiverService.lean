module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiverInformation
public import Vegas.Pending.ReactiveContinuationObservation
public import Vegas.Pending.EventHandleObservation
public import Vegas.Pending.EventCompletionObservation
public import Interaction.ReactiveAllocation

@[expose] public section

/-! # Serving the receiver's two calls from histories with hidden foreign traffic -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

private def sendAndInclude (e : app.Execution) (submission : app.Submission) :=
  receipt (bobCall e submission) (e.network.nextSerial bob)

private def emitted (e : app.Execution) (submission : app.Submission) : app.Payload :=
  app.packet (app.submit e.application bob submission) bob (e.network.known bob) submission

private theorem select_newest (e : app.Execution) (submission : app.Submission) :
    includeLatest bob ((bobCall e submission).observeEnvironment app) =
      .include (bob, e.network.nextSerial bob) := by
  unfold includeLatest
  let packet : Message Player app.Payload := ⟨(bob, e.network.nextSerial bob), emitted e submission⟩
  change (match (e.network.pending ++ [packet]).reverse.find? (fun m => m.sender == bob) with
    | none => (.wait : app.Command) | some m => .include m.id) = _
  rw [List.reverse_append]
  rfl

private theorem received_physical (e : app.Execution) (submission : app.Submission)
    (serials : e.network.SerialsBeforeNext) :
    (sendAndInclude e submission).application =
      (app.handle (app.submit e.application bob submission)
        ⟨(bob, e.network.nextSerial bob), emitted e submission⟩).getD
          (app.submit e.application bob submission) := by
  let sent := bobCall e submission
  let id := (bob, e.network.nextSerial bob)
  have found : sent.network.lookup id = some ⟨id, emitted e submission⟩ :=
    serials.lookup_submit bob (emitted e submission)
  change (sent.includePending app id).application = _
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  rw [found]
  rfl

private theorem received_network (e : app.Execution) (submission : app.Submission)
    (serials : e.network.SerialsBeforeNext) :
    let next := sendAndInclude e submission
    next.network.SerialsBeforeNext ∧ next.network.nextSerial bob = e.network.nextSerial bob + 1 ∧
      next.network.inputs = e.network.inputs ++ [⟨(bob, e.network.nextSerial bob),
        emitted e submission⟩] := by
  let sent := bobCall e submission
  let id := (bob, e.network.nextSerial bob)
  change (sent.includePending app id).network.SerialsBeforeNext ∧ _
  constructor
  · rw [app.includePending_network]
    exact (serials.submit bob (emitted e submission)).includePending id
  · have found : sent.network.lookup id = some ⟨id, emitted e submission⟩ :=
      serials.lookup_submit bob (emitted e submission)
    change (sent.includePending app id).network.nextSerial bob = _ ∧
      (sent.includePending app id).network.inputs = _
    unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
    rw [found]
    exact ⟨rfl, rfl⟩

private theorem received_view (e : app.Execution) (reference after : app.State)
    (submission : app.Submission) (packet : Message Player app.Payload)
    (serials : e.network.SerialsBeforeNext)
    (view : e.application.playerView bob = reference.playerView bob)
    (sent : (⟨(bob, e.network.nextSerial bob), emitted e submission⟩ :
      Message Player app.Payload) = packet) (token : packet.payload.tokenValid = true)
    (accepted : app.handle (app.submit reference bob submission) packet = some after) :
    (sendAndInclude e submission).application.playerView bob = after.playerView bob := by
  have author : packet.sender = bob := sent ▸ rfl
  let real := app.submit e.application bob submission
  let ref := app.submit reference bob submission
  have same : real.playerView bob = ref.playerView bob :=
    submit_playerView_congr deadlines leaks _ _ bob submission view
  rw [received_physical e submission serials, sent]
  rw [reactiveApplication_handle_of_tokenValid deadlines leaks _ packet token] at accepted ⊢
  obtain ⟨next, handled, drain⟩ := Option.map_eq_some_iff.mp accepted
  have equal := handle_playerView_congr_of_sender deadlines real ref bob
    ⟨packet.id, packet.payload.call⟩ same author
  rw [handled, Option.map_some] at equal
  obtain ⟨other, result, equivalent⟩ := Option.map_eq_some_iff.mp equal
  rw [result, Option.map_some, Option.getD_some, ← drain]
  exact State.drain_playerView_congr other next bob equivalent

private theorem received_log_length (e : app.Execution) (submission : app.Submission) :
    ((sendAndInclude e submission).logs bob).length = (e.logs bob).length + 1 := by
  change (((bobCall e submission).includePending app _).logs bob).length = _
  rw [ReactiveApplication.Execution.includePending_recall]
  change (((recorded e (.activate bob) e.application).respond app bob _).logs bob).length = _
  rw [app.respond_recall_length]
  rfl

private theorem received_cursor (e : app.Execution) (submission : app.Submission) :
    (sendAndInclude e submission).environmentRecall.length = e.environmentRecall.length + 2 := by
  change ((e.environmentRecall ++ [_]) ++ [_]).length = _
  simp

private theorem exchange_rounds (q : Chance) (players : Player → app.Policy)
    (e : app.Execution) (submission : app.Submission)
    (activate : command q e.environmentRecall.length (e.observeEnvironment app) =
      PMF.pure (.activate bob))
    (clock : e.application.clock ≠ 1)
    (send : players bob (e.logs bob) (e.observe app bob) = PMF.pure ⟨some submission⟩)
    (includeCall : command q (e.environmentRecall.length + 1)
      ((bobCall e submission).observeEnvironment app) =
        PMF.pure (includeLatest bob ((bobCall e submission).observeEnvironment app))) :
    app.runRounds (scheduler q) players 2 e = PMF.pure (sendAndInclude e submission) := by
  let sent := bobCall e submission
  have first : app.round (scheduler q) players e = PMF.pure sent := by
    rw [fixed_round q players e (recorded e (.activate bob) e.application) _ _ rfl activate
      (bob_activation_no_sample e clock)]
    change (players bob (e.logs bob) (e.observe app bob)).map _ = _
    rw [send, PMF.pure_map]
    rfl
  have second : app.round (scheduler q) players sent = PMF.pure (sendAndInclude e submission) := by
    rw [fixed_round q players sent (sendAndInclude e submission) (e.environmentRecall.length + 1)
      (.include (bob, e.network.nextSerial bob)) (by
        change (e.environmentRecall ++ [_]).length = _; simp) (includeCall.trans
        (congrArg PMF.pure (select_newest e submission))) (by
          simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]; rfl)]
    rfl
  rw [ReactiveApplication.runRounds, first, PMF.pure_bind, ReactiveApplication.runRounds, second,
    PMF.pure_bind, ReactiveApplication.runRounds]

/-- On every legal receiver view of this expiry, the binding and opening settle in four
calendar commands, irrespective of foreign candidates and the other pending packets. -/
theorem receiver_service_from_view (q : Chance) (e : app.Execution)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some ⟨15, none, e⟩))
    (bit : Bool) (label : Fin 3) (published seen : Bool) (answer : Answer)
    (view : e.application.playerView bob = (postLotteryState bit label published).playerView bob)
    (recalled : e.logs bob = [bobObservationRecord bit label seen])
    (players : Player → app.Policy) (reply : players bob = replyPlayers answer bob) :
    ∃ settled, app.runRounds (scheduler q) players 4 e = PMF.pure settled ∧
      settled.application.playerView bob =
        (settledAnswer bit label published answer).playerView bob ∧
      settled.network.inputs = e.network.inputs ++ [bindingMessage, answerMessage answer] ∧
      (settled.logs bob).length = 3 := by
  let material := bindAnswer answer
  let bound := sendAndInclude e material
  let opened := openAnswer answer
  let settled := sendAndInclude bound opened
  have cursor : e.environmentRecall.length = 11 := by
    have total := command_budget q _ trace
    change 15 + e.environmentRecall.length = 26 at total
    omega
  have serials : e.network.SerialsBeforeNext := app.serialsBeforeNext_history _ _ _ trace
  have serial : e.network.nextSerial bob = 0 := by
    have actual := app.serialRecall_history _ _ _ trace
    change e.SerialRecall app at actual
    rw [actual bob, recalled]
    rfl
  have binding : emitted e material = bindingMessage.payload :=
    (packet_playerView_congr deadlines leaks _ _ bob (e.network.known bob) material view).trans
      (answer_binding_packet bit label published answer _)
  have envelope : (⟨(bob, e.network.nextSerial bob), emitted e material⟩ :
      Message Player app.Payload) = bindingMessage := by rw [serial, binding]; rfl
  have boundView : bound.application.playerView bob =
      (boundAnswer bit label published answer).playerView bob :=
    received_view e _ _ material _ serials view envelope rfl (answer_binding_accepts ..)
  obtain ⟨boundSerials, nextId, boundInputs⟩ := received_network e material serials
  change bound.network.SerialsBeforeNext at boundSerials
  have boundId : bound.network.nextSerial bob = 1 := nextId.trans (by rw [serial])
  have revealing : emitted bound opened = (answerMessage answer).payload :=
    (packet_playerView_congr deadlines leaks _ _ bob (bound.network.known bob) opened
      boundView).trans (answer_opening_packet bit label published answer _)
  have nextEnvelope : (⟨(bob, bound.network.nextSerial bob), emitted bound opened⟩ :
      Message Player app.Payload) = answerMessage answer := by rw [boundId, revealing]; rfl
  have settledView : settled.application.playerView bob =
      (settledAnswer bit label published answer).playerView bob :=
    received_view bound _ _ opened _ boundSerials boundView nextEnvelope rfl
      (answer_opening_accepts ..)
  have boundCount : (bound.logs bob).length = 2 := by
    rw [show (bound.logs bob).length = _ from received_log_length .., recalled]
    rfl
  have boundCursor : bound.environmentRecall.length = 13 := by
    rw [show bound.environmentRecall.length = _ from received_cursor .., cursor]
  have boundEvent : bobBindEvent ∈ bound.application.publicView.observation.completionOrder := by
    have order := congrArg (fun v : PlayerView nativeGraph =>
      v.publicView.observation.completionOrder) boundView
    change bound.application.publicView.observation.completionOrder = _ at order
    rw [order]
    change bobBindEvent ∈ [aliceEvent, bobBindEvent]
    simp
  have first : app.runRounds (scheduler q) players 2 e = PMF.pure bound := by
    apply exchange_rounds q players e material (by rw [cursor]; rfl)
        (by change (e.application.playerView bob).publicView.clock ≠ 1
            rw [view]; exact (by decide : 3 ≠ 1))
    · rw [reply, replyPlayers, recalled]; rfl
    · rw [cursor]; rfl
  have second : app.runRounds (scheduler q) players 2 bound = PMF.pure settled := by
    apply exchange_rounds q players bound opened
    · rw [boundCursor]
      exact congrArg PMF.pure (ite_eq_left boundEvent)
    · change (bound.application.playerView bob).publicView.clock ≠ 1
      rw [boundView]
      exact (by decide : 3 ≠ 1)
    · rw [reply, replyPlayers]
      simp only [↓reduceIte, boundCount]
      rfl
    · rw [boundCursor]
      exact congrArg PMF.pure (ite_eq_left boundEvent)
  refine ⟨settled, ?_, settledView, ?_, ?_⟩
  · rw [show 4 = 2 + 2 from rfl, ReactiveApplication.runRounds_add, first, PMF.pure_bind, second]
  · obtain ⟨_, _, endInputs⟩ := received_network bound opened boundSerials
    change settled.network.inputs = _ at endInputs
    rw [endInputs, nextEnvelope]
    change bound.network.inputs = _ at boundInputs
    rw [boundInputs, envelope, List.append_assoc]
    rfl
  · rw [show (settled.logs bob).length = _ from received_log_length .., boundCount]

private theorem own_inputs_after_reply (q : Chance) (answer : Answer)
    (players : Player → app.Policy) (reply : players bob = replyPlayers answer bob)
    (settled final : app.Execution) (count : Nat)
    (length : 3 ≤ (settled.logs bob).length)
    (continued : final ∈ (app.runRounds (scheduler q) players count settled).support) :
    final.network.inputs.filter (fun m => m.sender == bob) =
      settled.network.inputs.filter (fun m => m.sender == bob) := by
  let fixed (e : app.Execution) := 3 ≤ (e.logs bob).length ∧
    e.network.inputs.filter (fun m => m.sender == bob) =
      settled.network.inputs.filter (fun m => m.sender == bob)
  have keep : app.PolicyInvariant players fixed := by
    constructor
    · rintro e who action ⟨past, packets⟩ chosen
      refine ⟨by rw [app.respond_recall_length]; omega, ?_⟩
      by_cases same : who = bob
      · subst who
        rw [reply] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        obtain ⟨n, atLeast⟩ := Nat.exists_eq_add_of_le past
        simp only [ite_true, atLeast, Nat.add_comm 3 n]
        exact packets
      · rcases action with ⟨_ | submission⟩
        · exact packets
        · change (e.network.inputs ++ [_]).filter _ = _
          rw [List.filter_append]
          simpa only [List.filter_cons, Message.sender, beq_iff_eq, same, ↓reduceIte,
            List.filter_nil, List.append_nil] using packets
    · rintro e next cmd ⟨past, packets⟩ moved
      exact ⟨by rw [app.environmentStep_recall _ _ _ moved]; exact past, by
        rw [app.environmentStep_inputs _ _ _ moved]; exact packets⟩
  exact (keep.runRounds (scheduler q) count settled final ⟨length, rfl⟩ continued).2

/-- The receiver's chosen answer settles against arbitrary hidden foreign traffic at any
compatible success or expiry. His only own publication succeeds and the audit is clean. -/
theorem receiver_settles_from_view (q : Chance) (e : app.Execution)
    (trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨15, none, e⟩))
    (bit : Bool) (label : Fin 3) (published seen : Bool) (answer : Answer)
    (view : e.application.playerView bob = (postLotteryState bit label published).playerView bob)
    (recalled : e.logs bob = [bobObservationRecord bit label seen])
    (players : Player → app.Policy) (reply : players bob = replyPlayers answer bob)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    (reward forfeit : ℝ) (deposit : Player → ℝ) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) players 15 e).support) :
    ∃ source, sourceReadout setup deadlines leaks (app.finished final) = some source ∧
      aliceResult (publicOutcome program source) = (if published then .success bit else .failure) ∧
      bobResult (publicOutcome program source) = .success answer ∧
      payoff reward forfeit deposit (app.finished final) bob =
        grossUtility reward (setup.parameterOutcome parameter source) bob := by
  have raw := menu.toRawTrace _ _ _ trace
  obtain ⟨settled, four, actual, inputs, logs⟩ := receiver_service_from_view q e raw bit label
    published seen answer view recalled players reply
  have tail := reached
  rw [show 15 = 4 + 11 from rfl, ReactiveApplication.runRounds_add, four, PMF.pure_bind] at tail
  have owned := own_inputs_after_reply q answer players reply settled final 11 logs.ge tail
  have serial : e.network.nextSerial bob = 0 := by
    have counted := app.serialRecall_history _ _ _ raw
    change e.SerialRecall app at counted
    rw [counted bob, recalled]
    rfl
  have old : e.network.inputs.filter (fun m => m.sender == bob) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro m present
    have allocated : e.network.SerialsBeforeNext := app.serialsBeforeNext_history _ _ _ raw
    have earlier := allocated.inputs m present
    intro isBob
    change m.id.2 < e.network.nextSerial m.sender at earlier
    rw [beq_iff_eq.mp isBob, serial] at earlier
    exact Nat.not_lt_zero _ earlier
  rw [inputs, List.filter_append, old, List.nil_append] at owned
  obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) players
    allowed 0 15 e final trace reached
  have terminal := menu.toRawTrace _ _ _ last
  have clean := no_charge_of_lawful_reply q answer final terminal owned
  obtain ⟨source, decoded⟩ := serviceSourceReadout_exists_of_terminal setup
    setup.informationDependencies deadlines.duration leaks ⟨0, none, final⟩
    (completes q _ terminal ⟨rfl, rfl⟩)
  change sourceReadout setup deadlines leaks (app.finished final) = some source at decoded
  have stores (event : nativeGraph.EventId) (visible : nativeGraph.fieldPublic (.inr event)) :
      settled.application.config.store (.inr event) =
        (settledAnswer bit label published answer).config.store (.inr event) := by
    have showing := congrArg (fun v : PlayerView nativeGraph =>
      v.publicView.observation.store (.inr event)) actual
    change nativeGraph.publicStore _ _ = nativeGraph.publicStore _ _ at showing
    simpa only [nativeGraph.publicStore_of_public _ _ visible] using showing
  have steps := reactive_runRounds_graph_steps deadlines leaks (scheduler q) players 11
    settled final tail
  have publication := Config.Step.path_store_of_some steps _ _
    ((stores aliceEvent (by decide)).trans
    (show (settledAnswer bit label published answer).config.store (.inr aliceEvent) =
      some (if published then .success bit else .failure) from rfl))
  have answered := Config.Step.path_store_of_some steps _ _
    ((stores bobRevealEvent (by decide)).trans
    (show (settledAnswer bit label published answer).config.store (.inr bobRevealEvent) =
      some (.success answer) from rfl))
  refine ⟨source, decoded, ?_⟩
  rw [payoff, TerminalAudit.utility, clean, zero_mul, sub_zero]
  change _ ∧ _ ∧ (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ = _
  rw [decoded]
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have left := decodeState?_agrees (terminalRefs program) final.application.config.store _
    read alicePublication
  have right := decodeState?_agrees (terminalRefs program) final.application.config.store _
    read bobPublication
  change final.application.config.store (.inr aliceEvent) = some (cells.get alicePublication)
    at left
  change final.application.config.store (.inr bobRevealEvent) = some (cells.get bobPublication)
    at right
  have fail := Option.some.inj (left.symm.trans publication)
  have win := Option.some.inj (right.symm.trans answered)
  refine ⟨fail, win, ?_⟩
  have count (outcome : PublicOutcome program) (success : bobResult outcome = .success answer) :
      failedReveals program bob outcome = 0 := by
    unfold failedReveals
    change (List.filter _ [_, _]).length = 0
    rw [List.filter_cons, List.filter_cons, List.filter_nil]
    change (if !(bobResult outcome).isSuccess then [_] else []).length = 0
    rw [success]
    rfl
  change grossUtility reward _ bob - forfeit * (failedReveals program bob _) =
    grossUtility reward _ bob
  rw [count, Nat.cast_zero, mul_zero, sub_zero]
  exact win

/-- On the entire raw fiber of the observed omission, Bob can attain one by
guessing the certified bit, whatever Alice sent privately or does subsequently. -/
theorem observed_expiry_matching_payoff (q : Chance) (e : app.Execution)
    (trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨15, none, e⟩))
    (bit : Bool) (label : Fin 3)
    (view : e.observe app bob = (afterExpiry bit label 0 false).observe app bob)
    (recalled : e.logs bob = [bobObservationRecord bit label true])
    (players : Player → app.Policy)
    (reply : players bob = replyPlayers (answerValue (if bit then 5 else 4)) bob)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    (reward forfeit : ℝ) (deposit : Player → ℝ) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) players 15 e).support) :
    payoff reward forfeit deposit (app.finished final) bob = 1 := by
  obtain ⟨source, decoded, failed, answered, paid⟩ := receiver_settles_from_view q e trace bit label
    false true _ (congrArg ReactiveApplication.PlayerView.application view) recalled players reply
    allowed reward forfeit deposit final reached
  have known := observed_expiry_terminal_bit q _ (menu.toRawTrace _ _ _ trace) bit label view
    players 15 final reached source decoded
  change aliceResult (setup.parameterOutcome parameter source).2 = .failure at failed
  change bobResult (setup.parameterOutcome parameter source).2 = _ at answered
  rw [paid, grossUtility, answered]
  simp only [show bob ≠ alice by decide, ↓reduceIte, failed, PublicationResult.isSuccess]
  change (if (answerValue (if bit then 5 else 4)).val =
    (if (setup.parameterOutcome parameter source).1.1 then 5 else 4) then (1 : ℝ) else 0) = 1
  rw [known]
  cases bit <;> rfl

end Vegas.Examples.LateOpeningLedger
