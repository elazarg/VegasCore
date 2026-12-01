module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Externality

@[expose] public section

/-! # The receiver's attainable payoff after an omitted publication -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

private theorem receipt_inputs (e : app.Execution) (serial : Nat) :
    (receipt e serial).network.inputs = e.network.inputs := by
  change (e.includePending app (bob, serial)).network.inputs = _
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  cases e.network.lookup (bob, serial) <;> rfl

private theorem settlement_inputs (bit : Bool) (label : Fin 3) (slot : Fin 2) (answer : Answer) :
    (settledExecution bit label slot answer).network.inputs =
      [openingMessage bit, bindingMessage, answerMessage answer] := by
  let start := afterExpiry bit label slot false
  let bound := boundExecution bit label slot answer
  have sent : (sentBinding bit label slot answer).network.inputs =
      [openingMessage bit, bindingMessage] := by
    change start.network.inputs ++ [⟨(bob, start.network.nextSerial bob),
      app.packet (registeredAnswer bit label false answer) bob _ (bindAnswer answer)⟩] = _
    rw [show start.network.inputs = _ from omitted_inputs .., answer_binding_packet]
    fin_cases slot <;> rfl
  rw [settledExecution, receipt_inputs]
  change bound.network.inputs ++ [⟨(bob, bound.network.nextSerial bob),
    app.packet (app.submit bound.application bob (openAnswer answer)) bob _
      (openAnswer answer)⟩] = _
  rw [show bound.network.inputs = _ from (receipt_inputs _ 0).trans sent,
    show bound.network.nextSerial bob = 1 from (boundExecution_network ..).2,
    show bound.application = _ from boundExecution_physical .., answer_opening_packet]
  rfl

private theorem inputs_after_reply (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (answer : Answer) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) (replyPlayers answer) 15
      (afterExpiry bit label slot false)).support) :
    final.network.inputs = [openingMessage bit, bindingMessage, answerMessage answer] := by
  let inputs := [openingMessage bit, bindingMessage, answerMessage answer]
  let complete (e : app.Execution) := e.network.inputs = inputs ∧ 3 ≤ (e.logs bob).length
  have keep : app.PolicyInvariant (replyPlayers answer) complete := by
    constructor
    · rintro e who action ⟨before, length⟩ chosen
      have quiet : action = ⟨none⟩ := by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        by_cases same : who = bob
        · subst who
          obtain ⟨n, count⟩ := Nat.exists_eq_add_of_le length
          simp [count, Nat.add_comm 3 n]
        · simp [same]
      subst action
      exact ⟨before, by rw [app.respond_recall_length]; omega⟩
    · rintro e next cmd ⟨before, length⟩ moved
      exact ⟨(app.environmentStep_inputs _ _ _ moved).trans before,
        by rw [app.environmentStep_recall _ _ _ moved]; exact length⟩
  rw [show 15 = 4 + 11 from rfl, ReactiveApplication.runRounds_add, reply_rounds,
    PMF.pure_bind] at reached
  apply (keep.runRounds (scheduler q) 11 _ final _ reached).1
  refine ⟨settlement_inputs .., ?_⟩
  change 3 ≤ (((sentOpening bit label slot answer).includePending app (bob, 1)).logs bob).length
  rw [ReactiveApplication.Execution.includePending_recall]
  change 3 ≤ (((recorded _ (.activate bob) _).respond app bob _).logs bob).length
  rw [app.respond_recall_length]
  change 3 ≤ (((sentBinding bit label slot answer).includePending app (bob, 0)).logs bob).length + 1
  rw [ReactiveApplication.Execution.includePending_recall]
  rfl

private theorem binding_permitted (traffic : List (Message Player app.Payload)) :
    countPermits traffic bindingMessage = true := by
  rw [countPermits_eq_true_iff]
  have first (other : Message Player app.Payload) :
      ¬ EarlierOwnPacket traffic bindingMessage other := fun h => Nat.not_lt_zero _ h.2.2
  exact ⟨rfl, ⟨rfl, rfl, rfl, ⟨0, rfl⟩, fun other h => (first other h).elim⟩,
    fun other h => (first other h).elim⟩

private theorem answer_permitted (bit : Bool) (answer : Answer) :
    countPermits [openingMessage bit, bindingMessage, answerMessage answer]
      (answerMessage answer) = true := by
  let earlier := EarlierOwnPacket [openingMessage bit, bindingMessage, answerMessage answer]
    (answerMessage answer)
  have only (other : Message Player app.Payload) (h : earlier other) : other = bindingMessage := by
    obtain ⟨member, sender, lt⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (show alice ≠ bob by decide) sender |>.elim
    · rfl
    · exact (Nat.lt_irrefl _ lt).elim
  rw [countPermits_eq_true_iff]
  refine ⟨rfl, ?_, ?_⟩
  · change certifiedOpening _ = true ∧ _ = _ ∧ _ = _ ∧ ∃ other, earlier other ∧ _
    exact ⟨(certifiedOpening_iff _).mpr ⟨_, _, _, _, rfl⟩, rfl, rfl,
      bindingMessage, ⟨by simp, rfl, Nat.zero_lt_one⟩, rfl⟩
  · intro other h
    rw [only other h]
    exact (by decide : some bobBindEvent ≠ some bobRevealEvent)

/-- Arbitrary foreign traffic leaves the two legitimate receiver packets uncharged. -/
theorem no_charge_of_lawful_reply (q : Chance) (answer : Answer) (final : app.Execution)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (app.finished final))
    (own : final.network.inputs.filter (fun m => m.sender == bob) =
      [bindingMessage, answerMessage answer]) :
    TerminalAudit.charge app.stateTraffic ((countAudit deadlines) leaks (fun x => PMF.pure x))
      (app.finished final) bob = 0 := by
  have inputs := app.stateTraffic_inputs initial horizon (scheduler q)
    trace
  change (app.stateTraffic (app.finished final)).map ReactiveApplication.TrafficRecord.envelope =
    final.network.inputs at inputs
  apply app.sampledTrafficAudit_sound _ _ _ _ _ bob
  · intro observed supported
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
    exact List.Subset.refl _
  · intro record present owned
    change countPermits ((app.stateTraffic (app.finished final)).map
      ReactiveApplication.TrafficRecord.envelope) record.envelope = true
    rw [inputs]
    change record.envelope.sender = bob at owned
    have member := List.mem_map_of_mem (f := ReactiveApplication.TrafficRecord.envelope) present
    rw [inputs] at member
    have inside : record.envelope ∈ final.network.inputs.filter (fun m => m.sender == bob) :=
      List.mem_filter.mpr ⟨member, beq_iff_eq.mpr owned⟩
    rw [own] at inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with packet | packet
    · rw [packet]; apply binding_permitted
    · rw [packet]
      refine (countPermits_congr _ [openingMessage false, bindingMessage, answerMessage answer]
        _ ?_).trans (answer_permitted false answer)
      intro other
      unfold EarlierOwnPacket
      constructor
      · rintro ⟨present, author, earlier⟩
        have inOwn : other ∈ final.network.inputs.filter (fun m => m.sender == bob) :=
          List.mem_filter.mpr ⟨present, beq_iff_eq.mpr author⟩
        rw [own] at inOwn
        exact ⟨List.mem_cons_of_mem _ inOwn, author, earlier⟩
      · rintro ⟨present, author, earlier⟩
        rcases List.mem_cons.mp present with rfl | rest
        · exact ((by decide : alice ≠ bob) author).elim
        · rw [← own] at rest
          exact ⟨(List.mem_filter.mp rest).1, author, earlier⟩

theorem no_receiver_charge (q : Chance) (canDrop : q.1 < 1)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (index : Fin 6) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) (replyPlayers (answerValue index)) 15
      (afterExpiry bit label slot false)).support) :
    TerminalAudit.charge app.stateTraffic ((countAudit deadlines) leaks (fun x => PMF.pure x))
      (app.finished final) bob = 0 := by
  obtain ⟨trace⟩ := omitted_trace q canDrop bit label slot
  obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q)
    (replyPlayers (answerValue index)) (replyPlayers_admissible q index) 0 15 _ _ trace reached
  apply no_charge_of_lawful_reply q (answerValue index) final (menu.toRawTrace _ _ _ last)
  rw [inputs_after_reply q bit label slot _ final reached]
  rfl

/-- The raw receiver payoff is bounded even at arbitrary undecodable states. -/
theorem receiver_payoff_le_one (reward forfeit : ℝ) (deposit : Player → ℝ)
    (forfeitNonnegative : 0 ≤ forfeit) (funded : 0 ≤ deposit bob) (state : app.ProtocolState) :
    payoff reward forfeit deposit state bob ≤ 1 := by
  unfold payoff TerminalAudit.utility
  apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  change (sourceReadout setup deadlines leaks state).elim 0 _ ≤ 1
  cases sourceReadout setup deadlines leaks state with
  | none => exact zero_le_one
  | some source =>
    change grossUtility reward _ bob - forfeit * _ ≤ 1
    exact (sub_le_self _ (mul_nonneg forfeitNonnegative (Nat.cast_nonneg _))).trans
      (bob_gross_bounds reward _).2

/-- After an omitted opening, the bit guess realizes its binary scoring rule
in the audited ledger for every forfeit and both deposits. -/
theorem receiver_reply_payoff (q : Chance) (canDrop : q.1 < 1)
    (reward forfeit : ℝ) (deposit : Player → ℝ)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (index : Fin 6) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) (replyPlayers (answerValue index)) 15
      (afterExpiry bit label slot false)).support) :
    payoff reward forfeit deposit (app.finished final) bob =
      if index = (if bit then 5 else 4) then 1 else 0 := by
  rw [payoff, TerminalAudit.utility,
    no_receiver_charge q canDrop bit label slot index final reached, zero_mul, sub_zero]
  change (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ = _
  rw [reply_readout bit label false _ (realized_reply_config q bit label slot _ final reached)]
  change (if (answerValue index).val = (if bit then 5 else 4) then 1 else 0) -
    forfeit * (0 : Nat) = _
  cases bit <;> fin_cases index <;> simp [answerValue]

/-- A posterior over the six-way reply problem may correlate label and timing arbitrarily.
When the bit is known, one admissible reply attains the global payoff bound at every draw. -/
theorem known_bit_reply_value (q : Chance) (canDrop : q.1 < 1)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (bit : Bool) (belief : PMF (Fin 3 × Fin 2)) :
    expect (belief.bind fun draw => app.runRounds (scheduler q)
      (replyPlayers (answerValue (if bit then 5 else 4))) 15
      (afterExpiry bit draw.1 draw.2 false)) (fun final =>
        payoff reward forfeit deposit (app.finished final) bob) = 1 := by
  apply (expect_congr_on_support (g := fun _ => (1 : ℝ)) _).trans (expect_constant _ _)
  intro final reached
  obtain ⟨draw, _, continued⟩ := (PMF.mem_support_bind_iff ..).mp reached
  rw [receiver_reply_payoff q canDrop reward forfeit deposit bit draw.1 draw.2 _ final continued,
    ite_eq_left rfl]

end Vegas.Examples.LateOpeningLedger
