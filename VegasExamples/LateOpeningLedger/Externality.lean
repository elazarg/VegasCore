module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateOpeningLedger.Settlement
public import Interaction.Trace.RoundTrace
public import Interaction.Invariant.Policy

@[expose] public section

/-! # A forfeit leaves a ledger payoff externality after a single lawful omission -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph Ledger Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningSource

theorem omitted_trace (q : Chance) (canDrop : q.1 < 1)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    Nonempty ((menu.protocol initial horizon (builder q)).Trace
      (some ⟨15, none, afterExpiry bit label slot false⟩)) := by
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (builder q)
    (initialLedger bit label) (initialLedger_supported bit label)
  apply menu.trace_runRounds_of_admissible initial horizon (builder q) (latePlayers bit slot)
    (latePlayers_admissible q bit slot) 15 11 (initialExecution bit label) _ initialTrace
  rw [initialized_expiry]
  exact mem_support_mix_right _ _ _ canDrop (by simp)

private def singleOpening (bit : Bool) (execution : app.Execution) : Prop :=
  ∀ packet ∈ execution.network.inputs, packet.sender = alice → packet = openingMessage bit

private theorem singleOpening_preserved (answer : Answer) (bit : Bool) :
    app.PolicyInvariant (replyPlayers answer) (singleOpening bit) where
  respond execution who action valid chosen := by
    by_cases sender : who = alice
    · subst who
      have quiet : action = ⟨none⟩ := by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        simp only [show alice ≠ bob by decide, ↓reduceIte]
      subst action
      exact valid
    · intro packet present owned
      rcases action with ⟨_ | submission⟩
      · exact valid packet present owned
      · change packet ∈ execution.network.inputs ++ [_] at present
        rcases List.mem_append.mp present with prior | added
        · exact valid packet prior owned
        · obtain rfl := List.mem_singleton.mp added
          exact (sender owned).elim
  environment execution next cmd valid reached := by
    intro packet member owned
    rw [app.environmentStep_inputs execution next cmd reached] at member
    exact valid packet member owned

theorem omitted_inputs (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    (afterExpiry bit label slot false).network.inputs = [openingMessage bit] := by
  fin_cases slot
  · change (beforeBob bit label 0).network.inputs = _
    rw [beforeBob_first_network]
    rfl
  · change [(⟨(alice, 0), app.packet (secondLateDecision bit label 1 false).application alice []
      (attemptSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩))⟩ :
        Message Player app.Payload)] = _
    rw [secondLate_opening_packet]
    rfl

private theorem one_input (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    singleOpening bit (afterExpiry bit label slot false) := by
  intro packet present _
  rw [omitted_inputs] at present
  exact List.mem_singleton.mp present

theorem permitted_opening (bit : Bool) (traffic : List (Message Player app.Payload)) :
    countPermits traffic (openingMessage bit) = true := by
  rw [countPermits_eq_true_iff]
  have noEarlier (packet : Message Player app.Payload) :
      ¬ EarlierOwnPacket traffic (openingMessage bit) packet := fun h => Nat.not_lt_zero _ h.2.2
  refine ⟨rfl, ?_, fun previous earlier => (noEarlier previous earlier).elim⟩
  change certifiedOpening (openingMessage bit).payload = true ∧ _
  exact ⟨(certifiedOpening_iff _).mpr ⟨_, _, _, _, rfl⟩, rfl, rfl, rfl⟩

theorem no_charge_of_single_opening (q : Chance) (bit : Bool) (final : app.Execution)
    (last : (app.protocol initial horizon (builder q)).Trace (app.finished final))
    (only : ∀ packet ∈ final.network.inputs, packet.sender = alice → packet = openingMessage bit) :
    TerminalAudit.charge app.stateTraffic
      ((countAudit deadlines) leaks (fun actual => PMF.pure actual))
      (app.finished final) alice = 0 := by
  have inputs := app.stateTraffic_inputs initial horizon (builder q)
    last
  change (app.stateTraffic (app.finished final)).map ReactiveApplication.TrafficRecord.envelope =
    final.network.inputs at inputs
  apply app.sampledTrafficAudit_sound _ _ _ _ _ alice
  · intro observed supported
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
    exact List.Subset.refl _
  · intro record present owned
    change countPermits _ record.envelope = true
    have member := List.mem_map_of_mem (f := ReactiveApplication.TrafficRecord.envelope) present
    rw [inputs] at member
    rw [only record.envelope member owned]
    exact permitted_opening bit _

theorem no_sender_charge (q : Chance) (canDrop : q.1 < 1)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (index : Fin 6) (final : app.Execution)
    (reached : final ∈ (app.runRounds (builder q) (replyPlayers (answerValue index)) 15
      (afterExpiry bit label slot false)).support) :
    TerminalAudit.charge app.stateTraffic
      ((countAudit deadlines) leaks (fun actual => PMF.pure actual))
      (app.finished final) alice = 0 := by
  obtain ⟨trace⟩ := omitted_trace q canDrop bit label slot
  obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (builder q)
    (replyPlayers (answerValue index)) (replyPlayers_admissible q index) 0 15 _ _ trace reached
  exact no_charge_of_single_opening q bit final (menu.toRawTrace _ _ _ last)
    ((singleOpening_preserved (answerValue index) bit).runRounds (builder q) 15
      _ _ (one_input bit label slot) reached)

/-- After the same reachable disqualification, Bob has two admissible continuations.
Their terminal Alice payoffs differ by the reward for every forfeit and audit deposit. -/
theorem no_constant_disqualification_payoff (q : Chance) (canDrop : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 < reward) (deposit : Player → ℝ)
    (bit : Bool) (slot : Fin 2) :
    ¬ ∃ disqualifiedPayoff : ℝ, ∀ (index : Fin 6) (final : app.Execution),
      final ∈ (app.runRounds (builder q) (replyPlayers (answerValue index)) 15
        (afterExpiry bit 0 slot false)).support →
      payoff reward forfeit deposit (app.finished final) alice = disqualifiedPayoff := by
  rintro ⟨disqualifiedPayoff, constant⟩
  have value (index : Fin 6) (final : app.Execution)
      (reached : final ∈ (app.runRounds (builder q) (replyPlayers (answerValue index)) 15
        (afterExpiry bit 0 slot false)).support) :
      payoff reward forfeit (fun _ => 0) (app.finished final) alice = disqualifiedPayoff := by
    have equal := constant index final reached
    have clean := no_sender_charge q canDrop bit 0 slot index final reached
    simpa only [payoff, TerminalAudit.utility, clean, zero_mul, sub_zero] using equal
  obtain ⟨one, sentOne⟩ := (app.runRounds (builder q) (replyPlayers (answerValue 5)) 15
    (afterExpiry bit 0 slot false)).support_nonempty
  obtain ⟨zero, sentZero⟩ := (app.runRounds (builder q) (replyPlayers (answerValue 4)) 15
    (afterExpiry bit 0 slot false)).support_nonempty
  have gap := reply_payoff_difference reward forfeit bit
    (realized_reply_config q bit 0 slot _ one sentOne)
    (realized_reply_config q bit 0 slot _ zero sentZero)
  rw [value 5 one sentOne, value 4 zero sentZero, sub_self] at gap
  exact positive.ne' gap.symm

end Vegas.Examples.LateOpeningLedger
