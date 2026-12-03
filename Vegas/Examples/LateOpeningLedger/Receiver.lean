module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Externality

@[expose] public section

/-! # Audit exemption and a payoff ceiling for the receiver

The two lawful reply packets incur no count charge. Nonnegative penalties
and deposits bound the receiver's payoff by one at every native state.
-/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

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

end Vegas.Examples.LateOpeningLedger
