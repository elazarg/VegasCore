module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Receiver
public import Vegas.Examples.LateOpeningLedger.FailureSupport
public import Vegas.Ledger.Execution.PacketEvidence
public import Vegas.Ledger.Execution.AssociationEvidence

@[expose] public section

/-! # What a certified pending opening tells the receiver at a raw information set -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

/-- Every legal raw history with this receiver view has the same initialized binding value.
The claim covers other pending traffic and every private representation of a submission. -/
theorem observed_bit_stored (q : Chance) (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control)) (bit : Bool)
    (observed : openingMessage bit ∈ (control.execution.observe app bob).messages.leaked)
    (associated : (control.execution.observe app bob).application.publicView.accepted
      (.inl aliceInput) = some aliceCandidate) :
    control.execution.application.config.store (.inl aliceInput) = some (.success bit) := by
  let binding := reactiveBindingInvariant deadlines leaks
  have bound : control.execution.application.BindingInvariant := by
    apply binding.history initial horizon (scheduler q) _ trace
    intro state member
    obtain ⟨source, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp member
    exact State.initial_bindingInvariant _
  let evidence := packetEvidence deadlines leaks
  have sound : evidence.Sound control.execution := evidence.history_sound initial horizon _ trace
  have fixed : control.execution.application.candidates.lookup aliceCandidate =
      .openable ⟨.bool, bit⟩ :=
    sound.leaked bob (openingMessage bit) observed ⟨aliceCandidate, ⟨.bool, bit⟩⟩
      List.mem_cons_self
  exact bound.opening_stored aliceBinding aliceCandidate bit associated fixed

private theorem omitted_view_leak (bit : Bool) (label : Fin 3) :
    openingMessage bit ∈ ((afterExpiry bit label 0 false).observe app bob).messages.leaked := by
  change openingMessage bit ∈ ((beforeBob bit label 0).network.learn bob {(alice, 0)}).leaked bob
  rw [beforeBob_first_network]
  exact List.mem_cons_self

/-- No hidden raw history in the information set of an observed, omitted first-late packet
can change Alice's bit. Every decoded continuation, under any raw policies, retains it. -/
theorem observed_expiry_terminal_bit (q : Chance) (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control))
    (bit : Bool) (label : Fin 3)
    (sameView : control.execution.observe app bob = (afterExpiry bit label 0 false).observe app bob)
    (players : Player → app.Policy) (count : Nat) (final : app.Execution)
    (continued : final ∈ (app.runRounds (scheduler q) players count control.execution).support)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (decoded : sourceReadout setup deadlines leaks (app.finished final) = some source) :
    (setup.parameterOutcome parameter source).1.1 = bit := by
  have stored := observed_bit_stored q control trace bit (sameView ▸ omitted_view_leak bit label)
    (by rw [sameView]; rfl)
  have finalBit := EventGraph.Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players count _ final continued)
    _ _ stored
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have bitCell := decodeState?_agrees (terminalRefs program) final.application.config.store _
    read (.there (.there (.there .here)))
  change final.application.config.store (.inl aliceInput) =
    some (cells.get (.there (.there (.there .here)))) at bitCell
  rw [finalBit] at bitCell
  change (cells.get (.there (.there (.there .here)))).getD false = bit
  rw [← Option.some.inj bitCell]
  rfl

/-- At every compatible raw history an omitted first-late opening fixes the unique
paying answer. A wrong or missing publication has nonpositive settled utility. -/
theorem observed_expiry_wrong_guess_payoff (q : Chance) (control : app.Control)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some control))
    (bit : Bool) (label : Fin 3)
    (sameView : control.execution.observe app bob = (afterExpiry bit label 0 false).observe app bob)
    (players : Player → app.Policy) (count : Nat) (final : app.Execution)
    (continued : final ∈ (app.runRounds (scheduler q) players count control.execution).support)
    (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (wrong : ∀ source, sourceReadout setup deadlines leaks (app.finished final) = some source →
      bobResult (publicOutcome program source) ≠
        .success (answerValue (if bit then 5 else 4))) :
    payoff reward forfeit deposit (app.finished final) bob ≤ 0 := by
  unfold payoff TerminalAudit.utility
  apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  change (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ ≤ 0
  cases decoded : sourceReadout setup deadlines leaks (app.finished final) with
  | none => exact le_rfl
  | some source =>
    apply le_trans (sub_le_self _ (mul_nonneg penalty (Nat.cast_nonneg _)))
    have known := observed_expiry_terminal_bit q control trace bit label sameView players count
      final continued source decoded
    have publicFailure := congrArg (fun v : app.PlayerView =>
      v.application.publicView.observation.store (.inr aliceEvent)) sameView
    change nativeGraph.publicStore control.execution.application.config.store (.inr aliceEvent) =
      nativeGraph.publicStore _ (.inr aliceEvent) at publicFailure
    rw [nativeGraph.publicStore_of_public _ _ (by decide),
      nativeGraph.publicStore_of_public _ _ (by decide)] at publicFailure
    have stored := EventGraph.Config.Step.path_store_of_some
      (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players count _ final continued)
      _ _ (publicFailure.trans (expiry_publication bit label 0 false))
    have invalid := wrong source decoded
    change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
    rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
    obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
    have image := decodeState?_agrees (terminalRefs program) final.application.config.store _
      read alicePublication
    change final.application.config.store (.inr aliceEvent) =
      some (cells.get alicePublication) at image
    have failed := Option.some.inj (image.symm.trans stored)
    unfold grossUtility
    split
    · exact le_rfl
    · rename_i answer answerRead
      simp only [show bob ≠ alice by decide, ↓reduceIte]
      change (if (cells.get alicePublication).isSuccess then _ else _) ≤ 0
      rw [failed]
      change (if answer.val = (if _ then 5 else 4) then (1 : ℝ) else 0) ≤ 0
      rw [known]
      apply le_of_eq (ite_eq_right _)
      intro same
      apply invalid
      change cells.get bobPublication = .success answer at answerRead
      change cells.get bobPublication = _
      rw [answerRead]
      apply congrArg PublicationResult.success
      apply Subtype.ext
      cases bit <;> exact same

end Vegas.Examples.LateOpeningLedger
