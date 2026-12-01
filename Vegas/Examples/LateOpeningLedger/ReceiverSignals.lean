module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.LabelGuess

@[expose] public section

/-! # Which private draws the two late receipt records distinguish -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Protocol
  LateOpeningRuntimeSource

private theorem first_view (bit other : Bool) (x y : Fin 3) :
    (firstLateDecision bit x).application.playerView bob =
      (firstLateDecision other y).application.playerView bob := by
  unfold State.playerView
  congr 1
  · unfold State.publicView
    congr 1
    apply EventPublicObservation.ext <;> try rfl
    funext ref
    rcases ref with ref | ref <;> fin_cases ref <;> rfl
  · apply EventPlayerObservation.ext <;> try rfl
    funext ref
    rcases ref with ref | ref <;> fin_cases ref <;> rfl
  · funext slot
    cases slot with
    | initial ref => fin_cases ref <;> rfl
    | prepared serial => rfl

private theorem receipt_view (bit other : Bool) (x y : Fin 3) (published : Bool)
    (known : published = true → bit = other) :
    (postLotteryState bit x published).playerView bob =
      (postLotteryState other y published).playerView bob := by
  have result : (if published then PublicationResult.success bit else .failure) =
      (if published then PublicationResult.success other else .failure) := by
    split
    · exact congrArg PublicationResult.success (known ‹_›)
    · rfl
  unfold State.playerView
  congr 1
  · unfold State.publicView
    congr 1
    apply EventPublicObservation.ext <;> try rfl
    · funext ref
      rcases ref with ref | ref <;> fin_cases ref <;> first | rfl | exact congrArg some result
    · cases published <;> rfl
  · apply EventPlayerObservation.ext <;> try rfl
    · funext ref
      rcases ref with ref | ref <;> fin_cases ref <;> first | rfl | exact congrArg some result
    · cases published <;> rfl
  · funext slot
    cases slot with
    | initial ref => fin_cases ref <;> rfl
    | prepared serial => rfl

private theorem before_messages (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    (beforeLottery bit label slot (slot == 0)).network.observe bob =
      ⟨if slot == 0 then [openingMessage bit] else [], []⟩ := by
  fin_cases slot
  · change (((beforeBob bit label 0).network.learn bob {(alice, 0)}).observe bob) = _
    rw [beforeBob_first_network]
    rfl
  · rfl

private theorem receipt_messages (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool) :
    (afterExpiry bit label slot published).network.observe bob =
      ⟨if slot == 0 then [openingMessage bit] else [],
        if published then [openingMessage bit] else []⟩ := by
  let e := beforeLottery bit label slot (slot == 0)
  have view := before_messages bit label slot
  change e.network.observe bob = _ at view
  cases published
  · exact view
  · change ((e.includePending app (alice, 0)).network.observe bob) = _
    rw [app.includePending_network, MessageNetwork.includePending, beforeLottery_lookup]
    have learned := congrArg MessageNetwork.PlayerView.leaked view
    have history := congrArg MessageNetwork.PlayerView.ledger view
    change e.network.leaked bob = _ at learned
    change e.network.ledger = [] at history
    change MessageNetwork.PlayerView.mk (e.network.leaked bob)
      (List.append e.network.ledger [openingMessage bit]) = _
    rw [learned, history]
    rfl

private theorem receipt_record (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool) :
    (afterExpiry bit label slot published).receipts =
      (if published then [((alice, 0), true)] else []) := by
  cases published
  · fin_cases slot <;> rfl
  · let e := beforeLottery bit label slot (slot == 0)
    have empty : e.receipts = [] := by fin_cases slot <;> rfl
    change (e.includePending app (alice, 0)).receipts = _
    unfold ReactiveApplication.Execution.includePending
    rw [MessageNetwork.includePending, beforeLottery_lookup]
    change e.receipts ++ [((alice, 0), (app.handle e.application (openingMessage bit)).isSome)] = _
    rw [empty, handle_late_opening]
    rfl

/-- All private labels produce exactly the same receiver decision information at each
canonical receipt. At a dropped second send even the private bit can vary freely. -/
theorem receiver_record_eq (bit other : Bool) (x y : Fin 3) (slot : Fin 2) (published : Bool)
    (known : slot = 0 ∨ published = true → bit = other) :
    ([bobObservationRecord bit x (slot == 0)], (afterExpiry bit x slot published).observe app bob) =
      ([bobObservationRecord other y (slot == 0)],
        (afterExpiry other y slot published).observe app bob) := by
  have leak : (if slot == 0 then [openingMessage bit] else []) =
      (if slot == 0 then [openingMessage other] else []) := by
    by_cases hit : slot = 0
    · rw [known (Or.inl hit)]
    · simp [hit]
  have publicBits : (if published then [openingMessage bit] else []) =
      (if published then [openingMessage other] else []) := by
    cases published
    · rfl
    · rw [known (Or.inr rfl)]
  apply Prod.ext
  · unfold bobObservationRecord
    rw [leak, first_view bit other x y]
  · unfold ReactiveApplication.Execution.observe
    rw [receipt_messages, receipt_messages, leak, publicBits, receipt_record, receipt_record]
    change ReactiveApplication.PlayerView.mk (app := app) _ ((afterExpiry _ _ _ _).application
      |>.playerView bob) _ = _
    rw [expiry_physical, receipt_view bit other x y published (fun h => known (Or.inr h))]
    rw [expiry_physical]
    rfl

local notation "model" q => menu.information initial horizon (scheduler q)

/-- At either successful receipt, every private label has positive posterior probability
under each completely mixed Bayes assessment, even along sequences approaching an
off-path decision. -/
theorem fully_mixed_receipt_support (q : Chance) (offers : 0 < q.1) (bit : Bool)
    (representative : Fin 3) (slot : Fin 2) (a : (model q).BehavioralAssessment)
    (mixed : a.IsFullyMixed)
    (bayes : InformationModel.BehavioralAssessment.IsBayesConsistent (model q) a
      (menu.decisionInformationAntichain initial horizon (scheduler q)))
    (site : (model q).InformationSite bob) (info : site.1 =
      some ([bobObservationRecord bit representative (slot == 0)],
        (afterExpiry bit representative slot true).observe app bob)) (label : Fin 3) :
    label ∈ ((a.belief bob site).map fun h => stateLabel h.1.state).support := by
  obtain ⟨other, observed, h, atReceipt⟩ :=
    successful_publication_history q offers bit label slot
  have shared := receiver_record_eq bit bit label representative slot true (fun _ => rfl)
  have equal : other = site := Subtype.ext (observed.trans ((congrArg some shared).trans info.symm))
  subst other
  refine (PMF.mem_support_map_iff ..).mpr ⟨h, ?_, ?_⟩
  · let antichain := menu.decisionInformationAntichain initial horizon (scheduler q)
    have mass := (model q).informationMass_pos_of_fullSupport a.strategy mixed bob site
    have finite := lt_of_le_of_lt ((model q).informationMass_le_one a.strategy bob site
      (antichain bob site)) ENNReal.one_lt_top
    rw [PMF.mem_support_iff, bayes bob site mass h, div_eq_mul_inv]
    exact mul_ne_zero ((model q).historyReachWeight_pos_of_fullSupport a.strategy mixed h.1).ne'
      (ENNReal.inv_ne_zero.mpr finite.ne)
  · rw [atReceipt]
    change executionLabel (recorded (afterExpiry bit label slot true) (.activate bob)
      (afterExpiry bit label slot true).application) = label
    apply Fin.ext
    let read (e : app.State) := (e.config.inputs labelInput : Label).val.toNat
    change read (afterExpiry bit label slot true).application = label.val
    rw [expiry_physical]
    rfl

end Vegas.Examples.LateOpeningLedger
