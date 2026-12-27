module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Assembly
public import Vegas.Ledger.Contract.Basic
public import VegasTests.SourceSemantics

@[expose] public section

/-! # Ledger compiled-event message integration

The mixed source fixture is executed through ledger commitment and opening
handlers followed by the dependent chance command.
-/

namespace VegasTests.EventMessages

open GameTheory.Math.Probability Interaction Vegas

noncomputable section

abbrev TestPlayer := VegasTests.SourceSemantics.Player
abbrev graph := VegasTests.SourceSemantics.mixedSetup.programOrderGraph
abbrev inputs : graph.Inputs :=
  VegasTests.SourceSemantics.mixedSetup.eventInputs VegasTests.SourceSemantics.mixedState

def deadlines : EventDeadlines graph where
  duration _ := 10

def initial : Ledger.State graph :=
  Ledger.State.initial inputs

abbrev choiceEvent : graph.EventId := ⟨0, by decide⟩
abbrev choiceReveal : graph.EventId := ⟨1, by decide⟩
abbrev seedReveal : graph.EventId := ⟨2, by decide⟩
abbrev coinEvent : graph.EventId := ⟨3, by decide⟩

abbrev choiceHandle : Ledger.Handle graph :=
  (.alice, .prepared 0)

abbrev seedHandle : Ledger.Handle graph :=
  (.alice, .initial ⟨0, by decide⟩)

def choiceRaw (value : Option Bool) : Ledger.Raw simpleExpr :=
  ⟨.option .bool, value⟩

def seedRaw : Ledger.Raw simpleExpr := ⟨.bool, true⟩

def prepared : Ledger.State graph :=
  Ledger.privateStep initial .alice
    (.prepare 0 (choiceRaw none))

def commitment : Message TestPlayer (Ledger.Packet graph) :=
  ⟨(.alice, 0), .commitment choiceEvent choiceHandle⟩

theorem choiceReady : prepared.config.cut.Ready choiceEvent := by
  change (EventOrder.Cut.empty graph.order).Ready choiceEvent
  decide

private theorem choiceTimely : prepared.WithinDeadline deadlines choiceEvent := by
  change 0 < 10
  decide

private theorem choiceUnused : prepared.HandleUnused choiceHandle := by
  intro field accepted
  change (Ledger.State.initial inputs).accepted field =
      some choiceHandle at accepted
  obtain ⟨input, owner, payload, _field, _layout, handle⟩ :=
    Ledger.State.initial_accepted_eq_some
      inputs field choiceHandle accepted
  cases handle

private theorem preparedResult :
    prepared.bindingResult choiceHandle (.option .bool) = .success none := by
  rfl

def bound : Ledger.State graph :=
  { (prepared.complete choiceEvent choiceReady (some (.success none)) (.success none)) with
    accepted := Function.update prepared.accepted (.inr choiceEvent) (some choiceHandle)
    candidates := prepared.candidates.freeze choiceHandle }

private theorem handle_commitment :
    Ledger.handle deadlines prepared commitment = some bound := by
  unfold commitment
  rw [Ledger.handle_commitment_eq deadlines prepared (.alice, 0) choiceEvent
    choiceHandle .alice (.option .bool) rfl rfl rfl choiceReady choiceTimely
    (by change .alice ∉ (∅ : Finset TestPlayer); simp) rfl rfl rfl
    choiceUnused]
  simp [bound, preparedResult]

def choiceOpening : Message TestPlayer (Ledger.Packet graph) :=
  ⟨(.alice, 1), .opening choiceReveal choiceHandle (choiceRaw none)⟩

def seedOpening : Message TestPlayer (Ledger.Packet graph) :=
  ⟨(.alice, 2), .opening seedReveal seedHandle seedRaw⟩

theorem choiceRevealReady : bound.config.cut.Ready choiceReveal := by
  unfold bound prepared initial
  decide

private theorem choiceRevealTimely : bound.WithinDeadline deadlines choiceReveal := by
  change 0 < 10
  decide

def choiceOpened : Ledger.State graph :=
  bound.complete choiceReveal choiceRevealReady true (.success none)

private theorem handle_choice_opening :
    Ledger.handle deadlines bound choiceOpening = some choiceOpened := by
  unfold choiceOpening choiceRaw
  rw [Ledger.handle_opening_eq deadlines bound (.alice, 1) choiceReveal
    choiceHandle .alice (.option .bool) _ _ rfl rfl rfl choiceRevealReady
    choiceRevealTimely (by change .alice ∉ (∅ : Finset TestPlayer); simp)
    rfl rfl rfl none rfl rfl (.success none) rfl]
  rfl

theorem seedRevealReady : choiceOpened.config.cut.Ready seedReveal := by
  unfold choiceOpened bound prepared initial
  decide

private theorem seedRevealTimely : choiceOpened.WithinDeadline deadlines seedReveal := by
  change 0 < 10
  decide

def seedOpened : Ledger.State graph :=
  choiceOpened.complete seedReveal seedRevealReady true (.success true)

private theorem handle_seed_opening :
    Ledger.handle deadlines choiceOpened seedOpening = some seedOpened := by
  unfold seedOpening seedRaw
  rw [Ledger.handle_opening_eq deadlines choiceOpened (.alice, 2) seedReveal
    seedHandle .alice .bool _ _ rfl rfl rfl seedRevealReady seedRevealTimely
    (by change .alice ∉ (∅ : Finset TestPlayer); simp)
    rfl rfl rfl true rfl rfl (.success true) rfl]
  rfl

def settled? : Option (Ledger.State graph) := do
  let afterChoice ← Ledger.handle deadlines prepared commitment
  let afterChoiceOpening ← Ledger.handle deadlines afterChoice choiceOpening
  Ledger.handle deadlines afterChoiceOpening seedOpening

private theorem settled_eq : settled? = some seedOpened := by
  unfold settled?
  rw [handle_commitment]
  change (do
    let afterChoiceOpening ← Ledger.handle deadlines bound choiceOpening
    Ledger.handle deadlines afterChoiceOpening seedOpening) = some seedOpened
  rw [handle_choice_opening]
  exact handle_seed_opening

def successfulRun : PMF (Ledger.State graph) :=
  match settled? with
  | none => PMF.pure prepared
  | some settled => Ledger.environmentStep deadlines settled (.executeSample coinEvent)

def payout? (state : Ledger.State graph) :
    Option (List (TestPlayer × Int)) :=
  if terminal : state.config.cut.Terminal then
    some (state.config.payoutValues terminal)
  else none

/-- Ledger commitment and opening handlers followed by the chance command
reach the compiled terminal graph and retain the source program's successful
payoff. The fair coin is sampled once, but it does not affect this branch. -/
example :
    successfulRun.map payout? =
      PMF.pure (some [(.alice, 10)]) := by
  unfold successfulRun
  rw [settled_eq]
  simp only [Ledger.environmentStep]
  change PMF.map _ (PMF.map _ (PMF.map (fun _value : Bool => _) _)) = _
  simp only [PMF.map_comp]
  change (PMF.map (fun _ : Bool =>
    some ([((VegasTests.SourceSemantics.Player.alice), 10)] :
      List (VegasTests.SourceSemantics.Player × Int))) _) = _
  exact PMF.map_const _ _

end

end VegasTests.EventMessages
