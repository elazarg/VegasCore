module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.Traffic
public import Interaction.Recall.MessageRecord

@[expose] public section

/-! # Scheduled opaque bindings under passive observation

A designated existing owner visit submits one canonical binding. All other
visits respond silently. The actual roster law has
the same foreign auxiliary observable for any private binding result. The owner
case requires the same private result. The policy uses only its actual response
count to choose the visit.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem bindingTraffic_activation (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : (reactiveApplication deadlines leaks).Execution) (viewer actor : Player)
    (same : bindingTraffic deadlines leaks viewer left = bindingTraffic deadlines leaks viewer
      right)
    (sample : Finset (MessageId Player)) :
    bindingTraffic deadlines leaks viewer
        (left.sampledActivation (reactiveApplication deadlines leaks) actor sample) =
      bindingTraffic deadlines leaks viewer
        (right.sampledActivation (reactiveApplication deadlines leaks) actor sample) := by
  have networks := congrArg Prod.fst same
  have receipts := congrArg (fun value => value.2.1) same
  have environments := congrArg (fun value => value.2.2.1) same
  have privateViews := congrArg (fun value => value.2.2.2) same
  have publics := congrArg (fun value => value.2.2.2.2.2) same
  dsimp only [bindingTraffic] at networks receipts environments privateViews publics
  have observed : left.observeEnvironment (reactiveApplication deadlines leaks) =
      right.observeEnvironment (reactiveApplication deadlines leaks) := by
    change ReactiveApplication.EnvironmentView.mk left.network.publicView
      left.application.publicView left.receipts = _
    rw [networks, publics, receipts]
    rfl
  refine Prod.ext ?_ (Prod.ext receipts (Prod.ext ?_ privateViews))
  · change left.network.learn actor sample = right.network.learn actor sample
    rw [networks]
  · change left.environmentRecall ++ [⟨left.observeEnvironment _, .activate actor⟩] = _
    rw [environments, observed]
    rfl

theorem bindingTraffic_silent (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : (reactiveApplication deadlines leaks).Execution) (viewer actor : Player)
    (same : bindingTraffic deadlines leaks viewer left = bindingTraffic deadlines leaks viewer
      right)
    (response : (reactiveApplication deadlines leaks).Action)
    (transport : response = ⟨none⟩) :
    bindingTraffic deadlines leaks viewer
        (left.respond (reactiveApplication deadlines leaks) actor response) =
      bindingTraffic deadlines leaks viewer
        (right.respond (reactiveApplication deadlines leaks) actor response) := by
  let app := reactiveApplication deadlines leaks
  have networks := congrArg Prod.fst same
  have receipts := congrArg (fun value => value.2.1) same
  have environments := congrArg (fun value => value.2.2.1) same
  have recalled := congrArg (fun value => value.2.2.2.1) same
  have views := congrArg (fun value => value.2.2.2.2.1) same
  have publics := congrArg (fun value => value.2.2.2.2.2) same
  dsimp only [bindingTraffic] at networks receipts environments recalled views publics
  have observed : left.observe app viewer = right.observe app viewer := by
    change ReactiveApplication.PlayerView.mk _ _ _ = _
    rw [networks]
    exact congrArg₂ (fun view receipts =>
      (⟨right.network.observe viewer, view, receipts⟩ : app.PlayerView)) views receipts
  have recalledAfter := app.respond_viewer_recall_eq left right actor viewer response
    networks observed recalled (by
      intro submission transmitted
      rcases transport with rfl
      cases transmitted)
  have firstState : (left.respond app actor response).application = left.application := by
    rcases transport with rfl
    rfl
  have secondState : (right.respond app actor response).application = right.application := by
    rcases transport with rfl
    rfl
  refine Prod.ext ?_ (Prod.ext receipts (Prod.ext environments (Prod.ext recalledAfter ?_)))
  · rcases transport with rfl
    exact networks
  · change ((left.respond app actor response).application.playerView viewer,
        (left.respond app actor response).application.publicView) =
      ((right.respond app actor response).application.playerView viewer,
        (right.respond app actor response).application.publicView)
    rw [firstState, secondState]
    exact Prod.ext views publics

end Vegas.Ledger
