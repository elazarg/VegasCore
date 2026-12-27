module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.SilentAnswer
public import Vegas.Ledger.View.Maintenance

@[expose] public section

/-! # Owner information while an event is not settled

The owner's actual policy can depend on its entire input and response recall.
When other players respond silently, equal complete traffic of the viewer
induces equal traffic laws through any finite roster. Passive samples, prepared
private material and emitted certificates are retained by this equality.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem bindingTraffic_owner_response (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : (reactiveApplication deadlines leaks).Execution) (owner : Player)
    (same : bindingTraffic deadlines leaks owner left = bindingTraffic deadlines leaks owner
      right)
    (response : (reactiveApplication deadlines leaks).Action) :
    bindingTraffic deadlines leaks owner
        (left.respond (reactiveApplication deadlines leaks) owner response) =
      bindingTraffic deadlines leaks owner
        (right.respond (reactiveApplication deadlines leaks) owner response) := by
  let app := reactiveApplication deadlines leaks
  have networks : left.network = right.network := congrArg Prod.fst same
  have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have recalled : left.logs owner = right.logs owner :=
    congrArg (fun value => value.2.2.2.1) same
  have views : left.application.playerView owner = right.application.playerView owner :=
    congrArg (fun value => value.2.2.2.2.1) same
  have observed : left.observe app owner = right.observe app owner := by
    change ReactiveApplication.PlayerView.mk _ _ _ = _
    rw [networks]
    exact congrArg₂ (fun view evidence =>
      (⟨right.network.observe owner, view, evidence⟩ : app.PlayerView)) views receipts
  have packet (submission : Submission graph) :
      app.packet (app.submit left.application owner submission) owner
          (left.network.known owner) submission =
        app.packet (app.submit right.application owner submission) owner
          (right.network.known owner) submission := by
    rw [networks]
    exact packet_playerView_congr deadlines leaks left.application right.application owner _
      submission views
  have afterRecall := app.respond_viewer_recall_eq left right owner owner response
    networks observed recalled (fun submission _ => packet submission)
  have afterViews := reactive_respond_playerView_congr deadlines leaks left right owner response
    views
  refine Prod.ext ?_ (Prod.ext receipts (Prod.ext environments
    (Prod.ext afterRecall (Prod.ext afterViews (congrArg PlayerView.publicView afterViews)))))
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => exact networks
  | some submission =>
      change (left.network.submit owner (app.packet
        (app.submit left.application owner submission) owner
          (left.network.known owner) submission)).2 = _
      rw [packet, networks]
      rfl

end Vegas.Ledger
