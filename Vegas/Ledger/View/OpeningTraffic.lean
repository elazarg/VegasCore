module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.SilentAnswer
public import Vegas.Ledger.View.Maintenance

@[expose] public section

/-! # Opening windows after private binding histories

These couplings retain the real network, ledger recall, the viewer's input and
private recall. They do not equate other players' earlier private submissions.
The opening response still uses an authentic certificate and every passive
sample remains in the actual execution.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem bindingTraffic_include_of_handler (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : (reactiveApplication deadlines leaks).Execution) (viewer : Player)
    (same : bindingTraffic deadlines leaks viewer left = bindingTraffic deadlines leaks viewer
      right)
    (id : MessageId Player) (message : Message Player (EnvelopeContent graph))
    (found : left.network.lookup id = some message)
    (handled : ((reactiveApplication deadlines leaks).handle left.application message).map
        (fun state => state.playerView viewer) =
      ((reactiveApplication deadlines leaks).handle right.application message).map
        (fun state => state.playerView viewer)) :
    bindingTraffic deadlines leaks viewer
        (left.includePending (reactiveApplication deadlines leaks) id) =
      bindingTraffic deadlines leaks viewer
        (right.includePending (reactiveApplication deadlines leaks) id) := by
  let app := reactiveApplication deadlines leaks
  have networks : left.network = right.network := congrArg Prod.fst same
  have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have recalled : left.logs viewer = right.logs viewer :=
    congrArg (fun value => value.2.2.2.1) same
  have views : left.application.playerView viewer = right.application.playerView viewer :=
    congrArg (fun value => value.2.2.2.2.1) same
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  have rightFound : right.network.lookup id = some message := networks ▸ found
  simp only [bindingTraffic, ReactiveApplication.Execution.includePending,
    MessageNetwork.includePending, found, rightFound]
  cases first : (reactiveApplication deadlines leaks).handle left.application message with
  | none =>
      cases second : (reactiveApplication deadlines leaks).handle right.application message with
      | none =>
          simp only [Option.getD_none, Option.isSome_none]
          exact Prod.ext (by rw [networks]) (Prod.ext (by rw [receipts])
            (Prod.ext environments (Prod.ext recalled (Prod.ext views publics))))
      | some state =>
          simp only [first, second, Option.map_none, Option.map_some] at handled
          cases handled
  | some before =>
      cases second : (reactiveApplication deadlines leaks).handle right.application message with
      | none =>
          simp only [first, second, Option.map_none, Option.map_some] at handled
          cases handled
      | some after =>
          have nextViews : before.playerView viewer = after.playerView viewer := by
            simpa only [first, second, Option.map_some, Option.some.injEq] using handled
          simp only [Option.getD_some, Option.isSome_some]
          exact Prod.ext (by rw [networks]) (Prod.ext (by rw [receipts])
            (Prod.ext environments (Prod.ext recalled
              (Prod.ext nextViews (congrArg PlayerView.publicView nextViews)))))

/-- Real clock and expiry commands preserve the law of the viewer's traffic.
Public chance is handled with its source sample, rather than by this lemma. -/
theorem bindingTraffic_maintenance (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : (reactiveApplication deadlines leaks).Execution) (viewer : Player)
    (same : bindingTraffic deadlines leaks viewer left = bindingTraffic deadlines leaks viewer
      right)
    (command : EnvironmentCommand graph)
    (maintenance : ∀ event, command ≠ .executeSample event) :
    (left.environmentStep (reactiveApplication deadlines leaks) (.application command)).map
        (bindingTraffic deadlines leaks viewer) =
      (right.environmentStep (reactiveApplication deadlines leaks) (.application command)).map
        (bindingTraffic deadlines leaks viewer) := by
  let app := reactiveApplication deadlines leaks
  have networks : left.network = right.network := congrArg Prod.fst same
  have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have recalled : left.logs viewer = right.logs viewer :=
    congrArg (fun value => value.2.2.2.1) same
  have views : left.application.playerView viewer = right.application.playerView viewer :=
    congrArg (fun value => value.2.2.2.2.1) same
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  have environment : left.observeEnvironment app = right.observeEnvironment app := by
    change ReactiveApplication.EnvironmentView.mk left.network.publicView
      left.application.publicView left.receipts = _
    rw [networks, publics, receipts]
    rfl
  have changes := maintenance_playerView_congr deadlines left.application right.application viewer
    command maintenance views
  simp only [ReactiveApplication.Execution.environmentStep, PMF.map_comp]
  change (((environmentStep deadlines left.application command).map State.drain).map _) =
    (((environmentStep deadlines right.application command).map State.drain).map _)
  rw [PMF.map_comp, PMF.map_comp]
  rw [← PMF.bind_pure_comp, Function.comp_def, ← PMF.bind_pure_comp, Function.comp_def]
  apply bind_eq_of_map_eq _ _ _ _ changes
  intro before _ after _ equal
  have drained := State.drain_playerView_congr before after viewer equal
  apply congrArg PMF.pure
  dsimp only [bindingTraffic, Function.comp_apply]
  rw [networks, receipts, environments, environment, recalled, drained]
  exact congrArg (fun publicView => (right.network, right.receipts,
    right.environmentRecall ++ [⟨right.observeEnvironment app, .application command⟩],
      right.logs viewer, after.drain.playerView viewer, publicView))
        (congrArg PlayerView.publicView drained)

end Vegas.Ledger
