module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Menu.Compiled
public import Vegas.Ledger.Response.Decision
public import Vegas.Ledger.Contract.HandleInvariant

@[expose] public section

/-! # Authentic opening responses in the full-source retained menu

Successful bindings identify authentic source disclosures independently of public guards.
Own recall enforces the separate once-per-event rule.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

section

/-! ## Authentic compiled disclosures

An active owner can transmit the authentic value of its accepted binding.
The handler evaluates public guards, so authentic disclosure can still fail.
These facts require no prediction that the resulting publication succeeds.
-/

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem reactiveResolutionPacket_opening {owner : Player}
    (who : Player) (event : graph.EventId) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (action : graph.Action event) (view : PlayerView graph)
    (active : who ∉ view.publicView.observation.disqualified)
    (discloses : cast (congrArg EventField.Action outputEq) action = true)
    (value : L.Val payload)
    (stored : binding.get? view.observation.store = some (.success value))
    (candidate : Handle graph)
    (associated : view.publicView.accepted binding.field = some candidate)
    (owned : candidate.1 = who) :
    reactiveResolutionPacket who event payload binding checks outputEq action view =
      some (.opening event candidate ⟨payload, value⟩) := by
  simp only [reactiveResolutionPacket, ite_eq_right active, discloses, ↓reduceIte,
    stored, associated, owned]

end

section

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

/-- The authentic compiler response is the unique semantic normal form
of its matching certificate, including forwarding aliases. -/
theorem serviceDecision_authentic_opening
    (execution : (reactiveApplication timeouts leaks).Execution)
    (recalled : execution.InputRecall (reactiveApplication timeouts leaks))
    (owner : Player) (event : graph.EventId) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq)
      (graph.nodes event) = .resolve owner payload binding checks)
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (candidate : Handle graph) (value : L.Val payload)
    (associated : execution.application.accepted binding.field = some candidate)
    (owned : candidate.1 = owner)
    (fixed : execution.application.candidates.lookup candidate = .openable ⟨payload, value⟩)
    (active : owner ∉ execution.application.config.disqualified)
    (stored : binding.get? execution.application.config.store = some (.success value)) :
    let app := reactiveApplication timeouts leaks
    serviceDecision timeouts leaks owner (execution.logs owner) (execution.observe app owner)
      event (cast (congrArg EventField.Action outputEq.symm) true) =
      ⟨some ((disclosureSubmission (.opening event candidate ⟨payload, value⟩)).normalizeReactive
          owner
          (app.observePlayer execution.application owner) (execution.network.known owner))⟩ := by
  intro app
  have localResult : binding.get?
      (app.observePlayer execution.application owner).observation.store =
      some (.success value) := by
    change binding.get? (graph.playerStore owner execution.application.config.store) = _
    rw [binding.get?_playerStore owner execution.application.config.store rfl]
    exact stored
  have packet := reactiveResolutionPacket_opening owner event payload binding checks outputEq
    (cast (congrArg EventField.Action outputEq.symm) true)
    (app.observePlayer execution.application owner) active (by simp only [cast_cast, cast_eq]) value
    localResult candidate associated owned
  have localFixed : (app.observePlayer execution.application owner).candidates candidate.2 =
      .openable ⟨payload, value⟩ := by
    change execution.application.candidates.lookup (owner, candidate.2) = _
    simpa only [← owned, Prod.mk.eta] using fixed
  have normalized := disclosureSubmission_normalize_opening owner
    (app.observePlayer execution.application owner) event candidate ⟨payload, value⟩
      owned localFixed
  have known := app.known_from_recall execution owner recalled
  change execution.network.known owner = ReactiveApplication.ResponseMenu.knownPackets
    (execution.logs owner) (execution.observe app owner) at known
  have view : (execution.observe app owner).application =
      app.observePlayer execution.application owner := rfl
  have activeView : owner ∉
      (app.observePlayer execution.application owner).publicView.observation.disqualified := active
  simp only [serviceDecision, view, reactiveDecision, ite_eq_right activeView, node, packet,
    Option.map_some, normalized]
  change (⟨some ((disclosureSubmission (.opening event candidate
      ⟨payload, value⟩)).normalizeReactive
          owner
      (app.observePlayer execution.application owner)
      (ReactiveApplication.ResponseMenu.knownPackets (execution.logs owner)
        (execution.observe app owner)))⟩ : app.Action) = _
  rw [← known]

end

end Vegas.EventGraphRuntime
