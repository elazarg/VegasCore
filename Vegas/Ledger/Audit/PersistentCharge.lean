module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Audit.ThinnedCollection
public import Vegas.Ledger.Response.RecordedCall
public import Vegas.Ledger.Contract.EventOwnership

@[expose] public section

/-! # A whole-batch count charge is fixed after an own violation -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}
  {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

private theorem no_owned_token (e : (app).Execution) (owner : Player)
    (early : ∀ event, graph.actor? event = some owner →
      ∃ pred ∈ graph.order.predecessors event,
        pred ∉ e.application.publicView.observation.completionOrder)
    (material : (app).Submission) (event : graph.EventId)
    (named : material.call.packet.event? graph = some event)
    (owns : graph.actor? event = some owner)
    (valid : (sentEnvelope timeouts leaks e owner material).payload.tokenValid = true) : False := by
  obtain ⟨other, names, tag⟩ :=
    (sentEnvelope timeouts leaks e owner material).payload.tokenValid_iff.mp valid
  change material.call.packet.event? graph = some other at names
  cases Option.some.inj (names.symm.trans named)
  obtain ⟨pred, prior, absent⟩ := early _ owns
  have issued := (reactiveApplication_packet_token timeouts leaks e.application owner
    (e.network.known owner) material).symm.trans tag
  rw [PublicView.tokenFor, named, Option.bind_some] at issued
  exact absent (((e.application.publicView.readinessToken?_eq_some_iff _ _).mp issued).2
    pred prior)

/-- Before the prerequisites of any owned event are complete, every packet
the player transmits fails the count verdict, even with arbitrary evidence. -/
theorem count_forbidden_before_owned_events (e : (app).Execution) (owner : Player)
    (early : ∀ event, graph.actor? event = some owner →
      ∃ pred ∈ graph.order.predecessors event,
        pred ∉ e.application.publicView.observation.completionOrder)
    (material : (app).Submission) (traffic : List (Message Player (app).Payload)) :
    countPermits traffic (sentEnvelope timeouts leaks e owner material) = false := by
  let message := sentEnvelope timeouts leaks e owner material
  apply Bool.eq_false_of_not_eq_true
  intro permitted
  obtain ⟨valid, correct, _⟩ := (countPermits_eq_true_iff traffic message).mp permitted
  obtain ⟨event, named, tag⟩ := message.payload.tokenValid_iff.mp valid
  exact no_owned_token e owner early material event named (correct.actor named) valid

/-- A submission made before any owned event has its prerequisites is rejected
even if it stays pending until the event becomes ready. -/
theorem handle_none_before_owned_events (e : (app).Execution) (owner : Player)
    (early : ∀ event, graph.actor? event = some owner →
      ∃ pred ∈ graph.order.predecessors event,
        pred ∉ e.application.publicView.observation.completionOrder)
    (material : (app).Submission) (later : State graph) :
    (app).handle later (sentEnvelope timeouts leaks e owner material) = none := by
  cases found : (app).handle later (sentEnvelope timeouts leaks e owner material) with
  | none => rfl
  | some next =>
    obtain ⟨valid, native, accepted, _⟩ := reactiveApplication_handle_eq_some _ _ _ _ _ found
    obtain ⟨event, named, owns⟩ := handle_event_actor _ _ _ _ accepted
    exact (no_owned_token e owner early material event named owns valid).elim

end Vegas.EventGraphRuntime
