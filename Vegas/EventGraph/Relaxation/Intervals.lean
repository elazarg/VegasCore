module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Relaxation.Reveal

@[expose] public section

/-! # Runs of commitments and runs of reveals -/

namespace Vegas

open EventGraph

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Stop at the first rank that fails the predicate, or at the end of the graph. -/
private theorem exists_interval {n : ℕ} (p : Fin n → Prop) (start : Fin n) (first : p start) :
    ∃ finish, start.val < finish ∧ finish ≤ n ∧
      (∀ e : Fin n, start.val ≤ e.val → e.val < finish → p e) ∧
      ∀ e : Fin n, e.val = finish → ¬ p e := by
  classical
  let stop (k : ℕ) := start.val ≤ k ∧ ∀ e : Fin n, e.val = k → ¬ p e
  have last : stop n := ⟨start.isLt.le, fun e same => (e.isLt.ne same).elim⟩
  have existsStop : ∃ k, stop k := ⟨n, last⟩
  obtain ⟨after, closed⟩ := Nat.find_spec existsStop
  refine ⟨Nat.find existsStop, lt_of_le_of_ne after (fun h => closed start h first),
    Nat.find_min' existsStop last, ?_, closed⟩
  intro event lower upper
  by_contra absent
  exact Nat.find_min existsStop upper ⟨lower, fun other same => (Fin.ext same).symm ▸ absent⟩

/-- A run of commitments from `start` to `finish`: every event in between binds a value, and
the run ends at the last event or at an event with a public result. -/
structure CommitRun (graph : Vegas.EventGraph Player L) (start finish : Nat) : Prop where
  nonempty : start < finish
  bounded : finish ≤ graph.order.eventCount
  bindings : ∀ event : graph.EventId, start ≤ event.val → event.val < finish →
    ∃ owner payload, graph.outputLayout event = .binding owner payload
  closed : ∀ event : graph.EventId, event.val = finish → (graph.outputLayout event).IsPublic

/-- A commitment starts a run of commitments. -/
theorem exists_commitRun {start : graph.EventId}
    (privateOutput : ¬ (graph.outputLayout start).IsPublic) :
    ∃ finish, CommitRun graph start.val finish := by
  obtain ⟨finish, after, bounded, inside, closed⟩ :=
    exists_interval (fun e => ¬ (graph.outputLayout e).IsPublic) start privateOutput
  refine ⟨finish, after, bounded, ?_, fun e same => not_not.mp (closed e same)⟩
  intro event lower upper
  have hidden := inside event lower upper
  cases actor : graph.actor? event with
  | none => exact (hidden (EventCode.output_public_of_actor_none (graph.nodes event) actor)).elim
  | some owner =>
      obtain ⟨payload, binding⟩ :=
        (EventCode.output_public_or_binding_of_actor (graph.nodes event) owner actor).resolve_left
          hidden
      exact ⟨owner, payload, binding⟩

/-- A run of reveals from `start` to `finish`: every event in between is a
reveal, and the run ends at the last event or at an event that is not a reveal. -/
structure RevealRun (graph : Vegas.EventGraph Player L) (start finish : Nat) : Prop where
  nonempty : start < finish
  bounded : finish ≤ graph.order.eventCount
  publications : ∀ event : graph.EventId, start ≤ event.val → event.val < finish →
    (graph.outputLayout event).IsPublication
  closed : ∀ event : graph.EventId, event.val = finish →
    ¬ (graph.outputLayout event).IsPublication

/-- A reveal starts a run of reveals. -/
theorem exists_revealRun {start : graph.EventId}
    (publication : (graph.outputLayout start).IsPublication) :
    ∃ finish, RevealRun graph start.val finish := by
  obtain ⟨finish, after, bounded, inside, closed⟩ :=
    exists_interval (fun e => (graph.outputLayout e).IsPublication) start publication
  exact ⟨finish, after, bounded, inside, closed⟩

end Vegas
