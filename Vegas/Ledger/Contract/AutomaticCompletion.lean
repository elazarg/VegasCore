module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Basic

@[expose] public section

/-! # Native automatic completion after disqualification

Automatic service uses the record of disqualifications retained by the graph configuration.
Each completion is an actual graph step and preserves disqualification membership.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

section

open EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

namespace State

/-- Structural readiness of a disqualified owner is serviced automatically. -/
def AutomaticReady (state : State graph) (event : graph.EventId) : Prop :=
  state.config.cut.Ready event ∧
    match graph.actor? event with
    | none => False
    | some owner => owner ∈ state.config.disqualified

instance (state : State graph) : DecidablePred state.AutomaticReady := fun event => by
  unfold AutomaticReady
  cases graph.actor? event <;> infer_instance

theorem AutomaticReady.owned {state : State graph} {event : graph.EventId}
    (eligible : state.AutomaticReady event) :
    ∃ owner, graph.actor? event = some owner ∧ owner ∈ state.config.disqualified := by
  rcases eligible with ⟨_, eligible⟩
  cases acting : graph.actor? event with
  | none => rw [acting] at eligible; exact eligible.elim
  | some owner => exact ⟨owner, rfl, by simpa only [acting] using eligible⟩

/-- A quiescent state's ready strategic event belongs to an active owner. -/
theorem active_of_ready_owned (state : State graph)
    (quiescent : ∀ event, ¬ state.AutomaticReady event)
    {event : graph.EventId} {owner : Player} (ready : state.config.cut.Ready event)
    (owned : graph.actor? event = some owner) : owner ∉ state.config.disqualified := by
  intro inactive
  exact quiescent event ⟨ready, by simpa only [owned] using inactive⟩

def completeAutomatic (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) : State graph :=
  state.completeFailure event eligible.1

/-- A mechanical failure adds exactly the actor to the set of disqualified players. -/
theorem completeFailure_disqualified (state : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (owner : Player)
    (acting : graph.actor? event = some owner) :
    (state.completeFailure event ready).config.disqualified = insert owner state.config.disqualified
      := by
  cases node : nodeView graph event with
  | bind actor payload outputEq codeEq =>
      have actorEq : graph.actor? event = some actor :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      have same := Option.some.inj (actorEq.symm.trans acting)
      subst actor
      simp only [State.completeFailure, node, State.complete]
      change (state.config.complete event ready _ _).disqualifications.disqualified = _
      rw [Config.complete_disqualifications, state.config.completion_bind_none_newlyDisqualified
        event owner
        payload outputEq codeEq]
      by_cases inactive : owner ∈ state.config.disqualifications.disqualified <;>
        simp_all [Config.disqualified]
  | resolve actor payload binding checks outputEq codeEq =>
      have actorEq : graph.actor? event = some actor :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      have same := Option.some.inj (actorEq.symm.trans acting)
      subst actor
      simp only [State.completeFailure, node, State.complete]
      change (state.config.complete event ready _ _).disqualifications.disqualified = _
      rw [Config.complete_disqualifications, state.config.completion_resolve_newlyDisqualified event
        owner
        payload binding checks outputEq codeEq]
      by_cases inactive : owner ∈ state.config.disqualifications.disqualified <;>
        simp_all [Config.disqualified, PublicationResult.isFailure]
  | sample payload law outputEq codeEq =>
      have ownerless : graph.actor? event = none :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      rw [ownerless] at acting
      cases acting

/-- Completing an already disqualified owner records chronology without a new disqualification. -/
theorem completeFailure_disqualifications_of_disqualified (state : State graph)
    (event : graph.EventId)
    (ready : state.config.cut.Ready event) (owner : Player)
    (acting : graph.actor? event = some owner) (inactive : owner ∈ state.config.disqualified) :
    (state.completeFailure event ready).config.disqualifications =
      state.config.disqualifications.record none := by
  have owned : (graph.nodes event).actor = some owner := acting
  cases view : nodeView graph event with
  | bind actor payload outputEq codeEq =>
      simp only [completeFailure, view, complete]
      rw [EventGraph.Config.complete_disqualifications,
        state.config.actualDecision_of_disqualified event owner owned inactive]
      rfl
  | resolve actor payload binding checks outputEq codeEq =>
      simp only [completeFailure, view, complete]
      rw [EventGraph.Config.complete_disqualifications,
        state.config.actualDecision_of_disqualified event owner owned inactive]
      rfl
  | sample payload law outputEq codeEq =>
      have actorEq : graph.actor? event = none :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      rw [actorEq] at acting
      cases acting

/-- Automatic completion retains the public history of one silent instruction. -/
theorem completeAutomatic_disqualifications (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    (state.completeAutomatic event eligible).config.disqualifications =
      state.config.disqualifications.record none := by
  obtain ⟨owner, acting, inactive⟩ := eligible.owned
  exact state.completeFailure_disqualifications_of_disqualified event eligible.1 owner acting
    inactive

/-- Automatic service cannot add or remove disqualified owners. -/
theorem completeAutomatic_disqualified (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    (state.completeAutomatic event eligible).config.disqualified = state.config.disqualified := by
  change (state.completeAutomatic event eligible).config.disqualifications.disqualified =
    state.config.disqualifications.disqualified
  rw [state.completeAutomatic_disqualifications event eligible]
  exact Disqualifications.disqualified_record_none _

/-- Every automatic service is a supported graph completion of a disqualified owner. -/
theorem completeAutomatic_step (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    ∃ action : graph.Action event,
      (state.completeAutomatic event eligible).config ∈
        (state.config.step event eligible.1 action).support := by
  obtain ⟨owner, acting, _⟩ := eligible.owned
  exact ⟨_, state.completeFailure_step event eligible.1 acting⟩

theorem completeAutomatic_progress (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    (state.completeAutomatic event eligible).config.remaining + 1 =
      state.config.remaining := by
  obtain ⟨action, realized⟩ := state.completeAutomatic_step event eligible
  exact state.config.remaining_step event eligible.1 action _ realized

open Classical in
/-- Bounded deterministic automatic service; no scheduler or owner is queried. -/
def drainFuel : Nat → State graph → State graph
  | 0, state => state
  | fuel + 1, state =>
      if pending : ∃ event, state.AutomaticReady event then
        drainFuel fuel (state.completeAutomatic (Classical.choose pending)
          (Classical.choose_spec pending))
      else state

/-- Automatic completions form an actual native graph-step path. -/
def AutomaticStep (before after : State graph) : Prop :=
  ∃ event, ∃ eligible : before.AutomaticReady event,
    after = before.completeAutomatic event eligible

/-- Every finite automatic path consists of supported steps of the graph executor. -/
theorem automatic_path_graph_steps {before after : State graph}
    (path : Relation.ReflTransGen AutomaticStep before after) :
    Relation.ReflTransGen EventGraph.Config.Step before.config after.config := by
  apply Relation.ReflTransGen.lift (fun current : State graph => current.config) _
    before after path
  intro left right moved
  obtain ⟨event, eligible, rfl⟩ := moved
  obtain ⟨action, supported⟩ := left.completeAutomatic_step event eligible
  exact ⟨event, eligible.1, action, supported⟩

theorem drainFuel_trace (fuel : Nat) (state : State graph) :
    Relation.ReflTransGen AutomaticStep state (drainFuel fuel state) := by
  induction fuel generalizing state with
  | zero => exact .refl
  | succ fuel ih =>
      unfold drainFuel
      split
      · rename_i pending
        exact (Relation.ReflTransGen.single ⟨_, Classical.choose_spec pending, rfl⟩).trans (ih _)
      · exact .refl

/-- Every predicate preserved by a single automatic completion is preserved
by the bounded drain's existing native step trace. -/
theorem drainFuel_induction (predicate : State graph → Prop)
    (preserves : ∀ (before : State graph) (event : graph.EventId)
      (eligible : before.AutomaticReady event), predicate before →
      predicate (before.completeAutomatic event eligible))
    (fuel : Nat) (state : State graph) (initial : predicate state) :
    predicate (drainFuel fuel state) := by
  have closed : ∀ {before after}, Relation.ReflTransGen AutomaticStep before after →
      predicate before → predicate after := by
    intro before after path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | @head before middle moved _ ih =>
        obtain ⟨event, eligible, rfl⟩ := moved
        exact fun valid => ih (preserves before event eligible valid)
  exact closed (drainFuel_trace fuel state) initial

theorem drainFuel_quiescent (fuel : Nat) (state : State graph)
    (enough : state.config.remaining ≤ fuel) :
    ∀ event, ¬ (drainFuel fuel state).AutomaticReady event := by
  induction fuel generalizing state with
  | zero =>
      intro event eligible
      have progress := state.completeAutomatic_progress event eligible
      omega
  | succ fuel ih =>
      unfold drainFuel
      split
      · rename_i pending
        apply ih
        have progress := state.completeAutomatic_progress _ (Classical.choose_spec pending)
        omega
      · rename_i clear
        exact fun event eligible => clear ⟨event, eligible⟩

theorem drainFuel_eq_of_clear (fuel : Nat) (state : State graph)
    (clear : ∀ event, ¬ state.AutomaticReady event) : drainFuel fuel state = state := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [drainFuel, show ¬ (∃ event, state.AutomaticReady event) from
      fun ⟨event, eligible⟩ => clear event eligible, ↓reduceDIte]

def drain (state : State graph) : State graph :=
  drainFuel state.config.remaining state

theorem drain_quiescent (state : State graph) :
    ∀ event, ¬ state.drain.AutomaticReady event :=
  drainFuel_quiescent _ _ le_rfl

theorem drain_eq_of_clear (state : State graph)
    (clear : ∀ event, ¬ state.AutomaticReady event) : state.drain = state :=
  drainFuel_eq_of_clear _ _ clear

theorem drainFuel_disqualified (fuel : Nat) (state : State graph) :
    (drainFuel fuel state).config.disqualified = state.config.disqualified := by
  exact drainFuel_induction (fun next => next.config.disqualified = state.config.disqualified)
    (fun before event eligible previous =>
      (before.completeAutomatic_disqualified event eligible).trans previous) fuel state rfl

theorem drainFuel_tables (fuel : Nat) (state : State graph) :
    (drainFuel fuel state).accepted = state.accepted ∧
      (drainFuel fuel state).candidates = state.candidates ∧
      (drainFuel fuel state).clock = state.clock := by
  apply drainFuel_induction (fun next => next.accepted = state.accepted ∧
    next.candidates = state.candidates ∧ next.clock = state.clock)
    (fun before event eligible previous => ?_) fuel state ⟨rfl, rfl, rfl⟩
  obtain ⟨accepted, candidates, clock⟩ := before.completeFailure_tables event eligible.1
  exact ⟨accepted.trans previous.1, candidates.trans previous.2.1, clock.trans previous.2.2⟩

theorem drain_trace (state : State graph) :
    Relation.ReflTransGen AutomaticStep state state.drain := drainFuel_trace _ _

theorem drain_disqualified (state : State graph) :
    state.drain.config.disqualified = state.config.disqualified :=
  drainFuel_disqualified _ _

theorem drain_tables (state : State graph) :
    state.drain.accepted = state.accepted ∧
      state.drain.candidates = state.candidates ∧
      state.drain.clock = state.clock := drainFuel_tables _ _

/-- Without a disqualification, automatic service changes nothing. -/
theorem drain_eq_of_empty (state : State graph) (empty : state.config.disqualified = ∅) :
    state.drain = state := by
  apply state.drain_eq_of_clear
  intro event eligible
  obtain ⟨owner, _, member⟩ := eligible.owned
  simp only [empty, Finset.notMem_empty] at member

/-- Draining native automatic completions follows a finite supported graph path. -/
theorem drain_graph_steps (state : State graph) :
    Relation.ReflTransGen EventGraph.Config.Step state.config state.drain.config :=
  automatic_path_graph_steps state.drain_trace

end State

end

section

/-! ## Outputs of automatic completion

Automatic completion completes a disqualified owner's ready event with its forced
failure. So every event a drain completes stores the failure of its kind: a
failed binding or a failed publication.
-/

open EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- The failure an event's forced completion stores: a failed binding or a
failed publication; none for chance. -/
def failureOutput (event : graph.EventId) : Option (graph.outputLayout event).Value :=
  match nodeView graph event with
  | .bind _ _ outputEq _ => some (cast (congrArg EventField.Value outputEq.symm) .failure)
  | .resolve _ _ _ _ outputEq _ => some (cast (congrArg EventField.Value outputEq.symm) .failure)
  | .sample .. => none

end

end Vegas.EventGraphRuntime
