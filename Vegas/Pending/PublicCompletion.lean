module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.EventPublicState

@[expose] public section

/-! # What the public sees of a completed event

When an event completes and nobody fails, the public view of the contract after it is
a function of the view before it, the handle accepted for a binding, and the public
values after it (`Vegas.EventGraphRuntime.PublicView.complete`). The hidden value of a
binding has no influence.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- The handle that a packet commits to. -/
def Payload.handle? : Payload graph → Option (Handle graph)
  | .commitment _ handle => some handle
  | .opening _ _ _ | .malformed _ => none

namespace PublicView

/-- The first event that is ready. In a graph whose events come one after another it
is the only one. -/
def openEvent? (view : PublicView graph) : Option graph.EventId :=
  (List.finRange graph.order.eventCount).find? fun event => decide (view.EventReady event)

theorem openEvent?_ready {view : PublicView graph} {event : graph.EventId}
    (first : view.openEvent? = some event) : view.EventReady event :=
  of_decide_eq_true (List.find?_some (p := fun event => decide (view.EventReady event)) first)

theorem openEvent?_eq_some {view : PublicView graph} {event : graph.EventId}
    (ready : view.EventReady event) (only : ∀ other, view.EventReady other → other = event) :
    view.openEvent? = some event := by
  cases first : view.openEvent? with
  | none =>
      have absent := List.find?_eq_none.mp first event (List.mem_finRange event)
      exact (absent (decide_eq_true ready)).elim
  | some other => rw [only other (openEvent?_ready first)]

theorem openEvent?_eq_none {view : PublicView graph} (none_ : view.openEvent? = none)
    (event : graph.EventId) : ¬ view.EventReady event := fun ready =>
  List.find?_eq_none.mp none_ event (List.mem_finRange event) (decide_eq_true ready)

/-- There is time to include a packet for the event. -/
def Timely (timeouts : EventTimeouts graph) (view : PublicView graph) (event : graph.EventId) :
    Prop :=
  ∃ entered, view.activatedAt event = some entered ∧
    view.clock - entered < timeouts.duration event

/-- The event has been open for its whole duration. -/
def Due (timeouts : EventTimeouts graph) (view : PublicView graph) (event : graph.EventId) :
    Prop :=
  ∃ entered, view.activatedAt event = some entered ∧
    timeouts.duration event ≤ view.clock - entered

open Classical in
/-- The public view after an event completes and nobody fails. It takes the handle that
was accepted, if the event is a binding, and the values after the completion. -/
def complete (view : PublicView graph) (event : graph.EventId) (handle : Option (Handle graph))
    (store : EventGraph.Store graph.layout) : PublicView graph :=
  let after : PublicView graph := { view with
    observation :=
      { completionOrder := view.observation.completionOrder ++ [event]
        store := graph.publicStore store
        defaults := view.observation.defaults.record none }
    accepted := handle.elim view.accepted fun handle =>
      Function.update view.accepted (.inr event) (some handle) }
  { after with
    activatedAt := fun other => if after.EventReady other then
        (graph.actor? other).bind fun _ =>
          (view.activatedAt other).orElse fun _ => some view.clock
      else none }

/-- The public view before any event, given the public inputs. -/
def start (store : EventGraph.Store graph.layout) : PublicView graph :=
  let before : PublicView graph :=
    { observation :=
        { completionOrder := [], store := graph.publicStore store, defaults := ⟨[]⟩ }
      accepted := State.initialAccepted
      clock := 0
      activatedAt := fun _ => none }
  { before with
    activatedAt := fun event => if before.EventReady event then
        (graph.actor? event).map fun _ => 0
      else none }

/-- The start depends on the public values only. -/
theorem start_congr {first second : EventGraph.Store graph.layout}
    (same : graph.publicStore first = graph.publicStore second) : start first = start second := by
  unfold start
  rw [same]

/-- Only the public values matter. -/
theorem complete_publicStore (view : PublicView graph) (event : graph.EventId)
    (handle : Option (Handle graph)) (store : EventGraph.Store graph.layout) :
    view.complete event handle (graph.publicStore store) = view.complete event handle store := by
  have twice : graph.publicStore (graph.publicStore store) = graph.publicStore store := by
    funext field
    simp only [EventGraph.publicStore]
    split <;> rfl
  simp only [complete, twice]

end PublicView

namespace State

theorem timely_iff (timeouts : EventTimeouts graph) (state : State graph)
    (event : graph.EventId) :
    state.publicView.Timely timeouts event ↔ state.WithinDeadline timeouts event := by
  unfold PublicView.Timely WithinDeadline
  change (∃ entered, state.activatedAt event = some entered ∧ _) ↔ _
  cases state.activatedAt event with
  | none => simp
  | some entered => simp [publicView]

/-- Expiry completes an event as failed if the event is due. -/
theorem expire_failed [DecidableEq Player] (timeouts : EventTimeouts graph)
    (state : State graph)
    (event : graph.EventId) (opened : state.publicView.EventReady event)
    (due : state.publicView.Due timeouts event) :
    ∃ ready, expire timeouts state event = state.completeFailure event ready := by
  have ready := (state.publicView_eventReady event).mp opened
  obtain ⟨entered, activated, elapsed⟩ := due
  refine ⟨ready, ?_⟩
  unfold expire
  rw [dite_eq_left ready]
  split
  · rename_i absent
    rw [show state.activatedAt event = some entered from activated] at absent
    cases absent
  · rename_i other found
    obtain rfl := Option.some.inj (activated.symm.trans found)
    exact dite_eq_left elapsed

/-- Otherwise expiry changes nothing. -/
theorem expire_still [DecidableEq Player] (timeouts : EventTimeouts graph) (state : State graph)
    (event : graph.EventId) (still : ¬ (state.publicView.EventReady event ∧
      state.publicView.Due timeouts event ∧ (graph.actor? event).isSome)) :
    expire timeouts state event = state := by
  unfold expire
  split
  · rename_i ready
    split
    · rfl
    · rename_i entered activated
      split
      · rename_i due
        cases view : nodeView graph event with
        | sample payload law outputEq codeEq => simp only [completeFailure, view]
        | bind owner payload outputEq codeEq =>
            exact (still ⟨(state.publicView_eventReady event).mpr ready, ⟨entered, activated, due⟩,
              Option.isSome_iff_exists.mpr ⟨owner, nodeView_bind_actor outputEq codeEq⟩⟩).elim
        | resolve owner payload binding checks outputEq codeEq =>
            exact (still ⟨(state.publicView_eventReady event).mpr ready, ⟨entered, activated, due⟩,
              Option.isSome_iff_exists.mpr ⟨owner, nodeView_resolve_actor outputEq codeEq⟩⟩).elim
      · rfl
  · rfl

/-- Only a sample that is ready can be executed. -/
theorem executeSample_still [DecidableEq Player] (state : State graph) (event : graph.EventId)
    (still : ¬ (state.publicView.EventReady event ∧ graph.actor? event = none)) :
    executeSample state event = PMF.pure state := by
  unfold executeSample
  split
  · rename_i ready
    split
    · rename_i payload law outputEq codeEq _
      exact (still ⟨(state.publicView_eventReady event).mpr ready,
        nodeView_sample_actor outputEq codeEq⟩).elim
    · rfl
    · rfl
  · rfl

/-- Executing a sample takes a step of the graph. -/
theorem executeSample_step [DecidableEq Player] (state : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (chance : graph.actor? event = none) :
    ∃ action, executeSample state event = (state.config.step event ready action).map fun config =>
      { state with
        config
        activatedAt := refreshActivated config state.clock state.activatedAt } := by
  unfold executeSample
  rw [dite_eq_left ready]
  cases view : nodeView graph event with
  | sample payload law outputEq codeEq => exact ⟨_, rfl⟩
  | bind owner payload outputEq codeEq =>
      rw [nodeView_bind_actor outputEq codeEq] at chance
      cases chance
  | resolve owner payload binding checks outputEq codeEq =>
      rw [nodeView_resolve_actor outputEq codeEq] at chance
      cases chance

/-- **The public view after a completion** in which nobody fails: `next` is the state
after the event, whichever way it was completed. -/
theorem publicView_complete [DecidableEq Player] {state next : State graph}
    {event : graph.EventId} {ready : state.config.cut.Ready event} {action : graph.Action event}
    {value : (graph.outputLayout event).Value}
    (config : next.config = state.config.complete event ready action value)
    (clock : next.clock = state.clock)
    (activated : next.activatedAt = refreshActivated next.config state.clock state.activatedAt)
    (handle : Option (Handle graph))
    (accepted : next.accepted = handle.elim state.accepted fun handle =>
      Function.update state.accepted (.inr event) (some handle))
    (clean : next.config.defaulted = ∅) :
    next.publicView = state.publicView.complete event handle next.config.store := by
  classical
  have quiet : (EventGraph.completion graph event (state.config.actualDecision event action)
      value).defaultEvent = none := by
    have failed : next.config.defaults = state.config.defaults.record _ :=
      (congrArg EventGraph.Config.defaults config).trans (state.config.complete_defaults ..)
    cases who : (EventGraph.completion graph event (state.config.actualDecision event action)
      value).defaultEvent with
    | none => rfl
    | some who' =>
        have inside : who' ∈ next.config.defaulted := by
          rw [EventGraph.Config.defaulted, failed, who]
          simp [DefaultHistory.record, DefaultHistory.defaulted]
        rw [clean] at inside
        cases inside
  have observed : next.publicView.observation =
      (state.publicView.complete event handle next.config.store).observation := by
    refine EventPublicObservation.ext ?_ rfl ?_
    · change next.config.history.map _ = _
      rw [config, EventGraph.Config.complete_history, List.map_append]
      rfl
    · change next.config.defaults = _
      rw [config, EventGraph.Config.complete_defaults, quiet]
      rfl
  have times : next.publicView.activatedAt =
      (state.publicView.complete event handle next.config.store).activatedAt := by
    funext other
    change next.activatedAt other = _
    rw [activated]
    have same : PublicView.EventReady (graph := graph) { state.publicView with
        observation :=
          (state.publicView.complete event handle next.config.store).observation } other ↔
        next.config.cut.Ready other := by
      rw [← next.publicView_eventReady other]
      unfold PublicView.EventReady
      rw [observed]
    unfold refreshActivated PublicView.complete
    by_cases here : next.config.cut.Ready other
    · rw [dite_eq_left here]
      refine Eq.trans ?_ (ite_eq_left (same.mpr here)).symm
      cases graph.actor? other <;> rfl
    · rw [dite_eq_right here]
      exact (ite_eq_right fun opens => here (same.mp opens)).symm
  exact (PublicView.mk.injEq ..).mpr ⟨observed, accepted, clock, times⟩

/-- The public view of an initial state. -/
theorem initial_publicView [DecidableEq Player] (inputs : graph.Inputs) :
    (State.initial (graph := graph) inputs).publicView =
      PublicView.start (State.initial (graph := graph) inputs).config.store := by
  refine (PublicView.mk.injEq ..).mpr ⟨rfl, rfl, rfl, funext fun event => ?_⟩
  change refreshActivated (State.initial (graph := graph) inputs).config 0 (fun _ => none)
    event = _
  have same : PublicView.EventReady (graph := graph)
      (State.initial (graph := graph) inputs).publicView event ↔
        (State.initial (graph := graph) inputs).config.cut.Ready event :=
    (State.initial (graph := graph) inputs).publicView_eventReady event
  unfold refreshActivated
  by_cases here : (State.initial (graph := graph) inputs).config.cut.Ready event
  · rw [dite_eq_left here]
    refine Eq.trans ?_ (ite_eq_left (same.mpr here)).symm
    cases graph.actor? event <;> rfl
  · rw [dite_eq_right here]
    exact (ite_eq_right fun opens => here (same.mp opens)).symm

end State

end Vegas.EventGraphRuntime
