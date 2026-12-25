module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.EventPublicState
public import Vegas.Pending.PublicFailureEvidence

@[expose] public section

/-! # What the public sees of a completed event

Just after an event completes, the public view of the contract is a function of what the
public observes of the graph, the accepted handles and the clock
(`Vegas.EventGraphRuntime.State.Renewed.publicView`). The hidden value of a binding has no
influence. This stays so while the contract completes the events of players who have failed
(`Vegas.EventGraphRuntime.State.Renewed.drain`).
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

/-- The public view just after an event completes, or at the start: whatever is open has
been open since now. -/
def justOpened (observation : graph.PublicObservation) (accepted : AcceptedHandles graph)
    (clock : Nat) : PublicView graph where
  observation
  accepted
  clock
  activatedAt event :=
    if event ∉ observation.completionOrder ∧ ∀ predecessor ∈ graph.order.predecessors event,
        predecessor ∈ observation.completionOrder then
      (graph.actor? event).map fun _ => clock
    else none

/-- The accepted handles after an event completes with a handle, or without one. -/
def accept (view : PublicView graph) (event : graph.EventId) (handle : Option (Handle graph)) :
    AcceptedHandles graph :=
  handle.elim view.accepted fun handle =>
    Function.update view.accepted (.inr event) (some handle)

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

/-- Whatever is open has been open since now. -/
def Renewed (state : State graph) : Prop :=
  ∃ prior, state.activatedAt = refreshActivated state.config state.clock prior ∧
    ∀ event, state.config.cut.Ready event → prior event = none

/-- **The public view after a completion** depends on what the public observes then, on the
accepted handles and on the clock. -/
theorem Renewed.publicView {state : State graph} (renewed : state.Renewed) :
    state.publicView = .justOpened (graph.publicObserve state.config) state.accepted
      state.clock := by
  classical
  obtain ⟨prior, activated, new⟩ := renewed
  refine (PublicView.mk.injEq ..).mpr ⟨rfl, rfl, rfl, funext fun event => ?_⟩
  rw [activated]
  unfold refreshActivated
  by_cases ready : state.config.cut.Ready event
  · rw [dite_eq_left ready]
    refine Eq.trans ?_ (ite_eq_left ((state.publicView_eventReady event).mpr ready)).symm
    rw [new event ready]
    cases graph.actor? event <;> rfl
  · rw [dite_eq_right ready]
    exact (ite_eq_right (mt (state.publicView_eventReady event).mp ready)).symm

variable [DecidableEq Player]

/-- If one event is open at a time, then after a completion everything is new. -/
theorem renewed_of_step (alone : ∀ (config : graph.Config) {event other : graph.EventId},
      config.cut.Ready event → config.cut.Ready other → event = other)
    {before after : State graph} {inputs : graph.Inputs} (invariant : before.Invariant inputs)
    {event : graph.EventId} (ready : before.config.cut.Ready event) {action : graph.Action event}
    (member : after.config ∈ (before.config.step event ready action).support)
    (activated : after.activatedAt = refreshActivated after.config after.clock before.activatedAt) :
    after.Renewed := by
  refine ⟨_, activated, fun other opened => Option.not_isSome_iff_eq_none.mp fun earlier => ?_⟩
  obtain rfl := alone _ ((invariant.activated_iff other).mp earlier).1 ready
  refine opened.1 ?_
  rw [before.config.step_cut other ready action _ member]
  exact (EventOrder.Cut.mem_complete _ _ ready other).mpr (Or.inl rfl)

/-- Everything stays new while the events of failed players are completed. -/
theorem Renewed.drain (alone : ∀ (config : graph.Config) {event other : graph.EventId},
      config.cut.Ready event → config.cut.Ready other → event = other)
    {state : State graph} (renewed : state.Renewed) {inputs : graph.Inputs}
    (invariant : state.Invariant inputs) : state.drain.Renewed :=
  (drainFuel_induction (fun next => next.Renewed ∧ next.Invariant inputs)
    (fun before event eligible ⟨_, invariant⟩ => by
      obtain ⟨_, acting, _⟩ := eligible.owned
      refine ⟨renewed_of_step alone invariant eligible.1
        (before.completeFailure_step event eligible.1 acting) ?_,
        invariant.completeAutomatic event eligible⟩
      rw [show (before.completeAutomatic event eligible).clock = before.clock from
        (before.completeFailure_tables event eligible.1).2.2]
      exact before.completeFailure_activated event eligible.1 acting)
    _ state ⟨renewed, invariant⟩).1

end State

end Vegas.EventGraphRuntime
