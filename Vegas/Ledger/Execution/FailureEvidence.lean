module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.AutomaticInvariant
public import Vegas.Ledger.Execution.Application
public import Interaction.Invariant.History
public import Vegas.Ledger.Contract.PublicState

@[expose] public section

/-! # Public failure and receipt provenance along ledger completion traces

One inclusion or environment command may complete an event and drain further
automatic events. Each elementary footprint preserves prior public failures
and accepted-handle provenance, and the same facts hold along the finite trace.
Disqualification membership is derived from the authoritative graph history.
-/

noncomputable section

namespace Vegas.Ledger

section

/-! ## Public evidence of an omitted required binding

Completion without an accepted handle is visible in the application state.
This detector needs no inference from absent partial traffic records. An
accepted opaque handle does not trigger it, even if its hidden meaning is
unusable. Once present, the evidence survives arbitrary ledger continuations.

Using this evidence as a sanction additionally requires a backend guarantee
that a timely permitted submission is included before expiry. The detector
alone does not attribute censorship or prove that an earlier silent response
will miss the eventual deadline.
-/

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type}
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

def PublicView.missedBinding (view : PublicView graph) (event : graph.EventId) : Bool :=
  match graph.outputLayout event with
  | .binding _ _ => decide (event ∈ view.observation.completionOrder) &&
      (view.accepted (.inr event)).isNone
  | .publicData _ | .privateInput _ _ | .publication _ => false

theorem State.publicView_missedBinding (state : State graph) (event : graph.EventId)
    (owner : Player) (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload) :
    state.publicView.missedBinding event = true ↔
      event ∈ state.config.cut.completed ∧ state.accepted (.inr event) = none := by
  simp only [PublicView.missedBinding, binding, Bool.and_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨completed, absent⟩
    exact ⟨(state.config.history_exact event).mp completed, absent⟩
  · rintro ⟨completed, absent⟩
    exact ⟨(state.config.history_exact event).mpr completed, absent⟩

theorem PublicView.missedBinding_of_accepted (view : PublicView graph)
    (event : graph.EventId) (candidate : Handle graph)
    (accepted : view.accepted (.inr event) = some candidate) :
    view.missedBinding event = false := by
  unfold missedBinding
  cases graph.outputLayout event <;> simp only [accepted, Option.isNone_some, Bool.and_false]

end

section

open EventGraph Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- Either the configuration, accepted handles and ready times are
unchanged, or one ready event completes, ready times are refreshed around
it, and accepted handles change at most at its output. -/
def CompletionStep (before after : State graph) : Prop :=
  (after.config = before.config ∧ after.accepted = before.accepted ∧
      after.readySince = before.readySince) ∨
    ∃ event, ∃ (ready : before.config.cut.Ready event) (action : graph.Action event),
      after.config ∈ (before.config.step event ready action).support ∧
      after.readySince = State.refreshReady after.config before.clock before.readySince ∧
      ∀ field, after.accepted field ≠ before.accepted field →
        before.accepted field = none ∧ field = .inr event

/-- An accepted commitment fills a vacant output field. -/
theorem handle_commitment_vacant (state next : State graph) (id : MessageId Player)
    (event : graph.EventId) (candidate : Handle graph)
    (accepted : handle deadlines state ⟨id, .commitment event candidate⟩ = some next) :
    state.accepted (.inr event) = none := by
  obtain ⟨_active, _ready, _meets, _owner, _payload, _outputEq, _codeEq, _view, _sender,
    _handleOwner, vacant, _unused, _nextEq⟩ :=
    (handle_commitment_iff deadlines state next id event candidate).mp accepted
  exact vacant

theorem completionStep_handle (state next : State graph)
    (message : Message Player (Packet graph))
    (accepted : handle deadlines state message = some next) : CompletionStep state next := by
  obtain ⟨event, named, ready, action, member⟩ :=
    handle_config_mem_step deadlines state next message accepted
  refine Or.inr ⟨event, ready, action, member,
    (handle_clock_readySince deadlines state next message accepted).2, ?_⟩
  intro field changed
  rcases message with ⟨id, packet⟩
  cases packet with
  | malformed raw => simp [handle] at accepted
  | commitment actual candidate =>
      have actualEq : actual = event := Option.some.inj named
      subst actualEq
      have tables := (handle_commitment_tables deadlines state next id actual candidate
        accepted).2.1
      by_cases other : field = .inr actual
      · subst other
        exact ⟨handle_commitment_vacant deadlines state next id actual candidate accepted, rfl⟩
      · exact (changed (by rw [tables, Function.update_of_ne other])).elim
  | opening actual candidate raw =>
      have tables := (handle_resolution_tables deadlines state next _ (by intros; simp)
        accepted).1
      exact (changed (by rw [tables])).elim

theorem completionStep_environmentStep (state next : State graph)
    (command : EnvironmentCommand graph)
    (member : next ∈ (environmentStep deadlines state command).support) :
    CompletionStep state next := by
  have accepted := (environmentStep_tables deadlines state next command member).1
  have unchanged : ∀ field, next.accepted field ≠ state.accepted field → False :=
    fun field changed => changed (by rw [accepted])
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff] at member
      subst next
      exact Or.inl ⟨rfl, rfl, rfl⟩
  | executeSample event =>
      rcases (environmentStep_executeSample_config_readySince deadlines state next event member).2
        with ⟨configEq, readySinceEq⟩ | ⟨ready, action, stepped, readySinceEq⟩
      · exact Or.inl ⟨configEq, accepted, readySinceEq⟩
      · exact Or.inr ⟨event, ready, action, stepped, readySinceEq,
          fun field changed => (unchanged field changed).elim⟩
  | expire event =>
      rcases (environmentStep_expire_config_readySince deadlines state next event member).2
        with ⟨configEq, readySinceEq⟩ | ⟨ready, action, stepped, readySinceEq⟩
      · exact Or.inl ⟨configEq, accepted, readySinceEq⟩
      · exact Or.inr ⟨event, ready, action, stepped, readySinceEq,
          fun field changed => (unchanged field changed).elim⟩

/-- Every ledger completion step preserves all previously completed events. -/
theorem CompletionStep.completed_mono {before after : State graph}
    (step : CompletionStep before after) :
    before.config.cut.completed ⊆ after.config.cut.completed := by
  rcases step with ⟨same, _accepted, _activated⟩ |
    ⟨event, ready, action, supported, _activated, _accepted⟩
  · rw [same]
  · intro query completed
    rw [before.config.step_cut event ready action _ supported, EventOrder.Cut.mem_complete]
    exact Or.inr completed

namespace State

/-- Inspect a public publication result, without reading hidden binding values. -/
def publicationFailed (state : State graph) (event : graph.EventId) : Bool :=
  match nodeView graph event with
  | .resolve _owner _payload _binding _checks outputEq _ =>
      match state.config.outputs event with
      | none => false
      | some result =>
          match cast (congrArg EventField.Value outputEq) result with
          | .failure => true
          | .success _ => false
  | .bind .. | .sample .. => false

/-- Public failure means a completed binding lacking an accepted handle or a
failed public resolution. Hidden binding values are irrelevant. -/
def PublicFailure (state : State graph) (event : graph.EventId) : Prop :=
  state.publicView.missedBinding event = true ∨
    State.publicationFailed state event = true

/-- Accepted event handles belong only to completed events. -/
def ReceiptsComplete (state : State graph) : Prop :=
  ∀ event candidate, state.accepted (.inr event) = some candidate →
    event ∈ state.config.cut.completed

theorem ReceiptsComplete.initial (inputs : graph.Inputs) :
    (State.initial inputs).ReceiptsComplete := by
  intro event candidate accepted
  obtain ⟨input, _, _, impossible, _, _⟩ := initial_accepted_eq_some inputs _ candidate accepted
  cases impossible

/-- Completion footprints preserve the public receipt's completed-event provenance. -/
theorem ReceiptsComplete.step {before after : State graph}
    (valid : before.ReceiptsComplete) (step : CompletionStep before after) :
    after.ReceiptsComplete := by
  classical
  rcases step with ⟨same, acceptedEq, _⟩ | ⟨event, ready, action, member, _, acceptedOnly⟩
  · intro query candidate accepted
    rw [acceptedEq] at accepted
    rw [same]
    exact valid query candidate accepted
  · intro query candidate accepted
    rw [before.config.step_cut event ready action after.config member,
      EventOrder.Cut.mem_complete]
    by_cases same : after.accepted (.inr query) = before.accepted (.inr query)
    · exact Or.inr (valid query candidate (same ▸ accepted))
    · obtain ⟨_, named⟩ := acceptedOnly (.inr query) same
      exact Or.inl (Sum.inr.inj named)

omit [DecidableEq Player] in
theorem ReceiptsComplete.vacant {state : State graph} (valid : state.ReceiptsComplete)
    {event : graph.EventId} (unfinished : event ∉ state.config.cut.completed) :
    state.accepted (.inr event) = none := by
  cases accepted : state.accepted (.inr event) with
  | none => rfl
  | some candidate => exact (unfinished (valid event candidate accepted)).elim

omit [DecidableEq Player] in
theorem PublicFailure.completed {state : State graph} {event : graph.EventId}
    (failed : state.PublicFailure event) : event ∈ state.config.cut.completed := by
  rcases failed with missed | publication
  · cases kind : graph.outputLayout event with
    | binding owner payload =>
        exact ((state.publicView_missedBinding event owner payload kind).mp missed).1
    | publicData payload | privateInput owner payload | publication payload =>
        simp only [PublicView.missedBinding, kind, Bool.false_eq_true] at missed
  · cases output : state.config.outputs event with
    | some value => exact (state.config.output_available event).mp (by rw [output]; rfl)
    | none =>
        unfold State.publicationFailed at publication
        cases view : nodeView graph event <;>
          simp only [view, output, Bool.false_eq_true] at publication

omit [DecidableEq Player] in
theorem PublicFailure.congr {before after : State graph} (event : graph.EventId)
    (completed : event ∈ after.config.cut.completed ↔ event ∈ before.config.cut.completed)
    (output : after.config.outputs event = before.config.outputs event)
    (accepted : after.accepted (.inr event) = before.accepted (.inr event)) :
    after.PublicFailure event ↔ before.PublicFailure event := by
  unfold PublicFailure
  have omitted : after.publicView.missedBinding event = true ↔
      before.publicView.missedBinding event = true := by
    cases kind : graph.outputLayout event with
    | binding owner payload =>
        rw [after.publicView_missedBinding event owner payload kind,
          before.publicView_missedBinding event owner payload kind, completed, accepted]
    | publicData payload | privateInput owner payload | publication payload =>
        simp only [PublicView.missedBinding, kind]
  have publication : State.publicationFailed after event =
      State.publicationFailed before event := by
    unfold State.publicationFailed
    cases nodeView graph event <;> simp only [output]
  rw [omitted, publication]

/-- Every publicly failed event is already complete, so future completions at
other events preserve its exact failure verdict. -/
theorem PublicFailure.of_step_of_ne {before after : State graph}
    {event : graph.EventId} {ready : before.config.cut.Ready event}
    {action : graph.Action event} (member : after.config ∈
      (before.config.step event ready action).support)
    (acceptedOnly : ∀ field, after.accepted field ≠ before.accepted field →
      field = .inr event) {query : graph.EventId} (different : query ≠ event) :
    after.PublicFailure query ↔ before.PublicFailure query := by
  apply PublicFailure.congr query
  · rw [before.config.step_cut event ready action after.config member,
      EventOrder.Cut.mem_complete]
    simp only [different, false_or]
  · rw [EventGraph.Config.step, PMF.support_map] at member
    obtain ⟨value, _, same⟩ := member
    rw [← same, EventGraph.Config.complete_output_of_ne _ _ _ _ _ _ different]
  · by_contra changed
    exact different (Sum.inr.inj (acceptedOnly _ changed))

theorem completed_event_eq_of_step {before after : State graph} {event : graph.EventId}
    {ready : before.config.cut.Ready event} {action : graph.Action event}
    (member : after.config ∈ (before.config.step event ready action).support)
    {query : graph.EventId} (unfinished : query ∉ before.config.cut.completed)
    (completed : query ∈ after.config.cut.completed) : query = event := by
  rw [before.config.step_cut event ready action after.config member,
    EventOrder.Cut.mem_complete] at completed
  exact completed.resolve_right unfinished

/-- A failure completion refreshes activation metadata around its actual graph step. -/
theorem completeFailure_readySince (state : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) {owner : Player}
    (acting : graph.actor? event = some owner) :
    (state.completeFailure event ready).readySince =
      refreshReady (state.completeFailure event ready).config
        state.clock state.readySince := by
  cases view : nodeView graph event with
  | bind actor payload outputEq codeEq => simp only [completeFailure, view, complete]
  | resolve actor payload binding checks outputEq codeEq =>
      simp only [completeFailure, view, complete]
  | sample payload law outputEq codeEq =>
      have ownerless : graph.actor? event = none :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      rw [ownerless] at acting
      cases acting

theorem completeFailure_completionStep (onLedger : State graph) (event : graph.EventId)
    (ready : onLedger.config.cut.Ready event) {owner : Player}
    (acting : graph.actor? event = some owner) :
    CompletionStep onLedger (onLedger.completeFailure event ready) := by
  refine Or.inr ⟨event, ready, _, onLedger.completeFailure_step event ready acting,
    onLedger.completeFailure_readySince event ready acting, ?_⟩
  intro field changed
  exact (changed (congrFun (onLedger.completeFailure_tables event ready).1 field)).elim

theorem completeFailure_publicFailure (onLedger : State graph)
    (valid : onLedger.ReceiptsComplete) (event : graph.EventId)
    (ready : onLedger.config.cut.Ready event) {owner : Player}
    (acting : graph.actor? event = some owner) :
    (onLedger.completeFailure event ready).PublicFailure event := by
  cases view : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have notOwned : graph.actor? event = none :=
        (EventCode.actor_cast outputEq (graph.nodes event)).symm.trans
          (congrArg EventCode.actor codeEq)
      rw [notOwned] at acting
      cases acting
  | bind actor payload outputEq codeEq =>
      left
      simp only [State.completeFailure, view]
      apply (State.publicView_missedBinding _ event actor payload outputEq).mpr
      constructor
      · change event ∈ insert event onLedger.config.cut.completed
        exact Finset.mem_insert_self _ _
      · exact valid.vacant ready.1
  | resolve actor payload binding checks outputEq codeEq =>
      right
      simp [State.publicationFailed, State.completeFailure, view, State.complete]

end State

/-- A completion step retains the exact failure verdict of every event that
was already completed. No record or initialization assumption is required. -/
theorem CompletionStep.publicFailure_iff_of_completed {before after : State graph}
    (step : CompletionStep before after) {event : graph.EventId}
    (completed : event ∈ before.config.cut.completed) :
    after.PublicFailure event ↔ before.PublicFailure event := by
  rcases step with ⟨same, acceptedEq, _⟩ |
    ⟨changed, ready, action, supported, _, acceptedOnly⟩
  · exact State.PublicFailure.congr event (by rw [same]) (by rw [same])
      (congrFun acceptedEq _)
  · exact State.PublicFailure.of_step_of_ne supported
      (fun field different => (acceptedOnly field different).2)
      (fun same => ready.1 (same ▸ completed))

/-- Finite completion traces preserve every already completed event. -/
theorem CompletionStep.completed_mono_path {before after : State graph}
    (path : Relation.ReflTransGen CompletionStep before after) :
    before.config.cut.completed ⊆ after.config.cut.completed := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact Finset.Subset.refl _
  | @head before middle moved _ ih => exact moved.completed_mono.trans ih

/-- An elementary ledger footprint cannot restore a disqualified player. -/
theorem CompletionStep.disqualified_mono {before after : State graph}
    (moved : CompletionStep before after) :
    before.config.disqualified ⊆ after.config.disqualified := by
  rcases moved with ⟨same, _⟩ | ⟨event, ready, action, supported, _⟩
  · rw [same]
  · exact before.config.disqualified_step event ready action after.config supported

/-- A finite ledger completion trace cannot restore a disqualified player. -/
theorem CompletionStep.disqualified_mono_path {before after : State graph}
    (path : Relation.ReflTransGen CompletionStep before after) :
    before.config.disqualified ⊆ after.config.disqualified := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact Finset.Subset.refl _
  | @head before middle moved _ ih => exact moved.disqualified_mono.trans ih

/-- A completion trace retains the exact failure verdict of every prior completed event. -/
theorem CompletionStep.publicFailure_iff_of_completed_path {before after : State graph}
    (path : Relation.ReflTransGen CompletionStep before after) {event : graph.EventId}
    (completed : event ∈ before.config.cut.completed) :
    after.PublicFailure event ↔ before.PublicFailure event := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head before middle moved _ ih =>
      exact (ih (moved.completed_mono completed)).trans
        (moved.publicFailure_iff_of_completed completed)

/-- Public failure evidence persists along every finite completion trace. -/
theorem State.PublicFailure.of_completionPath {before after : State graph}
    (path : Relation.ReflTransGen CompletionStep before after) {event : graph.EventId}
    (failed : before.PublicFailure event) : after.PublicFailure event :=
  (CompletionStep.publicFailure_iff_of_completed_path path failed.completed).mpr failed

/-- The ledger automatic routine is a finite trace of elementary completion footprints. -/
theorem State.drain_completionPath (state : State graph) :
    Relation.ReflTransGen CompletionStep state state.drain := by
  apply Relation.ReflTransGen.lift (fun current : State graph => current) _
    state state.drain state.drain_trace
  intro before after moved
  obtain ⟨event, eligible, rfl⟩ := moved
  obtain ⟨owner, acting, _inactive⟩ := eligible.owned
  exact State.completeFailure_completionStep before event eligible.1 acting

/-- Every application operation has a finite ledger completion footprint. -/
theorem reactiveApplication_completionPath :
    (reactiveApplication deadlines leaks).StepRelation
      (Relation.ReflTransGen CompletionStep) where
  refl := fun _ => .refl
  submit := by
    intro state who submission
    have publicEq := reactiveApplication_submit_publicView deadlines leaks state who submission
    apply Relation.ReflTransGen.single
    refine Or.inl ⟨?_, congrArg PublicView.accepted publicEq,
      congrArg PublicView.readySince publicEq⟩
    change (submitStep (submission.prepared.register state who) who _).config = _
    rw [submitStep_config, (submission.prepared.register_facts who state).1]
  handle := by
    intro state message next accepted
    obtain ⟨onLedger, handled, rfl⟩ := reactiveHandle_packet accepted
    exact (Relation.ReflTransGen.single
      (completionStep_handle deadlines state onLedger _ handled)).trans
      onLedger.drain_completionPath
  environment := by
    intro state command next reached
    change next ∈ ((environmentStep deadlines state command).map State.drain).support at reached
    obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ reached
    exact (Relation.ReflTransGen.single
      (completionStep_environmentStep deadlines state onLedger command moved)).trans
        onLedger.drain_completionPath

/-- Every builder command has a finite ledger completion footprint. -/
theorem completionPath_reactive_environmentStep
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) :
    Relation.ReflTransGen CompletionStep execution.application next.application :=
  (reactiveApplication_completionPath deadlines leaks).environmentStep execution
    next command reached

end

end Vegas.Ledger
