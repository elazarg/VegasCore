module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Information.CompletionObservation
public import Vegas.EventGraph.Information.ObservationStep
public import Vegas.Ledger.Response.SilentAction
public import Vegas.Ledger.Outcome.EffectiveOpening
public import Vegas.Ledger.View.ShownAction

@[expose] public section

/-! # The program shows what the ledger shows

On the ledger, another player sees whether a commitment was sent and which value was opened. In the
program, it sees the result of the step. `Vegas.shownAction_eq_of_step_observation_eq` says that
the program reveals no less, as long as nobody opens a value that will then be rejected. A rejected
opening shows its value on the ledger, but in the program it looks like a refusal to open.
-/

noncomputable section

namespace Vegas

open EventGraph Ledger GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- If the event is a reveal and the action opens the value, then the opening is accepted. -/
def AcceptedAction (config : graph.Config) (event : graph.EventId) (action : graph.Action event) :
    Prop :=
  match nodeView graph event with
  | .resolve _ _ _ _ outputEq _ =>
      (cast (congrArg EventField.Action outputEq) action : Bool) = true →
        openingAccepted event config.store = true
  | _ => True

section Reveal

variable {event : graph.EventId} {owner : Player} {payload : L.Ty}
  {binding : FieldRef graph.layout (.binding owner payload)}
  {checks : List (GuardCheck graph.layout payload)}
  {outputEq : graph.outputLayout event = .publication payload}
  {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
    .resolve owner payload binding checks}

omit [DecidableEq Player] in
/-- An accepted opening publishes the committed value. -/
private theorem openingAccepted_value
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (config : graph.Config) (accepted : openingAccepted event config.store = true) :
    ∃ value, binding.get? config.store = some (.success value) ∧
      EventCode.resolveOutput? binding checks true config.store = some (.success value) := by
  obtain ⟨value, resolved⟩ : ∃ value,
      EventCode.resolveOutput? binding checks true config.store = some (.success value) := by
    simp only [openingAccepted, node] at accepted
    split at accepted
    · exact ⟨_, by assumption⟩
    · cases accepted
  refine ⟨value, ?_, resolved⟩
  cases stored : binding.get? config.store with
  | none => simp [EventCode.resolveOutput?, stored] at resolved
  | some bound =>
    cases guards : GuardCheck.allAccepted? checks config.store bound with
    | none => simp [EventCode.resolveOutput?, stored, guards] at resolved
    | some admitted =>
      cases admitted with
      | false => simp [EventCode.resolveOutput?, stored, guards] at resolved
      | true =>
        have equal : bound = .success value := by
          simpa [EventCode.resolveOutput?, stored, guards] using resolved
        exact congrArg some equal

/-- What a reveal shows on the ledger can be read from its result in the program. -/
private theorem shownAction_of_reveal_step
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    {config next : graph.Config} (ready : config.cut.Ready event)
    (active : owner ∉ config.disqualified) {action : graph.Action event}
    (accepted : AcceptedAction config event action)
    (moved : next ∈ (config.step event ready action).support) :
    shownAction config.store event action = (next.outputs event).bind fun value =>
      match (cast (congrArg EventField.Value outputEq) value : PublicationResult (L.Val payload))
      with
      | .success value => some (some ⟨payload, value⟩)
      | .failure => none := by
  simp only [AcceptedAction, node] at accepted
  obtain ⟨opens, rfl⟩ : ∃ opens : Bool,
      action = cast (congrArg EventField.Action outputEq.symm) opens :=
    ⟨cast (congrArg EventField.Action outputEq) action, by simp⟩
  have output (result : PublicationResult (L.Val payload))
      (resolved : EventCode.resolveOutput? binding checks opens config.store = some result) :
      next.outputs event = some (cast (congrArg EventField.Value outputEq.symm) result) := by
    have evaluates : (EventCode.resolve owner payload binding checks).eval?
        ((EventCode.resolve owner payload binding checks).effectiveAction config.disqualified opens)
          config.store = some (PMF.pure result) := by
      simp only [EventCode.effectiveAction, EventCode.actor, ite_eq_right active,
        EventCode.resolve_eval?, resolved, Option.map_some]
    rw [config.step_eq_map_of_code event ready outputEq _ codeEq opens _ evaluates, PMF.pure_map,
      PMF.mem_support_pure_iff] at moved
    exact moved ▸ Config.complete_output_same ..
  cases opens with
  | false =>
      have available : ∀ field ∈ insert binding.field (GuardCheck.listReadFields checks),
          (config.store field).isSome = true := by
        have footprint := EventCode.readFields_cast outputEq (graph.nodes event)
        rw [codeEq] at footprint
        intro field member
        apply config.read_available ready
        rw [← footprint]
        exact member
      rw [output .failure (EventCode.resolveOutput?_false_eq_failure _ _ _ available),
        shownAction_withhold node]
      simp
  | true =>
      obtain ⟨value, stored, resolved⟩ := openingAccepted_value node config (accepted (by simp))
      rw [output (.success value) resolved, shownAction_open node stored]
      simp

omit [DecidableEq Player] in
/-- An accepted opening has a value to open. -/
theorem AcceptedAction.effective {config : graph.Config} {event : graph.EventId}
    {action : graph.Action event} (accepted : AcceptedAction config event action) :
    EffectiveAction config event action := by
  unfold EffectiveAction
  cases node : nodeView graph event with
  | sample => trivial
  | bind => trivial
  | resolve owner payload binding checks outputEq codeEq =>
      simp only [AcceptedAction, node] at accepted
      intro opens
      obtain ⟨value, stored, _⟩ := openingAccepted_value node config (accepted opens)
      exact ⟨value, stored⟩

end Reveal

/-- In the program, a commitment shows only whether there is one. -/
private theorem disqualifications_of_commitment_step {event : graph.EventId} {owner : Player}
    {payload : L.Ty} (outputEq : graph.outputLayout event = .binding owner payload)
    {config next : graph.Config} (ready : config.cut.Ready event)
    (active : owner ∉ config.disqualified) (choice : Option (PublicationResult (L.Val payload)))
    (moved : next ∈ (config.step event ready
      (cast (congrArg EventField.Action outputEq.symm) choice)).support) :
    next.disqualifications = config.disqualifications.record
      (if choice.isSome then none else some owner) := by
  have codeEq := EventCode.cast_eq_bind (graph.nodes event) outputEq
  rw [Config.step, PMF.support_map] at moved
  obtain ⟨value, _, rfl⟩ := moved
  obtain ⟨result, rfl⟩ : ∃ result : PublicationResult (L.Val payload),
      value = cast (congrArg EventField.Value outputEq.symm) result :=
    ⟨cast (congrArg EventField.Value outputEq) value, by simp⟩
  rw [Config.complete_disqualifications]
  cases choice with
  | none =>
      rw [config.completion_bind_none_newlyDisqualified event owner payload outputEq codeEq,
        ite_eq_right active]
      rfl
  | some choice =>
      rw [config.completion_bind_some_newlyDisqualified event owner payload outputEq codeEq]
      rfl

/-- **The program shows what the ledger shows.** If a player sees the same after two steps of
another player in the program, then the two actions show it the same on the ledger. -/
theorem shownAction_eq_of_step_observation_eq {who owner : Player} (other : owner ≠ who)
    {event : graph.EventId} (owned : graph.actor? event = some owner)
    {left right leftNext rightNext : graph.Config}
    (leftReady : left.cut.Ready event) (rightReady : right.cut.Ready event)
    (leftActive : owner ∉ left.disqualified) (rightActive : owner ∉ right.disqualified)
    {leftAction rightAction : graph.Action event}
    (leftAccepted : AcceptedAction left event leftAction)
    (rightAccepted : AcceptedAction right event rightAction)
    (leftMoved : leftNext ∈ (left.step event leftReady leftAction).support)
    (rightMoved : rightNext ∈ (right.step event rightReady rightAction).support)
    (same : graph.playerObserve who leftNext = graph.playerObserve who rightNext) :
    shownAction left.store event leftAction = shownAction right.store event rightAction := by
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      rw [nodeView_sample_actor outputEq codeEq] at owned
      cases owned
  | bind actor payload outputEq codeEq =>
      obtain rfl := Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      obtain ⟨leftChoice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
          leftAction = cast (congrArg EventField.Action outputEq.symm) choice :=
        ⟨cast (congrArg EventField.Action outputEq) leftAction, by simp⟩
      obtain ⟨rightChoice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
          rightAction = cast (congrArg EventField.Action outputEq.symm) choice :=
        ⟨cast (congrArg EventField.Action outputEq) rightAction, by simp⟩
      have newest := congrArg
        (fun view : graph.PlayerObservation who => view.disqualifications.events.head?) same
      change leftNext.disqualifications.events.head? =
        rightNext.disqualifications.events.head? at newest
      rw [disqualifications_of_commitment_step outputEq leftReady leftActive leftChoice leftMoved,
        disqualifications_of_commitment_step outputEq rightReady rightActive rightChoice rightMoved]
        at newest
      rw [shownAction_bind node, shownAction_bind node]
      cases leftChoice <;> cases rightChoice <;> simp_all [Disqualifications.record]
  | resolve actor payload binding checks outputEq codeEq =>
      obtain rfl := Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      have visible : graph.fieldVisibleTo who (.inr event) := by
        change (graph.outputLayout event).VisibleTo who
        rw [outputEq]
        trivial
      have outputs : leftNext.outputs event = rightNext.outputs event :=
        graph.store_eq_of_playerObserve_eq who leftNext rightNext same (.inr event) visible
      rw [shownAction_of_reveal_step node leftReady leftActive leftAccepted leftMoved,
        shownAction_of_reveal_step node rightReady rightActive rightAccepted rightMoved, outputs]

end Vegas
