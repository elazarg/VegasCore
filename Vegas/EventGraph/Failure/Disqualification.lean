module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Failure.PublicationDecision

@[expose] public section

/-! # Every disqualification ends in a failed publication

Suppose every binding of a graph is read by a later publication of the same
owner. A player is disqualified either by publishing a failure, or by omitting a
binding, which leaves the publication reading that binding still pending.
Once disqualified, the player is forced to withhold at every later publication.
So in every terminal configuration a disqualified player has a publication whose
output is a failure, whatever order the scheduler chose.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

variable (graph) in
/-- Every binding is read by a publication of the same owner. -/
def BindingsRevealed : Prop :=
  ∀ (event : graph.EventId) (owner : Player) (payload : L.Ty),
    graph.outputLayout event = .binding owner payload →
      ∃ reveal, graph.actor? reveal = some owner ∧
        (graph.outputLayout reveal).IsPublication ∧
        (.inr event : graph.Field) ∈ (graph.nodes reveal).readFields

namespace EventCode

variable {Field : Type} [DecidableEq Field] {layout : Field → EventField Player L}

omit [DecidableEq Player] in
/-- A disqualification comes from a failed publication or from a binding. -/
theorem disqualifies_cases {output : EventField Player L} (code : EventCode layout output)
    (action : code.Action) (value : output.Value) (causes : code.disqualifies action value) :
    (output.IsPublication ∧ EventField.FailedValue output value) ∨
      ∃ owner payload, output = .binding owner payload := by
  cases code with
  | bind owner payload => exact Or.inr ⟨owner, payload, rfl⟩
  | resolve owner payload binding checks => exact Or.inl ⟨trivial, causes⟩
  | sample => exact absurd causes (by simp [disqualifies])

omit [DecidableEq Player] in
/-- Failed publication outputs carry their disqualification flag regardless of the request. -/
theorem disqualifies_of_failed_publication {output : EventField Player L}
    (code : EventCode layout output) (publication : output.IsPublication)
    (action : code.Action) (value : output.Value) (failed : EventField.FailedValue _ value) :
    code.disqualifies action value := by
  cases code with
  | bind => exact publication.elim
  | sample => exact publication.elim
  | resolve => exact failed


end EventCode

variable (graph) in
/-- Each disqualified player has a completed failed publication or a pending publication. -/
def DisqualificationsAccounted (config : graph.Config) : Prop :=
  ∀ who ∈ config.disqualified,
    (∃ reveal ∈ config.cut.completed, graph.actor? reveal = some who ∧
      (graph.outputLayout reveal).IsPublication ∧
      ∃ value, config.outputs reveal = some value ∧ EventField.FailedValue _ value) ∨
    (∃ reveal ∉ config.cut.completed, graph.actor? reveal = some who ∧
      (graph.outputLayout reveal).IsPublication)

/-- The output of a step at a disqualified owner's publication is a failure. -/
theorem failed_of_disqualified_publication (config : graph.Config) (event : graph.EventId)
    (ready : config.cut.Ready event) (action : graph.Action event) {who : Player}
    (actor : graph.actor? event = some who) (inactive : who ∈ config.disqualified)
    (publication : (graph.outputLayout event).IsPublication)
    (value : (graph.outputLayout event).Value)
    (supported : value ∈ (((graph.nodes event).eval? (config.effectiveAction event action)
      config.store).get (EventCode.eval?_isSome_of_reads (graph.nodes event) _ config.store
        (fun _ read => config.read_available ready read))).support) :
    EventField.FailedValue _ value := by
  have owned : (graph.nodes event).actor = some who := actor
  have effective : config.effectiveAction event action =
      (graph.nodes event).failureAction who owned := by
    unfold Config.effectiveAction EventCode.effectiveAction
    split
    · next owner ownerEq =>
        obtain rfl : owner = who := Option.some.inj (ownerEq.symm.trans owned)
        rw [ite_eq_left inactive]
    · next noneEq => exact absurd (noneEq.symm.trans owned) (by simp)
  obtain ⟨failure, evaluated, causes⟩ := (graph.nodes event).failureAction_eval? who owned
    config.store (fun _ read => config.read_available ready read)
  have law : (graph.nodes event).eval? (config.effectiveAction event action) config.store =
      some (PMF.pure failure) := by rw [effective, evaluated]
  simp only [law, Option.get_some, PMF.support_pure, Set.mem_singleton_iff] at supported
  subst supported
  rcases (graph.nodes event).disqualifies_cases _ _ causes with ⟨_, failed⟩ | ⟨_, _, binding⟩
  · exact failed
  · rw [binding] at publication
    exact publication.elim

/-- **Disqualifications stay accounted.** -/
theorem DisqualificationsAccounted.step (revealed : graph.BindingsRevealed) {config : graph.Config}
    (accounted : graph.DisqualificationsAccounted config) (event : graph.EventId)
    (ready : config.cut.Ready event) (action : graph.Action event) (next : graph.Config)
    (member : next ∈ (config.step event ready action).support) :
    graph.DisqualificationsAccounted next := by
  rw [Config.step, PMF.support_map] at member
  obtain ⟨value, supported, rfl⟩ := member
  intro who disqualified
  have completedIff (other : graph.EventId) :
      other ∈ (config.complete event ready action value).cut.completed ↔
        other = event ∨ other ∈ config.cut.completed := by
    simp
  have keep (other : graph.EventId) (different : other ≠ event) :
      (config.complete event ready action value).outputs other = config.outputs other :=
    config.complete_output_of_ne event other ready action value different
  by_cases before : who ∈ config.disqualified
  · rcases accounted who before with ⟨reveal, done, actor, publication, failed⟩ |
      ⟨reveal, pending, actor, publication⟩
    · have different : reveal ≠ event := fun same => ready.1 (same ▸ done)
      exact Or.inl ⟨reveal, (completedIff reveal).mpr (Or.inr done), actor, publication,
        by rw [keep reveal different]; exact failed⟩
    · by_cases same : reveal = event
      · subst same
        exact Or.inl ⟨reveal, (completedIff reveal).mpr (Or.inl rfl), actor, publication, value,
          config.complete_output_same reveal ready action value,
          failed_of_disqualified_publication config reveal ready action actor before publication
            value supported⟩
      · exact Or.inr ⟨reveal, fun done => by
          rcases (completedIff reveal).mp done with hit | old
          · exact same hit
          · exact pending old, actor, publication⟩
  · -- A new disqualification at this event.
    have recorded : (EventGraph.completion graph event (config.actualDecision event action)
        value).newlyDisqualified = some who := by
      change who ∈
        (config.complete event ready action value).disqualifications.disqualified at disqualified
      rw [Config.complete_disqualifications] at disqualified
      cases found : (EventGraph.completion graph event (config.actualDecision event action)
          value).newlyDisqualified with
      | none =>
          rw [found, Disqualifications.disqualified_record_none] at disqualified
          exact absurd disqualified before
      | some other =>
          rw [found, Disqualifications.disqualified_record_some, Finset.mem_insert] at disqualified
          rcases disqualified with same | old
          · rw [same]
          · exact absurd old before
    simp only [EventGraph.completion, Option.bind_eq_some_iff] at recorded
    obtain ⟨chosen, _, eventDisqualified⟩ := recorded
    unfold EventCode.newlyDisqualified at eventDisqualified
    split at eventDisqualified
    · next causes =>
        have actorEq : graph.actor? event = some who := eventDisqualified
        rcases (graph.nodes event).disqualifies_cases chosen value causes with
          ⟨publication, failed⟩ | ⟨owner, payload, binding⟩
        · exact Or.inl ⟨event, (completedIff event).mpr (Or.inl rfl), actorEq, publication,
            value, config.complete_output_same event ready action value, failed⟩
        · obtain ⟨reveal, revealActor, publication, reads⟩ :=
            revealed event owner payload binding
          have ownerEq : owner = who := Option.some.inj
            (((graph.nodes event).actor_eq_of_binding binding).symm.trans actorEq)
          subst ownerEq
          have pending : reveal ∉ config.cut.completed := fun done =>
            ready.1 (config.cut.predecessor_closed done
              (graph.reads_available reveal (.inr event) reads))
          have different : reveal ≠ event := by
            intro same
            subst same
            rw [binding] at publication
            exact publication.elim
          exact Or.inr ⟨reveal, fun done => by
            rcases (completedIff reveal).mp done with hit | old
            · exact different hit
            · exact pending old, revealActor, publication⟩
    · exact absurd eventDisqualified (by simp)

theorem disqualificationsAccounted_of_reachable (revealed : graph.BindingsRevealed)
    {inputs : graph.Inputs} {config : graph.Config} (reach : Config.Reachable inputs config) :
    graph.DisqualificationsAccounted config := by
  induction reach with
  | initial =>
      intro who disqualified
      exact absurd disqualified (by
        simp [Config.disqualified, Config.disqualifications, Config.initial,
          EventCompletion.disqualifications,
          Disqualifications.disqualified])
  | step _ event ready action next member ih =>
      exact ih.step revealed event ready action next member

/-- **Every disqualification ends in a failed publication.** In a reachable terminal
configuration of a graph whose bindings are all revealed, a disqualified player
has a publication whose output is a failure. -/
theorem failed_publication_of_disqualified (revealed : graph.BindingsRevealed)
    {inputs : graph.Inputs} {config : graph.Config} (reach : Config.Reachable inputs config)
    (terminal : config.cut.Terminal) {who : Player} (disqualified : who ∈ config.disqualified) :
    ∃ reveal, graph.actor? reveal = some who ∧ (graph.outputLayout reveal).IsPublication ∧
      ∃ value, config.outputs reveal = some value ∧ EventField.FailedValue _ value := by
  rcases disqualificationsAccounted_of_reachable revealed reach who disqualified with
    ⟨reveal, _, actor, publication, failed⟩ | ⟨reveal, pending, _, _⟩
  · exact ⟨reveal, actor, publication, failed⟩
  · exact absurd (terminal ▸ Finset.mem_univ reveal) pending

namespace Config

/-- Every failed completed publication disqualifies its owner along an actual graph path. -/
theorem Reachable.disqualified_of_failed_publication
    {inputs : graph.Inputs} {config : graph.Config} (reach : config.Reachable inputs)
    (event : graph.EventId) (owner : Player) (actor : graph.actor? event = some owner)
    (publication : (graph.outputLayout event).IsPublication)
    (failed : ∃ value, config.outputs event = some value ∧ EventField.FailedValue _ value) :
    owner ∈ config.disqualified := by
  induction reach with
  | initial =>
      obtain ⟨value, stored, _⟩ := failed
      cases stored
  | @step before prior completed ready action after supported ih =>
      obtain ⟨value, _evaluated, rfl⟩ := PMF.support_map .. ▸ supported
      by_cases same : completed = event
      · subst completed
        by_cases inactive : owner ∈ before.disqualified
        · exact before.disqualified_step event ready action _
            supported inactive
        · have decision := before.actualDecision_of_active event owner actor inactive action
          obtain ⟨stored, storedEq, failure⟩ := failed
          have values : value = stored := Option.some.inj
            ((before.complete_output_same event ready action value).symm.trans storedEq)
          subst stored
          have causes := (graph.nodes event).disqualifies_of_failed_publication
            publication action value failure
          change owner ∈ (before.complete event ready action value).disqualifications.disqualified
          rw [Config.complete_disqualifications, decision]
          have recorded : (graph.nodes event).newlyDisqualified action value = some owner := by
            simp only [EventCode.newlyDisqualified, causes, ite_true]
            exact actor
          change owner ∈ (before.disqualifications.record
            ((graph.nodes event).newlyDisqualified action value)).disqualified
          rw [recorded, Disqualifications.disqualified_record_some]
          exact Finset.mem_insert_self _ _
      · have oldOutput : (before.complete completed ready action value).outputs event =
            before.outputs event := before.complete_output_of_ne completed event ready action
              value (Ne.symm same)
        have oldFailed : ∃ value, before.outputs event = some value ∧
            EventField.FailedValue _ value := by
          simpa only [oldOutput] using failed
        exact before.disqualified_step completed ready action _
          supported (ih oldFailed)

omit [DecidableEq Player] in
/-- A failed typed publication read is a failed output in the original layout. -/
theorem failed_output_of_publication_read (config : graph.Config) (event : graph.EventId)
    (payload : L.Ty) (outputEq : graph.outputLayout event = .publication payload)
    (failed : (⟨.inr event, outputEq⟩ : FieldRef graph.layout (.publication payload)).get?
      config.store = some .failure) :
    ∃ value, config.outputs event = some value ∧ EventField.FailedValue _ value := by
  have castFailure {kind : EventField Player L} (equal : kind = .publication payload)
      (value : Option kind.Value)
      (failure : cast (congrArg (fun kind => Option kind.Value) equal) value = some .failure) :
      ∃ output, value = some output ∧ EventField.FailedValue kind output := by
    cases equal
    exact ⟨.failure, failure, rfl⟩
  exact castFailure outputEq (config.outputs event) failed

end Config

end Vegas.EventGraph
