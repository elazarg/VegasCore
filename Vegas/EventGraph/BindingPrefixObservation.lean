module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.CanonicalPrefix
public import Vegas.EventGraph.ResolutionProvenance
public import Vegas.EventGraph.PrefixRestriction
public import Vegas.EventGraph.Recall
public import Vegas.EventGraph.PrefixReplay

@[expose] public section

/-! # Binding observations across partially completed private runs

Source-prefix observations agree when a binding decision has the same earlier
own records along paths from a common rank-prefix boundary. Foreign private
completions may differ in values and order. Visible stores and public defaults
are derived from the paths and retained information barriers.
-/

noncomputable section

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- Earlier own completion records determine the prefix action history. -/
theorem prefixOwnActions_eq_of_records
    (who : Player) (event : graph.EventId) (left right : graph.Config)
    (records : ∀ prior : graph.EventId, prior.val < event.val →
      graph.actor? prior = some who → completionOf left prior = completionOf right prior) :
    (graph.prefixObservation who event (graph.playerObserve who left)).ownActions =
      (graph.prefixObservation who event (graph.playerObserve who right)).ownActions := by
  change ((graph.normalizeObservation who (graph.playerObserve who left)).ownActions.filter
      (fun completion => completion.event.val < event.val)) =
    ((graph.normalizeObservation who (graph.playerObserve who right)).ownActions.filter
      (fun completion => completion.event.val < event.val))
  rw [normalizeObservation_playerObserve, normalizeObservation_playerObserve]
  simp only [List.filter_filterMap]
  congr 1
  funext prior
  by_cases earlier : prior.val < event.val
  · by_cases owned : graph.actor? prior = some who
    · rw [records prior earlier owned]
    · have absent (config : graph.Config) :
          ((completionOf config prior).filter (fun completion =>
            graph.actor? completion.event = some who ∧ completion.decision.isSome)).filter
            (fun completion => completion.event.val < event.val) = none := by
        apply Option.filter_eq_none_iff.mpr
        intro completion found
        have tagged := completionOf_filter_tagged config _ prior completion found
        obtain ⟨_, chosen⟩ := Option.filter_eq_some_iff.mp found
        apply (owned _).elim
        simpa only [tagged] using (of_decide_eq_true chosen).1
      rw [absent left, absent right]
  · have absent (config : graph.Config) :
        ((completionOf config prior).filter (fun completion =>
          graph.actor? completion.event = some who ∧ completion.decision.isSome)).filter
          (fun completion => completion.event.val < event.val) = none := by
      apply Option.filter_eq_none_iff.mpr
      intro completion found later
      have tagged := completionOf_filter_tagged config _ prior completion found
      exact earlier (by simpa only [tagged, decide_eq_true_eq] using later)
    rw [absent left, absent right]

/-- Prefix default slots depend only on the earlier public completion records. -/
theorem prefixDefaults_eq_of_records
    (who : Player) (event : graph.EventId) (left right : graph.Config)
    (records : ∀ prior : graph.EventId, prior.val < event.val →
      (graph.outputLayout prior).IsPublic →
        (completionOf left prior).bind EventCompletion.defaultEvent =
          (completionOf right prior).bind EventCompletion.defaultEvent) :
    (graph.prefixObservation who event (graph.playerObserve who left)).defaults =
      (graph.prefixObservation who event (graph.playerObserve who right)).defaults := by
  change DefaultHistory.mk _ = DefaultHistory.mk _
  congr 2
  apply List.map_congr_left
  intro prior member
  have earlier : prior.val < event.val := by
    simpa only [decisionPrefix, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] using member
  by_cases publicOutput : (graph.outputLayout prior).IsPublic
  · simp only [ite_eq_left publicOutput, observedDefaultOf_playerObserve,
      records prior earlier publicOutput]
  · simp only [ite_eq_right publicOutput]

theorem prefixObservation_playerObserve_of_visible_records
    (who : Player) (event : graph.EventId) (left right : graph.Config)
    (stores : ∀ field, graph.fieldVisibleTo who field → left.store field = right.store field)
    (own : ∀ prior : graph.EventId, prior.val < event.val →
      graph.actor? prior = some who → completionOf left prior = completionOf right prior)
    (defaults : ∀ prior : graph.EventId, prior.val < event.val →
      (graph.outputLayout prior).IsPublic →
        (completionOf left prior).bind EventCompletion.defaultEvent =
          (completionOf right prior).bind EventCompletion.defaultEvent) :
    graph.prefixObservation who event (graph.playerObserve who left) =
      graph.prefixObservation who event (graph.playerObserve who right) := by
  apply EventPlayerObservation.ext
  · rfl
  · exact graph.playerStore_congr who left.store right.store stores
  · exact prefixOwnActions_eq_of_records who event left right own
  · exact prefixDefaults_eq_of_records who event left right defaults

theorem RevealRelaxedOrdered.prefixOwnActions_eq_of_ready_path
    (relaxed : graph.RevealRelaxedOrdered) (who : Player) (event : graph.EventId)
    (before after : graph.Config) (ready : before.cut.Ready event)
    (owned : graph.actor? event = some who)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (path : Relation.ReflTransGen Config.Step before after) :
    (graph.prefixObservation who event (graph.playerObserve who before)).ownActions =
      (graph.prefixObservation who event (graph.playerObserve who after)).ownActions := by
  apply prefixOwnActions_eq_of_records
  intro prior earlier actor
  have complete : prior ∈ before.cut.completed :=
    (relaxed.ready_visible_iff before.cut ready owned
      (EventCode.output_visible_of_actor (graph.nodes prior) who actor)
      (IndependentReveals.not_of_not_publication_right notPublication)
      (IndependentReveals.not_of_not_publication_left notPublication)).mpr earlier
  obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
    ((completionOf_isSome_iff before prior).mpr complete)
  exact found.trans (Config.Step.path_completionOf_of_some path prior record found).symm

theorem RevealRelaxedOrdered.prefixDefaults_eq_of_ready_path
    (relaxed : graph.RevealRelaxedOrdered) (who : Player) (event : graph.EventId)
    (before after : graph.Config) (ready : before.cut.Ready event)
    (owned : graph.actor? event = some who)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (path : Relation.ReflTransGen Config.Step before after) :
    (graph.prefixObservation who event (graph.playerObserve who before)).defaults =
      (graph.prefixObservation who event (graph.playerObserve who after)).defaults := by
  apply prefixDefaults_eq_of_records
  intro prior earlier publicOutput
  have visible : (graph.outputLayout prior).VisibleTo who := by
    cases kind : graph.outputLayout prior <;>
      simp_all only [EventField.IsPublic, EventField.VisibleTo]
  have complete : prior ∈ before.cut.completed :=
    (relaxed.ready_visible_iff before.cut ready owned visible
      (IndependentReveals.not_of_not_publication_right notPublication)
      (IndependentReveals.not_of_not_publication_left notPublication)).mpr earlier
  obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
    ((completionOf_isSome_iff before prior).mpr complete)
  rw [found, Config.Step.path_completionOf_of_some path prior record found]

omit [DecidableEq Player] in
private theorem binding_code (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload) :
    cast (congrArg (EventCode graph.layout) binding) (graph.nodes event) =
      .bind owner payload := by
  generalize cast (congrArg (EventCode graph.layout) binding) (graph.nodes event) = code
  cases code
  rfl

theorem Config.Reachable.binding_outputs_eq_of_completionOf
    {leftInputs rightInputs : graph.Inputs} {left right : graph.Config}
    (leftReach : left.Reachable leftInputs) (rightReach : right.Reachable rightInputs)
    (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (records : completionOf left event = completionOf right event) :
    left.outputs event = right.outputs event := by
  classical
  cases found : completionOf left event with
  | none =>
      have rightFound : completionOf right event = none := records.symm.trans found
      have leftAbsent := (completionOf_eq_none_iff left event).mp found
      have rightAbsent := (completionOf_eq_none_iff right event).mp rightFound
      have absent (config : graph.Config) (missing : event ∉ config.cut.completed) :
          config.outputs event = none := by
        exact Option.not_isSome_iff_eq_none.mp fun stored =>
          missing ((config.output_available event).mp stored)
      rw [absent left leftAbsent, absent right rightAbsent]
  | some record =>
      have rightFound : completionOf right event = some record := records.symm.trans found
      have leftMember := ((completionOf_eq_some_iff left event record).mp found).1
      have rightMember := ((completionOf_eq_some_iff right event record).mp rightFound).1
      have tagged := completionOf_tagged left event record found
      subst event
      have recordBinding : graph.outputLayout record.event = .binding owner payload :=
        binding
      have leftOutput := leftReach.binding_output record leftMember owner payload recordBinding
        (binding_code _ _ _ recordBinding)
      have rightOutput := rightReach.binding_output record rightMember owner payload recordBinding
        (binding_code _ _ _ recordBinding)
      exact leftOutput.trans rightOutput.symm

theorem prefixObservation_playerObserve_of_binding_paths
    (relaxed : graph.RevealRelaxedOrdered)
    {inputs : graph.Inputs} (origin left right : graph.Config) (start : Nat)
    (originReach : origin.Reachable inputs) (ordered : origin.cut.IsPrefix start)
    (leftPath : Relation.ReflTransGen Config.Step origin left)
    (rightPath : Relation.ReflTransGen Config.Step origin right)
    (who : Player) (event : graph.EventId) (owned : graph.actor? event = some who)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (leftReady : left.cut.Ready event) (rightReady : right.cut.Ready event)
    (bindings : ∀ prior : graph.EventId, start ≤ prior.val → prior.val < event.val →
      ∃ owner payload, graph.outputLayout prior = .binding owner payload)
    (own : ∀ prior : graph.EventId, prior.val < event.val →
      graph.actor? prior = some who → completionOf left prior = completionOf right prior) :
    graph.prefixObservation who event (graph.playerObserve who left) =
      graph.prefixObservation who event (graph.playerObserve who right) := by
  classical
  have reachable {current : graph.Config}
      (path : Relation.ReflTransGen Config.Step origin current) : current.Reachable inputs := by
    induction path with
    | refl => exact originReach
    | tail _ moved previous =>
        obtain ⟨next, ready, action, supported⟩ := moved
        exact .step previous next ready action _ supported
  have oldRecords (prior : graph.EventId) (earlier : prior.val < start) :
      completionOf left prior = completionOf right prior := by
    have completed : prior ∈ origin.cut.completed := (ordered.2 prior).mpr earlier
    obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
      ((completionOf_isSome_iff origin prior).mpr completed)
    rw [Config.Step.path_completionOf_of_some leftPath prior record found,
      Config.Step.path_completionOf_of_some rightPath prior record found]
  refine prefixObservation_playerObserve_of_visible_records who event left right ?_ own ?_
  · intro field visible
    cases field with
    | inl input =>
        change some (left.inputs input) = some (right.inputs input)
        rw [Config.Step.path_inputs_eq leftPath, Config.Step.path_inputs_eq rightPath]
    | inr prior =>
        change left.outputs prior = right.outputs prior
        change (graph.outputLayout prior).VisibleTo who at visible
        by_cases earlier : prior.val < event.val
        · by_cases old : prior.val < start
          · have completed : prior ∈ origin.cut.completed := (ordered.2 prior).mpr old
            obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp
              ((origin.output_available prior).mpr completed)
            exact (Config.Step.path_store_of_some leftPath (.inr prior) value found).trans
              (Config.Step.path_store_of_some rightPath (.inr prior) value found).symm
          · obtain ⟨owner, payload, binding⟩ :=
              bindings prior (Nat.le_of_not_gt old) earlier
            have ownerEq : owner = who := by
              simpa only [binding, EventField.VisibleTo] using visible
            have actor : graph.actor? prior = some who := by
              change EventCode.actor (graph.nodes prior) = some who
              rw [← EventCode.actor_cast binding (graph.nodes prior),
                binding_code prior owner payload binding]
              exact congrArg some ownerEq
            exact Config.Reachable.binding_outputs_eq_of_completionOf (reachable leftPath)
              (reachable rightPath) prior owner payload binding (own prior earlier actor)
        · have absent (current : graph.Config) (ready : current.cut.Ready event) :
              current.outputs prior = none := by
            apply Option.not_isSome_iff_eq_none.mp
            intro stored
            exact earlier ((relaxed.ready_visible_iff current.cut ready owned visible
              (IndependentReveals.not_of_not_publication_right notPublication)
              (IndependentReveals.not_of_not_publication_left notPublication)).mp
              ((current.output_available prior).mp stored))
          rw [absent left leftReady, absent right rightReady]
  · intro prior earlier publicOutput
    by_cases old : prior.val < start
    · rw [oldRecords prior old]
    · obtain ⟨owner, payload, binding⟩ := bindings prior (Nat.le_of_not_gt old) earlier
      simp only [binding, EventField.IsPublic] at publicOutput

theorem prefixProfile_actionDistribution_of_binding_paths
    (relaxed : graph.RevealRelaxedOrdered) (profile : graph.BehavioralProfile)
    {inputs : graph.Inputs} (origin left right : graph.Config) (start : Nat)
    (originReach : origin.Reachable inputs) (ordered : origin.cut.IsPrefix start)
    (leftPath : Relation.ReflTransGen Config.Step origin left)
    (rightPath : Relation.ReflTransGen Config.Step origin right)
    (who : Player) (event : graph.EventId) (owned : graph.actor? event = some who)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (leftReady : left.cut.Ready event) (rightReady : right.cut.Ready event)
    (leftActive : who ∉ left.defaulted) (rightActive : who ∉ right.defaulted)
    (bindings : ∀ prior : graph.EventId, start ≤ prior.val → prior.val < event.val →
      ∃ owner payload, graph.outputLayout prior = .binding owner payload)
    (own : ∀ prior : graph.EventId, prior.val < event.val →
      graph.actor? prior = some who → completionOf left prior = completionOf right prior) :
    actionDistribution (graph.prefixProfile profile) left event =
      actionDistribution (graph.prefixProfile profile) right event := by
  have same := prefixObservation_playerObserve_of_binding_paths relaxed origin left right start
    originReach ordered leftPath rightPath who event owned notPublication leftReady rightReady
    bindings own
  rw [actionDistribution_of_actor _ _ owned, actionDistribution_of_actor _ _ owned,
    dite_eq_right leftActive, dite_eq_right rightActive]
  change profile who event owned _ _ = profile who event owned _ _
  have congrPolicy (before after : graph.PlayerObservation who) (same : before = after)
      (beforeActive : who ∉ before.defaulted) (afterActive : who ∉ after.defaulted) :
      profile who event owned before beforeActive = profile who event owned after afterActive := by
    subst after
    rfl
  exact congrPolicy _ _ same _ _

theorem fromSequentialConfig_prefixObservation (who : Player) (event : graph.EventId)
    (config : graph.sequentialize.Config) :
    graph.prefixObservation who event
        (graph.playerObserve who (graph.fromSequentialConfig config)) =
      graph.sequentialize.prefixObservation who event
        (graph.sequentialize.playerObserve who config) := by
  apply EventPlayerObservation.ext
  · rfl
  · funext field
    cases field <;> rfl
  · rfl
  · rfl

end Vegas.EventGraph

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem store_eq_of_binding_paths
    {inputs : graph.Inputs} (origin left right : graph.Config) (start finish : Nat)
    (originReach : origin.Reachable inputs) (before : origin.cut.IsPrefix start)
    (leftPath : Relation.ReflTransGen Config.Step origin left)
    (rightPath : Relation.ReflTransGen Config.Step origin right)
    (leftOrdered : left.cut.IsPrefix finish) (rightOrdered : right.cut.IsPrefix finish)
    (bindings : ∀ event : graph.EventId, start ≤ event.val → event.val < finish →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (records : completionOf left = completionOf right) : left.store = right.store := by
  classical
  funext field
  cases field with
  | inl input =>
      change some (left.inputs input) = some (right.inputs input)
      rw [Config.Step.path_inputs_eq leftPath, Config.Step.path_inputs_eq rightPath]
  | inr event =>
      change left.outputs event = right.outputs event
      by_cases earlier : event.val < finish
      · by_cases old : event.val < start
        · have completed : event ∈ origin.cut.completed := (before.2 event).mpr old
          obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp
            ((origin.output_available event).mpr completed)
          exact (Config.Step.path_store_of_some leftPath (.inr event) value found).trans
            (Config.Step.path_store_of_some rightPath (.inr event) value found).symm
        · obtain ⟨owner, payload, binding⟩ := bindings event (Nat.le_of_not_gt old) earlier
          exact Config.Reachable.binding_outputs_eq_of_completionOf
            (Config.Step.path_reachable leftPath originReach) (Config.Step.path_reachable rightPath
              originReach) event owner payload binding
            (congrFun records event)
      · have absent (config : graph.Config) (ordered : config.cut.IsPrefix finish) :
            config.outputs event = none := by
          exact Option.not_isSome_iff_eq_none.mp fun present =>
            earlier ((ordered.2 event).mp ((config.output_available event).mp present))
        rw [absent left leftOrdered, absent right rightOrdered]

/-- A private source prefix and the corresponding crop of any later actual path
have the same visible store once the player's own binding records agree. -/
theorem playerStore_eq_of_binding_replay_prefix
    {inputs : graph.Inputs} (focal : Player) (origin ghost final replay : graph.Config)
    (start rank : Nat) (originReach : origin.Reachable inputs)
    (before : origin.cut.IsPrefix start) (ghostOrdered : ghost.cut.IsPrefix rank)
    (ghostPath : Relation.ReflTransGen Config.Step origin ghost)
    (finalPath : Relation.ReflTransGen Config.Step origin final)
    (restricted : replay.RestrictionOf (fun event => event.val < rank) final)
    (bindings : ∀ event : graph.EventId, start ≤ event.val → event.val < rank →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (records : ∀ event : graph.EventId, start ≤ event.val → event.val < rank →
      graph.actor? event = some focal → completionOf ghost event = completionOf final event) :
    graph.playerStore focal ghost.store = graph.playerStore focal replay.store := by
  apply graph.playerStore_congr
  intro field visible
  rw [restricted.store]
  cases field with
  | inl input =>
      change some (ghost.inputs input) = some (final.inputs input)
      rw [Config.Step.path_inputs_eq ghostPath, Config.Step.path_inputs_eq finalPath]
  | inr event =>
      change ghost.outputs event = if event.val < rank then final.outputs event else none
      by_cases earlier : event.val < rank
      · rw [ite_eq_left earlier]
        by_cases old : event.val < start
        · have completed : event ∈ origin.cut.completed := (before.2 event).mpr old
          obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp
            ((origin.output_available event).mpr completed)
          exact (Config.Step.path_store_of_some ghostPath (.inr event) value found).trans
            (Config.Step.path_store_of_some finalPath (.inr event) value found).symm
        · obtain ⟨owner, payload, binding⟩ := bindings event (by omega) earlier
          have ownerEq : owner = focal := by
            change (graph.outputLayout event).VisibleTo focal at visible
            simpa only [binding, EventField.VisibleTo] using visible
          subst owner
          have owned : graph.actor? event = some focal := by
            have codeEq : cast (congrArg (EventCode graph.layout) binding) (graph.nodes event) =
                .bind focal payload := by
              generalize cast (congrArg (EventCode graph.layout) binding) (graph.nodes event) = code
              cases code
              rfl
            exact (EventCode.actor_cast binding (graph.nodes event)).symm.trans
              (by rw [codeEq]; rfl)
          exact Config.Reachable.binding_outputs_eq_of_completionOf
            (Config.Step.path_reachable ghostPath originReach)
            (Config.Step.path_reachable finalPath originReach) event focal payload binding
            (records event (by omega) earlier owned)
      · rw [ite_eq_right earlier]
        exact Option.not_isSome_iff_eq_none.mp fun available => earlier
          ((ghostOrdered.2 event).mp ((ghost.output_available event).mp available))

end Vegas.EventGraph
