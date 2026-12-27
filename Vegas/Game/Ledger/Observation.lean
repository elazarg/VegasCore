module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Compile.EventGraphHistory
public import Vegas.EventGraph.SequentialDistribution
public import Vegas.Compile.EventGraphCheckpoint
public import Vegas.EventGraph.PrefixRestriction
public import Vegas.EventGraph.SequentialNormalization
public import Vegas.EventGraph.RunKey
public import Vegas.Compile.EventGraphPolicyBacktranslation

@[expose] public section

/-! # Reconstructing native checkpoint observations

At active-player checkpoints, source observation equality determines the masked
semantic store, record of disqualifications and owner's original completion actions.
Sequential reachability determines completion order.
The remaining service and network fields are stated separately as operational
equalities; no information-fiber or posterior correspondence is assumed.
-/

noncomputable section

namespace Vegas

open SourceProgram

open Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}

/-- Reference coverage is unaffected by replacing the dependency order with
the sequential order used by the service. -/
theorem checkpoint_visible_coverage {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ) (offset : Nat)
    (covered : refs.CoversPrefix setup.program offset)
    (config : (serviceGraph setup deps).Config) (ordered : config.cut.IsPrefix offset)
    (who : Player) (field : (serviceGraph setup deps).Field)
    (absent : ¬ refs.CoversVisible who field) :
    (serviceGraph setup deps).playerStore who config.store field = none := by
  by_cases visible : (serviceGraph setup deps).fieldVisibleTo who field
  · rw [(serviceGraph setup deps).playerStore_of_visible who config.store field visible]
    cases field with
    | inl input =>
        obtain ⟨name, cell, source, found⟩ := covered.1 input
        exfalso
        apply absent
        refine ⟨name, cell, source, ?_, found⟩
        rw [cellVisibleTo_iff_fieldVisibleTo]
        change ((graphLayout setup.program) (.inl input)).VisibleTo who at visible
        rw [← found, (refs.get source).layout_eq] at visible
        exact visible
    | inr event =>
        by_cases earlier : event.val < offset
        · obtain ⟨name, cell, source, found⟩ := covered.2 event earlier
          exfalso
          apply absent
          refine ⟨name, cell, source, ?_, found⟩
          rw [cellVisibleTo_iff_fieldVisibleTo]
          change ((graphLayout setup.program) (.inr event)).VisibleTo who at visible
          rw [← found, (refs.get source).layout_eq] at visible
          exact visible
        · rw [EventGraph.Config.store_output]
          have unavailable : (config.outputs event).isSome = false := by
            rw [Bool.eq_false_iff]
            intro available
            exact earlier ((ordered.2 event).mp ((config.output_available event).mp available))
          cases output : config.outputs event with
          | none => rfl
          | some value => simp [output] at unavailable
  · exact (serviceGraph setup deps).playerStore_of_hidden who config.store field visible

theorem checkpoint_playerStore {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ) (offset : Nat)
    (covered : refs.CoversPrefix setup.program offset)
    (config : (serviceGraph setup deps).Config) (ordered : config.cut.IsPrefix offset)
    (source : State L Γ) (agree : refs.Agrees source config.store) (who : Player) :
    (serviceGraph setup deps).playerStore who config.store =
      encodeObservationStore who refs (sourceObserve who source) := by
  symm
  exact encodeObservationStore_eq_playerStore (graph := serviceGraph setup deps) who refs source
    config.store agree (checkpoint_visible_coverage setup refs offset covered config ordered who)

/-- Filtering chronological identities selects one owner's actual decisions
when all of its completed events contain decisions. -/
theorem ownCompletions_eventIds (who : Player)
    (history : List (serviceGraph setup deps).Completion)
    (decisions : ∀ completion ∈ history,
      (serviceGraph setup deps).actor? completion.event = some who →
        completion.decision.isSome) :
    ((serviceGraph setup deps).ownCompletions who history).map EventCompletion.event =
      (history.map EventCompletion.event).filter
        (fun event => (serviceGraph setup deps).actor? event = some who) := by
  have filters : history.filter (fun completion =>
        (serviceGraph setup deps).actor? completion.event = some who ∧
          completion.decision.isSome) =
      history.filter (fun completion =>
        (serviceGraph setup deps).actor? completion.event = some who) := by
    apply List.filter_congr
    intro completion member
    by_cases owned : (serviceGraph setup deps).actor? completion.event = some who
    · simp [owned, decisions completion member owned]
    · simp [owned]
  simp only [EventGraph.ownCompletions, filters, List.filter_map]
  rfl

/-- An active player's strategic actions are recoverable from source own-action
history and public event identities; changing execution dependencies loses none. -/
theorem ownCompletions_eq_of_decoded_eq (who : Player)
    (left right : (serviceGraph setup deps).Config)
    {leftInputs rightInputs : (serviceGraph setup deps).Inputs}
    (leftReachable : left.Reachable leftInputs) (rightReachable : right.Reachable rightInputs)
    (leftActive : who ∉ left.disqualified) (rightActive : who ∉ right.disqualified)
    (order : left.history.map EventCompletion.event =
      right.history.map EventCompletion.event)
    (decoded : decodeHistory setup.program
        (left.history) who =
      decodeHistory setup.program
        (right.history) who) :
    (serviceGraph setup deps).ownCompletions who left.history =
      (serviceGraph setup deps).ownCompletions who right.history := by
  have encoding (config : (serviceGraph setup deps).Config)
      {inputs : (serviceGraph setup deps).Inputs} (reachable : config.Reachable inputs)
      (active : who ∉ config.disqualified) :
      encodeCompletions? setup.program
          (((serviceGraph setup deps).ownCompletions who config.history).map
            EventCompletion.event)
          (decodeHistory setup.program (config.history) who) =
        some (((serviceGraph setup deps).ownCompletions who config.history)) := by
    let own := setup.informationGraph.ownCompletions who (config.history)
    have strategic : ∀ completion ∈ own, ∃ action sourceAction,
        completion.decision = some action ∧
          decodeEventAction setup.program completion.event action = some sourceAction := by
      intro completion member
      have filtered := List.mem_filter.mp member
      have selected := of_decide_eq_true filtered.2
      obtain ⟨action, chosen⟩ := Option.isSome_iff_exists.mp selected.2
      have ownerLaw := decodeEventAction_owner setup.program completion.event action
      have actorLaw : setup.informationGraph.actor? completion.event = some who :=
        selected.1
      change (toInformationGraph setup.program).actor? completion.event = some who at actorLaw
      rw [eventOwner?_eq_actor setup.program completion.event, actorLaw] at ownerLaw
      cases decoded : decodeEventAction setup.program completion.event action with
      | none => simp [decoded] at ownerLaw
      | some sourceAction => exact ⟨action, sourceAction, chosen, decoded⟩
    have noneDisqualified : ∀ completion ∈ own, completion.newlyDisqualified = none := by
      intro completion member
      change completion ∈ setup.informationGraph.ownCompletions who (config.history)
        at member
      have filtered := List.mem_filter.mp member
      exact reachable.owned_newlyDisqualified_eq_none_of_active who active completion filtered.1
        (of_decide_eq_true filtered.2).1
    have restored := encodeCompletions?_decodeCompletions_eq_some setup.program own
      strategic noneDisqualified
    change encodeCompletions? setup.program (own.map EventCompletion.event)
      (decodeCompletions setup.program own) = some own at restored
    exact restored
  have ids : ((serviceGraph setup deps).ownCompletions who left.history).map
        EventCompletion.event =
      ((serviceGraph setup deps).ownCompletions who right.history).map
        EventCompletion.event := by
    rw [ownCompletions_eventIds setup who left.history
      (leftReachable.owned_decision_isSome_of_active who leftActive),
      ownCompletions_eventIds setup who right.history
        (rightReachable.owned_decision_isSome_of_active who rightActive), order]
  have first := encoding left leftReachable leftActive
  rw [ids, decoded] at first
  have mapped := Option.some.inj
    (first.symm.trans (encoding right rightReachable rightActive))
  exact mapped

/-- At active source checkpoints with the same completion order, equal source
views determine the entire native semantic observation, including original owner
actions and the record of disqualifications. Initialized secrets may be correlated. -/
theorem checkpoint_playerObservation_eq_of_order {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ) (offset : Nat)
    (covered : refs.CoversPrefix setup.program offset) (who : Player)
    (left right : Config Player L Γ)
    (nativeLeft nativeRight : (serviceGraph setup deps).Config)
    {leftInputs rightInputs : (serviceGraph setup deps).Inputs}
    (leftReachable : nativeLeft.Reachable leftInputs)
    (rightReachable : nativeRight.Reachable rightInputs)
    (leftActive : who ∉ nativeLeft.disqualified) (rightActive : who ∉ nativeRight.disqualified)
    (order : nativeLeft.history.map EventCompletion.event =
      nativeRight.history.map EventCompletion.event)
    (leftPrefix : nativeLeft.cut.IsPrefix offset)
    (rightPrefix : nativeRight.cut.IsPrefix offset)
    (leftStore : refs.Agrees left.state nativeLeft.store)
    (rightStore : refs.Agrees right.state nativeRight.store)
    (leftHistory : decodeHistory setup.program
        (nativeLeft.history) = left.history)
    (rightHistory : decodeHistory setup.program
        (nativeRight.history) = right.history)
    (leftDisqualifications : nativeLeft.disqualifications = left.disqualifications)
    (rightDisqualifications : nativeRight.disqualifications = right.disqualifications)
    (same : left.view who = right.view who) :
    (serviceGraph setup deps).playerObserve who nativeLeft =
      (serviceGraph setup deps).playerObserve who nativeRight := by
  apply EventPlayerObservation.ext
  · exact order
  · change (serviceGraph setup deps).playerStore who nativeLeft.store =
      (serviceGraph setup deps).playerStore who nativeRight.store
    rw [checkpoint_playerStore setup refs offset covered nativeLeft leftPrefix left.state
      leftStore who, checkpoint_playerStore setup refs offset covered nativeRight rightPrefix
      right.state rightStore who]
    exact congrArg (encodeObservationStore who refs) (congrArg DecisionView.observation same)
  · apply ownCompletions_eq_of_decoded_eq setup who nativeLeft nativeRight
      leftReachable rightReachable leftActive rightActive order
    rw [leftHistory, rightHistory]
    exact congrArg DecisionView.history same
  · exact leftDisqualifications.trans ((congrArg DecisionView.disqualifications same).trans
      rightDisqualifications.symm)

end Vegas

namespace Vegas.SourceCheckpoint

open SourceProgram EventGraph EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- A semantic graph observation at a source checkpoint determines its source view. -/
theorem sourceView_eq_of_playerObserve
    {Γ : SourceCtx Player L} (refs : ContextRefs (graphLayout setup.program) Γ)
    (rank : Nat) (who : Player) (left right : Config Player L Γ)
    (nativeLeft nativeRight : setup.informationGraph.Config)
    (leftCheck : SourceCheckpoint setup left refs rank nativeLeft)
    (rightCheck : SourceCheckpoint setup right refs rank nativeRight)
    (same : setup.informationGraph.playerObserve who nativeLeft =
      setup.informationGraph.playerObserve who nativeRight) :
    left.view who = right.view who := by
  have leftDecoded := decodeObservation?_playerStore_eq_some (graph := setup.informationGraph)
    refs who left.state nativeLeft.store leftCheck.agrees
  have rightDecoded := decodeObservation?_playerStore_eq_some (graph := setup.informationGraph)
    refs who right.state nativeRight.store rightCheck.agrees
  have stores := congrArg EventPlayerObservation.store same
  change setup.informationGraph.playerStore who nativeLeft.store =
    setup.informationGraph.playerStore who nativeRight.store at stores
  rw [stores] at leftDecoded
  have observations := Option.some.inj (leftDecoded.symm.trans rightDecoded)
  have histories := congrArg (decodeCompletions setup.program)
    (congrArg EventPlayerObservation.ownActions same)
  have sourceHistory : left.history who = right.history who := by
    rw [← leftCheck.history, ← rightCheck.history]
    exact histories
  have disqualifications : left.disqualifications = right.disqualifications :=
    leftCheck.disqualifications.symm.trans ((congrArg EventPlayerObservation.disqualifications
      same).trans
      rightCheck.disqualifications)
  change DecisionView.mk _ _ _ = DecisionView.mk _ _ _
  rw [observations, disqualifications, sourceHistory]

/-- Source information prefixes with the same covered source view have the same
complete graph observation, including event order, at terminal ranks as well. -/
theorem playerObserve_eq_of_sourceView
    {Γ : SourceCtx Player L} (refs : ContextRefs (graphLayout setup.program) Γ)
    (rank : Nat) (covered : refs.CoversPrefix setup.program rank) (who : Player)
    (left right : Config Player L Γ) (nativeLeft nativeRight : setup.informationGraph.Config)
    {leftInputs rightInputs : setup.informationGraph.Inputs}
    (leftReach : nativeLeft.Reachable leftInputs) (rightReach : nativeRight.Reachable rightInputs)
    (leftActive : who ∉ nativeLeft.disqualified) (rightActive : who ∉ nativeRight.disqualified)
    (leftCheck : SourceCheckpoint setup left refs rank nativeLeft)
    (rightCheck : SourceCheckpoint setup right refs rank nativeRight)
    (same : left.view who = right.view who) :
    setup.informationGraph.playerObserve who nativeLeft =
      setup.informationGraph.playerObserve who nativeRight := by
  have order : nativeLeft.history.map EventCompletion.event =
      nativeRight.history.map EventCompletion.event := by
    apply List.map_injective_iff.mpr Fin.val_injective
    simp only [List.map_map, Function.comp_def]
    rw [history_map_val_of_reachable setup.informationGraph_total leftReach,
      history_map_val_of_reachable setup.informationGraph_total rightReach,
      Config.history_length_of_isPrefix nativeLeft leftCheck.ordered,
      Config.history_length_of_isPrefix nativeRight rightCheck.ordered]
  exact checkpoint_playerObservation_eq_of_order setup refs rank covered who left right
    nativeLeft nativeRight leftReach rightReach leftActive rightActive order leftCheck.ordered
    rightCheck.ordered leftCheck.agrees rightCheck.agrees leftCheck.history rightCheck.history
    leftCheck.disqualifications rightCheck.disqualifications same

/-- The complete covered source successor view recovers the earlier source view
along genuine source information-graph paths. No native intermediate cut is used. -/
theorem sourceView_reflects_at_path_end
    {Γ Δ : SourceCtx Player L}
    (beforeRefs : ContextRefs (graphLayout setup.program) Γ)
    (afterRefs : ContextRefs (graphLayout setup.program) Δ)
    (start finish : Nat) (covered : afterRefs.CoversPrefix setup.program finish) (who : Player)
    (left right : Config Player L Γ) (leftAfter rightAfter : Config Player L Δ)
    (leftStart rightStart leftEnd rightEnd : setup.informationGraph.Config)
    {leftInputs rightInputs : setup.informationGraph.Inputs}
    (leftReach : leftStart.Reachable leftInputs) (rightReach : rightStart.Reachable rightInputs)
    (leftPath : Relation.ReflTransGen Config.Step leftStart leftEnd)
    (rightPath : Relation.ReflTransGen Config.Step rightStart rightEnd)
    (leftActive : who ∉ leftEnd.disqualified) (rightActive : who ∉ rightEnd.disqualified)
    (leftCheck : SourceCheckpoint setup left beforeRefs start leftStart)
    (rightCheck : SourceCheckpoint setup right beforeRefs start rightStart)
    (leftEndCheck : SourceCheckpoint setup leftAfter afterRefs finish leftEnd)
    (rightEndCheck : SourceCheckpoint setup rightAfter afterRefs finish rightEnd)
    (same : leftAfter.view who = rightAfter.view who) : left.view who = right.view who := by
  have finalViews := playerObserve_eq_of_sourceView afterRefs finish covered who
    leftAfter rightAfter leftEnd rightEnd
    (Config.Step.path_reachable leftPath leftReach)
    (Config.Step.path_reachable rightPath rightReach) leftActive rightActive
    leftEndCheck rightEndCheck same
  have normalViews := congrArg (setup.informationGraph.normalizeObservation who) finalViews
  have previous := normalizeObservation_playerObserve_of_paths who leftCheck.ordered
    rightCheck.ordered leftPath rightPath normalViews
  rw [normalizeObservation_playerObserve_of_rankOrdered who leftStart
      (rankSort_history_of_reachable setup.informationGraph_total leftReach),
    normalizeObservation_playerObserve_of_rankOrdered who rightStart
      (rankSort_history_of_reachable setup.informationGraph_total rightReach)] at previous
  exact sourceView_eq_of_playerObserve beforeRefs start who left right leftStart rightStart
    leftCheck rightCheck previous

/-- A genuine covered source post-view determines the complete graph key view
of its donor under any dependency choice. -/
theorem keyView_eq_of_sourceView
    {deps : setup.dataflowGraph.Dependencies} {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ)
    (rank : Nat) (covered : refs.CoversPrefix setup.program rank) (who : Player)
    (left right : Config Player L Γ) (nativeLeft nativeRight : setup.informationGraph.Config)
    {leftInputs rightInputs : setup.informationGraph.Inputs}
    (leftReach : nativeLeft.Reachable leftInputs) (rightReach : nativeRight.Reachable rightInputs)
    (leftActive : who ∉ nativeLeft.disqualified) (rightActive : who ∉ nativeRight.disqualified)
    (leftCheck : SourceCheckpoint setup left refs rank nativeLeft)
    (rightCheck : SourceCheckpoint setup right refs rank nativeRight)
    (same : left.view who = right.view who) :
    keyView who (runKey ((serviceGraph setup deps).fromSequentialConfig nativeLeft)) =
      keyView who (runKey ((serviceGraph setup deps).fromSequentialConfig nativeRight)) := by
  rw [keyView_fromSequentialConfig, keyView_fromSequentialConfig,
    keyView_runKey, keyView_runKey]
  exact congrArg (fun observation => some (setup.informationGraph.normalizeObservation who
    observation)) (playerObserve_eq_of_sourceView refs rank covered who left right nativeLeft
      nativeRight leftReach rightReach leftActive rightActive leftCheck rightCheck same)


end Vegas.SourceCheckpoint
