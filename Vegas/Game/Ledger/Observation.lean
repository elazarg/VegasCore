module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Compile.Policy.History
public import Vegas.EventGraph.Canonical.Distribution
public import Vegas.Compile.Readout.Checkpoint
public import Vegas.EventGraph.Canonical.PrefixRestriction
public import Vegas.EventGraph.Canonical.Normalization
public import Vegas.EventGraph.Canonical.RunKey
public import Vegas.Compile.Policy.Backtranslation

@[expose] public section

/-! # Reconstructing ledger checkpoint observations

At active-player checkpoints, source observation equality determines the masked
semantic store, record of disqualifications and owner's original completion actions.
Sequential reachability determines completion order.
The remaining fields of the builder and the network are stated separately as operational
equalities; no information-fiber or posterior correspondence is assumed.
-/

noncomputable section

namespace Vegas

open SourceProgram

open Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}

/-- Reference coverage is unaffected by replacing the dependency order with
the sequential order used by the ledger. -/
theorem checkpoint_visible_coverage {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ) (offset : Nat)
    (covered : refs.CoversPrefix setup.program offset)
    (config : (compiledGraph setup deps).Config) (ordered : config.cut.IsPrefix offset)
    (who : Player) (field : (compiledGraph setup deps).Field)
    (absent : ¬ refs.CoversVisible who field) :
    (compiledGraph setup deps).playerStore who config.store field = none := by
  by_cases visible : (compiledGraph setup deps).fieldVisibleTo who field
  · rw [(compiledGraph setup deps).playerStore_of_visible who config.store field visible]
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
  · exact (compiledGraph setup deps).playerStore_of_hidden who config.store field visible

theorem checkpoint_playerStore {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ) (offset : Nat)
    (covered : refs.CoversPrefix setup.program offset)
    (config : (compiledGraph setup deps).Config) (ordered : config.cut.IsPrefix offset)
    (source : State L Γ) (agree : refs.Agrees source config.store) (who : Player) :
    (compiledGraph setup deps).playerStore who config.store =
      encodeObservationStore who refs (sourceObserve who source) := by
  symm
  exact encodeObservationStore_eq_playerStore (graph := compiledGraph setup deps) who refs source
    config.store agree (checkpoint_visible_coverage setup refs offset covered config ordered who)

/-- Filtering chronological identities selects one owner's actual decisions
when all of its completed events contain decisions. -/
theorem ownCompletions_eventIds (who : Player)
    (history : List (compiledGraph setup deps).Completion)
    (decisions : ∀ completion ∈ history,
      (compiledGraph setup deps).actor? completion.event = some who →
        completion.decision.isSome) :
    ((compiledGraph setup deps).ownCompletions who history).map EventCompletion.event =
      (history.map EventCompletion.event).filter
        (fun event => (compiledGraph setup deps).actor? event = some who) := by
  have filters : history.filter (fun completion =>
        (compiledGraph setup deps).actor? completion.event = some who ∧
          completion.decision.isSome) =
      history.filter (fun completion =>
        (compiledGraph setup deps).actor? completion.event = some who) := by
    apply List.filter_congr
    intro completion member
    by_cases owned : (compiledGraph setup deps).actor? completion.event = some who
    · simp [owned, decisions completion member owned]
    · simp [owned]
  simp only [EventGraph.ownCompletions, filters, List.filter_map]
  rfl

/-- An active player's strategic actions are recoverable from source own-action
history and public event identities; changing execution dependencies loses none. -/
theorem ownCompletions_eq_of_decoded_eq (who : Player)
    (left right : (compiledGraph setup deps).Config)
    {leftInputs rightInputs : (compiledGraph setup deps).Inputs}
    (leftReachable : left.Reachable leftInputs) (rightReachable : right.Reachable rightInputs)
    (leftActive : who ∉ left.disqualified) (rightActive : who ∉ right.disqualified)
    (order : left.history.map EventCompletion.event =
      right.history.map EventCompletion.event)
    (decoded : decodeHistory setup.program
        (left.history) who =
      decodeHistory setup.program
        (right.history) who) :
    (compiledGraph setup deps).ownCompletions who left.history =
      (compiledGraph setup deps).ownCompletions who right.history := by
  have encoding (config : (compiledGraph setup deps).Config)
      {inputs : (compiledGraph setup deps).Inputs} (reachable : config.Reachable inputs)
      (active : who ∉ config.disqualified) :
      encodeCompletions? setup.program
          (((compiledGraph setup deps).ownCompletions who config.history).map
            EventCompletion.event)
          (decodeHistory setup.program (config.history) who) =
        some (((compiledGraph setup deps).ownCompletions who config.history)) := by
    let own := setup.programOrderGraph.ownCompletions who (config.history)
    have strategic : ∀ completion ∈ own, ∃ action sourceAction,
        completion.decision = some action ∧
          decodeEventAction setup.program completion.event action = some sourceAction := by
      intro completion member
      have filtered := List.mem_filter.mp member
      have selected := of_decide_eq_true filtered.2
      obtain ⟨action, chosen⟩ := Option.isSome_iff_exists.mp selected.2
      have ownerLaw := decodeEventAction_owner setup.program completion.event action
      have actorLaw : setup.programOrderGraph.actor? completion.event = some who :=
        selected.1
      change (toProgramOrderGraph setup.program).actor? completion.event = some who at actorLaw
      rw [eventOwner?_eq_actor setup.program completion.event, actorLaw] at ownerLaw
      cases decoded : decodeEventAction setup.program completion.event action with
      | none => simp [decoded] at ownerLaw
      | some sourceAction => exact ⟨action, sourceAction, chosen, decoded⟩
    have noneDisqualified : ∀ completion ∈ own, completion.newlyDisqualified = none := by
      intro completion member
      change completion ∈ setup.programOrderGraph.ownCompletions who (config.history)
        at member
      have filtered := List.mem_filter.mp member
      exact reachable.owned_newlyDisqualified_eq_none_of_active who active completion filtered.1
        (of_decide_eq_true filtered.2).1
    have restored := encodeCompletions?_decodeCompletions_eq_some setup.program own
      strategic noneDisqualified
    change encodeCompletions? setup.program (own.map EventCompletion.event)
      (decodeCompletions setup.program own) = some own at restored
    exact restored
  have ids : ((compiledGraph setup deps).ownCompletions who left.history).map
        EventCompletion.event =
      ((compiledGraph setup deps).ownCompletions who right.history).map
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
views determine the entire ledger semantic observation, including original owner
actions and the record of disqualifications. Initialized secrets may be correlated. -/
theorem checkpoint_playerObservation_eq_of_order {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ) (offset : Nat)
    (covered : refs.CoversPrefix setup.program offset) (who : Player)
    (left right : Config Player L Γ)
    (ledgerLeft ledgerRight : (compiledGraph setup deps).Config)
    {leftInputs rightInputs : (compiledGraph setup deps).Inputs}
    (leftReachable : ledgerLeft.Reachable leftInputs)
    (rightReachable : ledgerRight.Reachable rightInputs)
    (leftActive : who ∉ ledgerLeft.disqualified) (rightActive : who ∉ ledgerRight.disqualified)
    (order : ledgerLeft.history.map EventCompletion.event =
      ledgerRight.history.map EventCompletion.event)
    (leftPrefix : ledgerLeft.cut.IsPrefix offset)
    (rightPrefix : ledgerRight.cut.IsPrefix offset)
    (leftStore : refs.Agrees left.state ledgerLeft.store)
    (rightStore : refs.Agrees right.state ledgerRight.store)
    (leftHistory : decodeHistory setup.program
        (ledgerLeft.history) = left.history)
    (rightHistory : decodeHistory setup.program
        (ledgerRight.history) = right.history)
    (leftDisqualifications : ledgerLeft.disqualifications = left.disqualifications)
    (rightDisqualifications : ledgerRight.disqualifications = right.disqualifications)
    (same : left.view who = right.view who) :
    (compiledGraph setup deps).playerObserve who ledgerLeft =
      (compiledGraph setup deps).playerObserve who ledgerRight := by
  apply EventPlayerObservation.ext
  · exact order
  · change (compiledGraph setup deps).playerStore who ledgerLeft.store =
      (compiledGraph setup deps).playerStore who ledgerRight.store
    rw [checkpoint_playerStore setup refs offset covered ledgerLeft leftPrefix left.state
      leftStore who, checkpoint_playerStore setup refs offset covered ledgerRight rightPrefix
      right.state rightStore who]
    exact congrArg (encodeObservationStore who refs) (congrArg DecisionView.observation same)
  · apply ownCompletions_eq_of_decoded_eq setup who ledgerLeft ledgerRight
      leftReachable rightReachable leftActive rightActive order
    rw [leftHistory, rightHistory]
    exact congrArg DecisionView.history same
  · exact leftDisqualifications.trans ((congrArg DecisionView.disqualifications same).trans
      rightDisqualifications.symm)

end Vegas

namespace Vegas.SourceCheckpoint

open SourceProgram EventGraph Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- A semantic graph observation at a source checkpoint determines its source view. -/
theorem sourceView_eq_of_playerObserve
    {Γ : SourceCtx Player L} (refs : ContextRefs (graphLayout setup.program) Γ)
    (rank : Nat) (who : Player) (left right : Config Player L Γ)
    (ledgerLeft ledgerRight : setup.programOrderGraph.Config)
    (leftCheck : SourceCheckpoint setup left refs rank ledgerLeft)
    (rightCheck : SourceCheckpoint setup right refs rank ledgerRight)
    (same : setup.programOrderGraph.playerObserve who ledgerLeft =
      setup.programOrderGraph.playerObserve who ledgerRight) :
    left.view who = right.view who := by
  have leftDecoded := decodeObservation?_playerStore_eq_some (graph := setup.programOrderGraph)
    refs who left.state ledgerLeft.store leftCheck.agrees
  have rightDecoded := decodeObservation?_playerStore_eq_some (graph := setup.programOrderGraph)
    refs who right.state ledgerRight.store rightCheck.agrees
  have stores := congrArg EventPlayerObservation.store same
  change setup.programOrderGraph.playerStore who ledgerLeft.store =
    setup.programOrderGraph.playerStore who ledgerRight.store at stores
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
    (left right : Config Player L Γ) (ledgerLeft ledgerRight : setup.programOrderGraph.Config)
    {leftInputs rightInputs : setup.programOrderGraph.Inputs}
    (leftReach : ledgerLeft.Reachable leftInputs) (rightReach : ledgerRight.Reachable rightInputs)
    (leftActive : who ∉ ledgerLeft.disqualified) (rightActive : who ∉ ledgerRight.disqualified)
    (leftCheck : SourceCheckpoint setup left refs rank ledgerLeft)
    (rightCheck : SourceCheckpoint setup right refs rank ledgerRight)
    (same : left.view who = right.view who) :
    setup.programOrderGraph.playerObserve who ledgerLeft =
      setup.programOrderGraph.playerObserve who ledgerRight := by
  have order : ledgerLeft.history.map EventCompletion.event =
      ledgerRight.history.map EventCompletion.event := by
    apply List.map_injective_iff.mpr Fin.val_injective
    simp only [List.map_map, Function.comp_def]
    rw [history_map_val_of_reachable setup.programOrderGraph_total leftReach,
      history_map_val_of_reachable setup.programOrderGraph_total rightReach,
      Config.history_length_of_isPrefix ledgerLeft leftCheck.ordered,
      Config.history_length_of_isPrefix ledgerRight rightCheck.ordered]
  exact checkpoint_playerObservation_eq_of_order setup refs rank covered who left right
    ledgerLeft ledgerRight leftReach rightReach leftActive rightActive order leftCheck.ordered
    rightCheck.ordered leftCheck.agrees rightCheck.agrees leftCheck.history rightCheck.history
    leftCheck.disqualifications rightCheck.disqualifications same

/-- The complete covered source successor view recovers the earlier source view
along genuine source information-graph paths. No ledger intermediate cut is used. -/
theorem sourceView_reflects_at_path_end
    {Γ Δ : SourceCtx Player L}
    (beforeRefs : ContextRefs (graphLayout setup.program) Γ)
    (afterRefs : ContextRefs (graphLayout setup.program) Δ)
    (start finish : Nat) (covered : afterRefs.CoversPrefix setup.program finish) (who : Player)
    (left right : Config Player L Γ) (leftAfter rightAfter : Config Player L Δ)
    (leftStart rightStart leftEnd rightEnd : setup.programOrderGraph.Config)
    {leftInputs rightInputs : setup.programOrderGraph.Inputs}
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
  have normalViews := congrArg (setup.programOrderGraph.normalizeObservation who) finalViews
  have previous := normalizeObservation_playerObserve_of_paths who leftCheck.ordered
    rightCheck.ordered leftPath rightPath normalViews
  rw [normalizeObservation_playerObserve_of_rankOrdered who leftStart
      (rankSort_history_of_reachable setup.programOrderGraph_total leftReach),
    normalizeObservation_playerObserve_of_rankOrdered who rightStart
      (rankSort_history_of_reachable setup.programOrderGraph_total rightReach)] at previous
  exact sourceView_eq_of_playerObserve beforeRefs start who left right leftStart rightStart
    leftCheck rightCheck previous

/-- A genuine covered source post-view determines the complete graph key view
of its donor under any dependency choice. -/
theorem keyView_eq_of_sourceView
    {deps : setup.dataflowGraph.Dependencies} {Γ : SourceCtx Player L}
    (refs : ContextRefs (graphLayout setup.program) Γ)
    (rank : Nat) (covered : refs.CoversPrefix setup.program rank) (who : Player)
    (left right : Config Player L Γ) (ledgerLeft ledgerRight : setup.programOrderGraph.Config)
    {leftInputs rightInputs : setup.programOrderGraph.Inputs}
    (leftReach : ledgerLeft.Reachable leftInputs) (rightReach : ledgerRight.Reachable rightInputs)
    (leftActive : who ∉ ledgerLeft.disqualified) (rightActive : who ∉ ledgerRight.disqualified)
    (leftCheck : SourceCheckpoint setup left refs rank ledgerLeft)
    (rightCheck : SourceCheckpoint setup right refs rank ledgerRight)
    (same : left.view who = right.view who) :
    keyView who (runKey ((compiledGraph setup deps).fromSequentialConfig ledgerLeft)) =
      keyView who (runKey ((compiledGraph setup deps).fromSequentialConfig ledgerRight)) := by
  rw [keyView_fromSequentialConfig, keyView_fromSequentialConfig,
    keyView_runKey, keyView_runKey]
  exact congrArg (fun observation => some (setup.programOrderGraph.normalizeObservation who
    observation)) (playerObserve_eq_of_sourceView refs rank covered who left right ledgerLeft
      ledgerRight leftReach rightReach leftActive rightActive leftCheck rightCheck same)


end Vegas.SourceCheckpoint
