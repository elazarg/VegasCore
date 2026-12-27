module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Assembly
public import Vegas.Compile.State.Observation
public import Vegas.EventGraph.Scheduler.Basic
public import Vegas.Source.Protocol.PublicState

@[expose] public section

/-! # Source policies compiled to event-graph behavioral policies

Event identities retain the source operation that produced them, so dependent
graph actions can be decoded without consulting a possibly failed output.
Policy observation decoding remains partial. Inactive owners and malformed
binding views select omission. An active malformed reveal view attempts an
opening, which the ledger materializes only when its owner's binding opens.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

/-- The source owner retained by an original strategic action. -/
def sourceActionOwner : OwnAction Player L → Player
  | .commit owner _ _ _ => owner
  | .reveal owner _ _ => owner

/-- Decode an original dependent graph action from its source-ranked event
identity. Chance events contribute no source own action. -/
def decodeEventAction : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) →
    (event : Fin (eventCount program)) →
    Vegas.EventGraph.EventField.Action (outputLayout program event) →
      Option (OwnAction Player L)
  | _, _, .ret _, event, _ => nomatch event
  | _, _, .sample _ _ _ next, event, action =>
      Fin.cases (fun _ => none) (decodeEventAction next) event action
  | _, _, .commit (payload := payload) name owner _ _ next, event, action =>
      Fin.cases
        (fun choice => some (.commit owner name payload choice))
        (decodeEventAction next) event action
  | _, _, .reveal _ owner name _ _ _ next, event, action =>
      Fin.cases (fun disclose => some (.reveal owner name disclose))
        (decodeEventAction next) event action

/-- Source owner of one source-ranked event, if it is strategic. -/
def eventOwner? : {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) →
    Fin (eventCount program) → Option Player
  | _, _, .ret _, event => nomatch event
  | _, _, .sample _ _ _ next, event =>
      Fin.cases none (eventOwner? next) event
  | _, _, .commit _ owner _ _ next, event =>
      Fin.cases (some owner) (eventOwner? next) event
  | _, _, .reveal _ owner _ _ _ _ next, event =>
      Fin.cases (some owner) (eventOwner? next) event

/-- Actor extraction from the ranked compiler is independent of its typed
reference and causality witnesses. -/
private theorem compileRankedNodes_actor {inputCount totalCount : Nat}
    {inputs : Fin inputCount → Vegas.EventGraph.EventField Player L}
    {outputs : Fin totalCount → Vegas.EventGraph.EventField Player L} :
    {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) →
    (refs : ContextRefs (Vegas.EventGraph.fieldLayout inputs outputs) Γ) →
    (revelations : Revelations Γ) →
    (registry : Registry Γ) →
    (embedding : OutputEmbedding inputs outputs program) →
    (refsBefore : ContextRefsBefore refs embedding) →
    (index : Fin (eventCount program)) →
    Vegas.EventGraph.EventCode.actor
        (compileRankedNodes program refs revelations registry embedding
          refsBefore index).code =
      eventOwner? program index := by
  intro Γ openNames program
  induction program with
  | ret payoffs =>
      intro refs revelations registry embedding refsBefore index
      exact nomatch index
  | sample name fresh law next ih =>
      intro refs revelations registry embedding refsBefore index
      refine Fin.cases ?_ (fun tail => ?_) index
      · rfl
      · apply ih
  | commit name owner fresh guard next ih =>
      intro refs revelations registry embedding refsBefore index
      refine Fin.cases ?_ (fun tail => ?_) index
      · rfl
      · apply ih
  | reveal published owner name fresh selected unresolved next ih =>
      intro refs revelations registry embedding refsBefore index
      refine Fin.cases ?_ (fun tail => ?_) index
      · rfl
      · apply ih

/-- The source-ranked owner table is exactly the actor table of the assembled
event graph. -/
theorem eventOwner?_eq_actor {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (event : Fin (eventCount program)) :
    eventOwner? program event = (toInformationGraph program).actor? event := by
  symm
  exact compileRankedNodes_actor program _ _ _ _ _ event

/-- The action does nothing: it binds nothing, or it opens nothing. -/
def EventGraph.EventField.Omits : {field : EventGraph.EventField Player L} → field.Action → Prop
  | .binding _ _, action => action = none
  | .publication _, action => action = false
  | .publicData _, _ | .privateInput _ _, _ => False

omit [DecidableEq Player] R in
theorem EventGraph.EventField.omits_cast {field other : EventGraph.EventField Player L}
    (same : other = field) (action : field.Action) :
    Omits (cast (congrArg EventGraph.EventField.Action same.symm) action) ↔ Omits action := by
  subst same
  rfl

omit [DecidableEq Player] in
theorem EventGraph.EventCode.failureAction_omits {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} {output : EventGraph.EventField Player L}
    (code : EventGraph.EventCode layout output) (owner : Player)
    (owned : code.actor = some owner) :
    EventGraph.EventField.Omits (code.failureAction owner owned) := by
  cases code with
  | bind | resolve => rfl
  | sample => cases owned

/-- An action does nothing exactly if its owner fails by it. -/
theorem decodeEventAction_sent {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) (event : Fin (eventCount program))
    (action : Vegas.EventGraph.EventField.Action (outputLayout program event))
    {own : OwnAction Player L} (decodes : decodeEventAction program event action = some own) :
    own.sent = none ↔ EventGraph.EventField.Omits action := by
  induction program with
  | ret => exact Fin.elim0 event
  | sample _ _ _ _ ih =>
      cases event using Fin.cases with
      | zero => cases decodes
      | succ event => exact ih event action decodes
  | commit _ _ _ _ _ ih =>
      cases event using Fin.cases with
      | zero =>
          cases decodes
          cases action with
          | none => exact iff_of_true rfl rfl
          | some => exact iff_of_false nofun nofun
      | succ event => exact ih event action decodes
  | reveal _ _ _ _ _ _ _ ih =>
      cases event using Fin.cases with
      | zero =>
          cases decodes
          cases action with
          | false => exact iff_of_true rfl rfl
          | true => exact iff_of_false nofun nofun
      | succ event => exact ih event action decodes

/-- Action decoding returns exactly one action at strategic events and none at
chance events, with the original source owner. -/
theorem decodeEventAction_owner : {Γ : SourceCtx Player L} →
    {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) →
    (event : Fin (eventCount program)) →
    (action : Vegas.EventGraph.EventField.Action (outputLayout program event)) →
    (decodeEventAction program event action).map sourceActionOwner =
      eventOwner? program event
  | _, _, .ret _, event, _ => nomatch event
  | _, _, .sample name fresh law next, event, action => by
      refine Fin.cases (motive := fun event =>
        ∀ action : Vegas.EventGraph.EventField.Action
          (outputLayout (.sample name fresh law next) event),
          (decodeEventAction (.sample name fresh law next) event action).map
              sourceActionOwner =
            eventOwner? (.sample name fresh law next) event)
        (fun _ => rfl) (fun tail action => decodeEventAction_owner next tail action)
        event action
  | _, _, .commit name owner fresh guard next, event, action => by
      refine Fin.cases (motive := fun event =>
        ∀ action : Vegas.EventGraph.EventField.Action
          (outputLayout (.commit name owner fresh guard next) event),
          (decodeEventAction (.commit name owner fresh guard next) event action).map
              sourceActionOwner =
            eventOwner? (.commit name owner fresh guard next) event)
        (fun _ => rfl) (fun tail action => decodeEventAction_owner next tail action)
        event action
  | _, _, .reveal published owner name fresh selected unresolved next, event, action => by
      refine Fin.cases (motive := fun event =>
        ∀ action : Vegas.EventGraph.EventField.Action
          (outputLayout
            (.reveal published owner name fresh selected unresolved next) event),
          (decodeEventAction
              (.reveal published owner name fresh selected unresolved next) event action).map
              sourceActionOwner =
            eventOwner?
              (.reveal published owner name fresh selected unresolved next) event)
        (fun _ => rfl) (fun tail action => decodeEventAction_owner next tail action)
        event action

/-- Decode actual strategic decisions in chronological order. Mechanical
completions contribute no fabricated source action. -/
def decodeCompletions {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (history : List (toInformationGraph program).Completion) :
    List (OwnAction Player L) :=
  history.filterMap fun completion =>
    completion.decision.bind (decodeEventAction program completion.event)

@[simp] theorem decodeCompletions_nil {Γ : SourceCtx Player L}
    {openNames : Finset VarId} (program : SourceProgram Player L Γ openNames) :
    decodeCompletions program [] = [] := rfl

@[simp] theorem decodeCompletions_append {Γ : SourceCtx Player L}
    {openNames : Finset VarId} (program : SourceProgram Player L Γ openNames)
    (left right : List (toInformationGraph program).Completion) :
    decodeCompletions program (left ++ right) =
      decodeCompletions program left ++ decodeCompletions program right := by
  simp [decodeCompletions, List.filterMap_append]

/-- Compile one source policy into a table indexed by every event in the
current source suffix. The complete record of disqualifications is retained, and
own recall contains only actual decoded decisions. -/
def compilePolicyTable {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L} :
    {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) →
    (refs : ContextRefs layout Γ) →
    (outputs : ∀ event, Vegas.EventGraph.FieldRef layout
      (outputLayout program event)) →
    (who : Player) → BehavioralPolicy who program →
    (event : Fin (eventCount program)) → Vegas.EventGraph.Store layout →
    Disqualifications Player → List (OwnAction Player L) →
      PMF (Vegas.EventGraph.EventField.Action (outputLayout program event))
  | _, _, .ret _, _, _, _, _, event, _, _, _ => nomatch event
  | _, _, .sample name fresh law next, refs, outputs,
      who, policy, event, store, disqualifications, history =>
      let headRef : Vegas.EventGraph.FieldRef layout (.publicData _) := by
        simpa [outputLayout, eventCount] using
          outputs ⟨0, by simp [eventCount]⟩
      Fin.cases (fun _ _ _ => PMF.pure PUnit.unit)
        (compilePolicyTable next (refs.cons headRef)
          (fun tail => outputs (Fin.succ tail)) who policy) event store disqualifications history
  | _, _, .commit (payload := payload) name owner fresh guard next, refs,
      outputs, who, policy, event, store, disqualifications, history =>
      let headRef : Vegas.EventGraph.FieldRef layout (.binding owner payload) := by
        simpa [outputLayout, eventCount] using
          outputs ⟨0, by simp [eventCount]⟩
      Fin.cases
        (fun store disqualifications history =>
          if inactive : who ∈ disqualifications.disqualified then PMF.pure none
          else if same : owner = who then
            match decodeObservation? who refs store with
            | some observation => policy.1 same ⟨observation, disqualifications, history⟩ inactive
            | none => PMF.pure none
          else PMF.pure none)
        (compilePolicyTable next (refs.cons headRef)
          (fun tail => outputs (Fin.succ tail)) who policy.2) event store disqualifications history
  | Γ, _, .reveal (payload := payload) published owner name fresh selected unresolved
      next, refs, outputs, who, policy, event, store, disqualifications, history =>
      let headRef : Vegas.EventGraph.FieldRef layout (.publication payload) := by
        simpa [outputLayout, eventCount] using
          outputs ⟨0, by simp [eventCount]⟩
      Fin.cases
        (fun store disqualifications history =>
          if inactive : who ∈ disqualifications.disqualified then PMF.pure false
          else if same : owner = who then
            match decodeObservation? who refs store with
            | some observation => policy.1 same ⟨observation, disqualifications, history⟩ inactive
            | none => PMF.pure true
          else PMF.pure false)
        (compilePolicyTable next (refs.cons headRef)
          (fun tail => outputs (Fin.succ tail)) who policy.2) event store disqualifications history

/-- At an active decoded commit observation, the compiled head kernel is exactly
the source kernel. -/
theorem compilePolicyTable_commit_of_decode {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    {name : VarId} {owner who : Player} {payload : L.Ty}
    {fresh : name ∉ Γ.map Prod.fst}
    {guard : SourceGuard L Γ owner name payload}
    {next : SourceProgram Player L ((name, .commitment owner payload) :: Γ)
      (insert name openNames)}
    (refs : ContextRefs layout Γ)
    (outputs : ∀ event, Vegas.EventGraph.FieldRef layout
      (outputLayout (.commit (payload := payload) name owner fresh guard next) event))
    (policy : BehavioralPolicy who
      (.commit (payload := payload) name owner fresh guard next))
    (same : owner = who) (store : Vegas.EventGraph.Store layout)
    (disqualifications : Disqualifications Player) (active : who ∉ disqualifications.disqualified)
    (history : List (OwnAction Player L)) (observation : SourceObservation L who Γ)
    (decoded : decodeObservation? who refs store = some observation) :
    compilePolicyTable (.commit (payload := payload) name owner fresh guard next)
        refs outputs who policy
        ⟨0, Nat.zero_lt_succ (eventCount next)⟩ store disqualifications history =
      policy.1 same ⟨observation, disqualifications, history⟩ active := by
  change (if inactive : who ∈ disqualifications.disqualified then PMF.pure none
    else if same' : owner = who then
      match decodeObservation? who refs store with
      | some observation =>
          policy.1 same' ⟨observation, disqualifications, history⟩ inactive
      | none => PMF.pure none
    else PMF.pure none) = _
  simp [same, decoded, active]

/-- At an active decoded reveal observation, the compiled head kernel is exactly
the source disclosure kernel. -/
theorem compilePolicyTable_reveal_of_decode {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    {published name : VarId} {owner who : Player} {payload : L.Ty}
    {fresh : published ∉ Γ.map Prod.fst}
    {selected : HasVar Γ name (.commitment owner payload)} {unresolved : name ∈ openNames}
    {next : SourceProgram Player L ((published, .publication payload) :: Γ)
      (openNames.erase name)}
    (refs : ContextRefs layout Γ)
    (outputs : ∀ event, Vegas.EventGraph.FieldRef layout
      (outputLayout (.reveal (payload := payload) published owner name fresh selected
        unresolved next) event))
    (policy : BehavioralPolicy who
      (.reveal (payload := payload) published owner name fresh selected unresolved next))
    (same : owner = who) (store : Vegas.EventGraph.Store layout)
    (disqualifications : Disqualifications Player) (active : who ∉ disqualifications.disqualified)
    (history : List (OwnAction Player L)) (observation : SourceObservation L who Γ)
    (decoded : decodeObservation? who refs store = some observation) :
    compilePolicyTable
        (.reveal (payload := payload) published owner name fresh selected unresolved next)
        refs outputs who policy
        ⟨0, Nat.zero_lt_succ (eventCount next)⟩ store disqualifications history =
      policy.1 same ⟨observation, disqualifications, history⟩ active := by
  change (if inactive : who ∈ disqualifications.disqualified then PMF.pure false
    else if same' : owner = who then
      match decodeObservation? who refs store with
      | some observation => policy.1 same' ⟨observation, disqualifications, history⟩ inactive
      | none => PMF.pure true
    else PMF.pure false) = _
  simp [same, decoded, active]

/-- An active reveal view that cannot be decoded attempts the opening; the ledger sends
it only when the owner's own stored commitment opens. -/
theorem compilePolicyTable_reveal_of_decode_none {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    {published name : VarId} {owner who : Player} {payload : L.Ty}
    {fresh : published ∉ Γ.map Prod.fst}
    {selected : HasVar Γ name (.commitment owner payload)} {unresolved : name ∈ openNames}
    {next : SourceProgram Player L ((published, .publication payload) :: Γ)
      (openNames.erase name)}
    (refs : ContextRefs layout Γ)
    (outputs : ∀ event, Vegas.EventGraph.FieldRef layout
      (outputLayout (.reveal (payload := payload) published owner name fresh selected
        unresolved next) event))
    (policy : BehavioralPolicy who
      (.reveal (payload := payload) published owner name fresh selected unresolved next))
    (same : owner = who) (store : Vegas.EventGraph.Store layout)
    (disqualifications : Disqualifications Player) (active : who ∉ disqualifications.disqualified)
    (history : List (OwnAction Player L))
    (decoded : decodeObservation? who refs store = none) :
    compilePolicyTable
        (.reveal (payload := payload) published owner name fresh selected unresolved next)
        refs outputs who policy
        ⟨0, Nat.zero_lt_succ (eventCount next)⟩ store disqualifications history =
      PMF.pure true := by
  change (if inactive : who ∈ disqualifications.disqualified then PMF.pure false
    else if same' : owner = who then
      match decodeObservation? who refs store with
      | some observation => policy.1 same' ⟨observation, disqualifications, history⟩ inactive
      | none => PMF.pure true
    else PMF.pure false) = _
  simp [same, decoded, active]

/-- Compile one source policy to the actual behavioral-policy interface of the
assembled ideal event graph. -/
def compileEventPolicy {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (who : Player)
    (policy : BehavioralPolicy who program) :
    (toInformationGraph program).BehavioralPolicy who :=
  fun event _actor observation _active =>
    compilePolicyTable program
      (ContextRefs.initial Γ (outputLayout program))
      (outputRef program) who policy event observation.store observation.disqualifications
      (decodeCompletions program observation.ownActions)

/-- Compile a complete source behavioral profile playerwise. -/
def compileEventProfile {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (profile : BehavioralProfile program) :
    (toInformationGraph program).BehavioralProfile :=
  fun who => compileEventPolicy program who (profile who)

end Vegas
