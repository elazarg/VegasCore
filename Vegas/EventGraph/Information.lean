module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Execution

@[expose] public section

/-! # Event-graph information projections

Actual observations retain chronological completion metadata and a player's
original supplied actions. Store projections hide foreign bindings without
hiding public data or publication results. Logical decision schemas are a
separate, smaller interface used by prescribed policy compilers.
-/

noncomputable section

namespace Vegas

/-- Public graph observations depend only on immutable input and output layouts. -/
structure EventPublicObservation {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
    {inputCount eventCount : Nat}
    (inputs : Fin inputCount → EventGraph.EventField Player L)
    (outputs : Fin eventCount → EventGraph.EventField Player L) where
  completionOrder : List (Fin eventCount)
  store : EventGraph.Store (EventGraph.fieldLayout inputs outputs)
  defaults : DefaultHistory Player

/-- A player's data view has no dependency-order index. -/
structure EventPlayerObservation {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
    {inputCount eventCount : Nat}
    (inputs : Fin inputCount → EventGraph.EventField Player L)
    (outputs : Fin eventCount → EventGraph.EventField Player L) (who : Player) where
  completionOrder : List (Fin eventCount)
  store : EventGraph.Store (EventGraph.fieldLayout inputs outputs)
  ownActions : List (EventCompletion outputs)
  defaults : DefaultHistory Player

namespace EventPublicObservation

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L] {inputCount eventCount : Nat}
  {inputs : Fin inputCount → EventGraph.EventField Player L}
  {outputs : Fin eventCount → EventGraph.EventField Player L}

@[ext] theorem ext {left right : EventPublicObservation inputs outputs}
    (completionOrder : left.completionOrder = right.completionOrder)
    (store : left.store = right.store) (defaults : left.defaults = right.defaults) :
    left = right := by
  cases left
  cases right
  cases completionOrder
  cases store
  cases defaults
  rfl

/-- The scheduler's default set is derived from the complete public log. -/
def defaulted [DecidableEq Player] (observation : EventPublicObservation inputs outputs) :
    Finset Player := observation.defaults.defaulted

end EventPublicObservation

namespace EventPlayerObservation

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L] {inputCount eventCount : Nat}
  {inputs : Fin inputCount → EventGraph.EventField Player L}
  {outputs : Fin eventCount → EventGraph.EventField Player L} {who : Player}

@[ext] theorem ext {left right : EventPlayerObservation inputs outputs who}
    (completionOrder : left.completionOrder = right.completionOrder)
    (store : left.store = right.store) (ownActions : left.ownActions = right.ownActions)
    (defaults : left.defaults = right.defaults) : left = right := by
  cases left
  cases right
  cases completionOrder
  cases store
  cases ownActions
  cases defaults
  rfl

/-- The player's default set is derived from the same complete public log. -/
def defaulted [DecidableEq Player] (observation : EventPlayerObservation inputs outputs who) :
    Finset Player := observation.defaults.defaulted

end EventPlayerObservation

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

namespace EventGraph

namespace EventField

/-- Public fields and the player's own private inputs and bindings are visible. -/
def VisibleTo (who : Player) : EventField Player L → Prop
  | .publicData _ | .publication _ => True
  | .binding owner _ | .privateInput owner _ => owner = who

/-- Fields visible to a public scheduler. -/
def IsPublic : EventField Player L → Prop
  | .publicData _ | .publication _ => True
  | .binding _ _ | .privateInput _ _ => False

instance (who : Player) (field : EventField Player L) : Decidable (field.VisibleTo who) := by
  cases field <;> simp only [VisibleTo] <;> infer_instance

instance (field : EventField Player L) : Decidable field.IsPublic := by
  cases field <;> simp only [IsPublic] <;> infer_instance

end EventField

variable (graph : Vegas.EventGraph Player L)

/-- The player owning a strategic event. Samples have no player owner. -/
def actor? (event : graph.EventId) : Option Player :=
  EventCode.actor (graph.nodes event)

/-- Whether a field is visible to a given player. -/
def fieldVisibleTo (who : Player) (field : graph.Field) : Prop :=
  (graph.layout field).VisibleTo who

/-- Whether a field is public. -/
def fieldPublic (field : graph.Field) : Prop :=
  (graph.layout field).IsPublic

instance (who : Player) (field : graph.Field) : Decidable (graph.fieldVisibleTo who field) :=
  by unfold fieldVisibleTo; infer_instance

instance (field : graph.Field) : Decidable (graph.fieldPublic field) :=
  by unfold fieldPublic; infer_instance

/-- Mask a store to public fields and the player's own private inputs and bindings. -/
def playerStore (who : Player) (store : EventGraph.Store graph.layout) :
    EventGraph.Store graph.layout :=
  fun field => if graph.fieldVisibleTo who field then store field else none

/-- Mask a partial store to public fields only. -/
def publicStore (store : EventGraph.Store graph.layout) : EventGraph.Store graph.layout :=
  fun field => if graph.fieldPublic field then store field else none

@[simp] theorem playerStore_of_visible (who : Player) (store : EventGraph.Store graph.layout)
    (field : graph.Field) (visible : graph.fieldVisibleTo who field) :
    graph.playerStore who store field = store field := by
  simp [playerStore, visible]

@[simp] theorem playerStore_of_hidden (who : Player) (store : EventGraph.Store graph.layout)
    (field : graph.Field) (hidden : ¬ graph.fieldVisibleTo who field) :
    graph.playerStore who store field = none := by
  simp [playerStore, hidden]

omit [DecidableEq Player] in
@[simp] theorem publicStore_of_public (store : EventGraph.Store graph.layout)
    (field : graph.Field) (isPublic : graph.fieldPublic field) :
    graph.publicStore store field = store field := by
  simp [publicStore, isPublic]

omit [DecidableEq Player] in
@[simp] theorem publicStore_of_private (store : EventGraph.Store graph.layout)
    (field : graph.Field) (isPrivate : ¬ graph.fieldPublic field) :
    graph.publicStore store field = none := by
  simp [publicStore, isPrivate]

/-- Player projections depend only on fields visible to that player. -/
theorem playerStore_congr (who : Player) (left right : EventGraph.Store graph.layout)
    (agree : ∀ field, graph.fieldVisibleTo who field → left field = right field) :
    graph.playerStore who left = graph.playerStore who right := by
  funext field
  by_cases visible : graph.fieldVisibleTo who field
  · simp [playerStore, visible, agree field visible]
  · simp [playerStore, visible]

omit [DecidableEq Player] in
/-- Scheduler projections depend only on public fields. -/
theorem publicStore_congr (left right : EventGraph.Store graph.layout)
    (agree : ∀ field, graph.fieldPublic field → left field = right field) :
    graph.publicStore left = graph.publicStore right := by
  funext field
  by_cases isPublic : graph.fieldPublic field
  · simp [publicStore, isPublic, agree field isPublic]
  · simp [publicStore, isPublic]

/-- A typed reference to a player-visible field reads the same value from the
player's actual masked observation as from the semantic store. -/
theorem FieldRef.get?_playerStore {graph : Vegas.EventGraph Player L}
    {kind : EventField Player L} (ref : FieldRef graph.layout kind)
    (who : Player) (store : EventGraph.Store graph.layout) (visible : kind.VisibleTo who) :
    ref.get? (graph.playerStore who store) = ref.get? store := by
  apply ref.get?_congr
  apply graph.playerStore_of_visible
  change (graph.layout ref.field).VisibleTo who
  rw [ref.layout_eq]
  exact visible

/-- Chronological actions supplied by one player. Filtering retains the
dependent action itself, rather than attempting to reconstruct it from the
event's possibly failed output. -/
def ownCompletions (who : Player) (history : List graph.Completion) :
    List graph.Completion :=
  history.filter fun completion =>
    graph.actor? completion.event = some who ∧ completion.decision.isSome

/-- Completing a field hidden from a player leaves that player's entire store
projection unchanged. The public completion order still changes. -/
theorem playerStore_complete_of_hidden (who : Player) (config : graph.Config)
    (event : graph.EventId) (ready : config.cut.Ready event)
    (action : graph.Action event) (value : (graph.outputLayout event).Value)
    (hidden : ¬ graph.fieldVisibleTo who (.inr event)) :
    graph.playerStore who (config.complete event ready action value).store =
      graph.playerStore who config.store := by
  funext field
  by_cases visible : graph.fieldVisibleTo who field
  · simp only [playerStore, ite_eq_left visible]
    cases field with
    | inl input => rfl
    | inr query =>
        have different : query ≠ event := by
          intro same
          subst query
          exact hidden visible
        exact config.complete_output_of_ne event query ready action value different
  · simp only [playerStore, ite_eq_right visible]

/-- Another actor's completion does not change the player's original-action
recall, regardless of the result written by that event. -/
theorem ownCompletions_complete_of_not_actor (who : Player) (config : graph.Config)
    (event : graph.EventId) (ready : config.cut.Ready event)
    (action : graph.Action event) (value : (graph.outputLayout event).Value)
    (notOwned : graph.actor? event ≠ some who) :
    graph.ownCompletions who (config.complete event ready action value).history =
      graph.ownCompletions who config.history := by
  simp [Config.complete_history, ownCompletions, EventGraph.completion, notOwned]

/-- Public observations use the graph's immutable layouts. -/
abbrev PublicObservation := EventPublicObservation graph.inputLayout graph.outputLayout

/-- Player observations use the same layouts and the observing player's identity. -/
abbrev PlayerObservation (who : Player) :=
  EventPlayerObservation graph.inputLayout graph.outputLayout who

/-- Actual public observation of a coherent execution configuration. -/
def publicObserve (config : graph.Config) : graph.PublicObservation where
  completionOrder := config.history.map EventCompletion.event
  store := graph.publicStore config.store
  defaults := config.defaults

/-- Actual player observation of a coherent execution configuration. -/
def playerObserve (who : Player) (config : graph.Config) : graph.PlayerObservation who where
  completionOrder := config.history.map EventCompletion.event
  store := graph.playerStore who config.store
  ownActions := graph.ownCompletions who config.history
  defaults := config.defaults

omit [DecidableEq Player] in
@[simp] theorem publicObserve_completionOrder (config : graph.Config) :
    (graph.publicObserve config).completionOrder = config.history.map EventCompletion.event := rfl

@[simp] theorem playerObserve_completionOrder (who : Player) (config : graph.Config) :
    (graph.playerObserve who config).completionOrder =
      config.history.map EventCompletion.event := rfl

@[simp] theorem playerObserve_ownActions (who : Player) (config : graph.Config) :
    (graph.playerObserve who config).ownActions = graph.ownCompletions who config.history := rfl

/-- A declared logical decision interface. It deliberately omits actual
completion-order metadata. -/
structure LogicalSchema where
  fields : graph.EventId → Finset graph.Field
  ownHistory : graph.EventId → List graph.EventId

/-- Restrict a partial store to a declared finite field set. -/
def restrictStore (fields : Finset graph.Field) (store : EventGraph.Store graph.layout) :
    EventGraph.Store graph.layout :=
  fun field => if field ∈ fields then store field else none

/-- Select the supplied own actions declared by one decision schema, preserving
their actual chronological order and their dependent action payloads. -/
def declaredOwnActions (schema : graph.LogicalSchema) (event : graph.EventId)
    (history : List graph.Completion) : List graph.Completion :=
  history.filter fun completion => completion.event ∈ schema.ownHistory event

/-- The logical observation consumed by a prescribed policy compiler. -/
structure LogicalObservation where
  store : EventGraph.Store graph.layout
  ownActions : List graph.Completion
  defaults : DefaultHistory Player

/-- Project an actual player observation to a declared logical interface. -/
def logicalObserve (schema : graph.LogicalSchema) (event : graph.EventId)
    (who : Player) (observation : graph.PlayerObservation who) :
    graph.LogicalObservation where
  store := graph.restrictStore (schema.fields event) observation.store
  ownActions := graph.declaredOwnActions schema event observation.ownActions
  defaults := observation.defaults

/-- Availability of a graph field at a completed cut. Inputs are initially
available; an output is available exactly when its producer is complete. -/
def FieldAvailable (cut : graph.order.Cut) : graph.Field → Prop
  | .inl _ => True
  | .inr producer => producer ∈ cut.completed

instance (cut : graph.order.Cut) (field : graph.Field) :
    Decidable (graph.FieldAvailable cut field) := by
  cases field <;> simp only [FieldAvailable] <;> infer_instance

omit [DecidableEq Player] in
/-- Configuration stores have exactly the field domain described by their
completed cut. -/
theorem Config.store_isSome_iff_fieldAvailable (config : graph.Config)
    (field : graph.Field) :
    (config.store field).isSome ↔ graph.FieldAvailable config.cut field := by
  cases field with
  | inl input => simp [Config.store, FieldAvailable]
  | inr event => simpa [Config.store, FieldAvailable] using config.output_available event

/-- All fields actually visible to a player at a cut. -/
def visibleFields (who : Player) (cut : graph.order.Cut) : Finset graph.Field :=
  Finset.univ.filter fun field =>
    graph.FieldAvailable cut field ∧ graph.fieldVisibleTo who field

/-- Completed strategic events owned by a player. -/
def completedOwnEvents (who : Player) (cut : graph.order.Cut) :
    Finset graph.EventId :=
  cut.completed.filter fun event => graph.actor? event = some who

/-- A source-independent information certificate for logical decision schemas.
It rules out early public or same-owner information at every ready strategic
cut, while allowing foreign hidden bindings and chronological metadata to vary. -/
structure InformationDiscipline (schema : graph.LogicalSchema) : Prop where
  fields_visible : ∀ event who,
    graph.actor? event = some who → ∀ field, field ∈ schema.fields event →
      graph.fieldVisibleTo who field
  fields_causal : ∀ event field, field ∈ schema.fields event →
    match field with
    | .inl _ => True
    | .inr producer => producer ∈ graph.order.predecessors event
  ready_fields_exact : ∀ cut event who,
    cut.Ready event → graph.actor? event = some who →
      graph.visibleFields who cut = schema.fields event
  own_history_ranked : ∀ event, (schema.ownHistory event).Pairwise fun left right =>
    left.val < right.val
  own_history_owned : ∀ event who,
    graph.actor? event = some who → ∀ prior, prior ∈ schema.ownHistory event →
      graph.actor? prior = some who
  own_history_causal : ∀ event prior, prior ∈ schema.ownHistory event →
    prior ∈ graph.order.predecessors event
  ready_own_history_exact : ∀ cut event who,
    cut.Ready event → graph.actor? event = some who →
      (schema.ownHistory event).toFinset = graph.completedOwnEvents who cut
  same_owner_ordered : ∀ {earlier later who}, earlier.val < later.val →
    graph.actor? earlier = some who → graph.actor? later = some who →
      earlier ∈ graph.order.predecessors later

variable {graph} {schema : graph.LogicalSchema}

namespace InformationDiscipline

end InformationDiscipline

end EventGraph

end Vegas

namespace Vegas.EventGraph

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Logical policy observations retain the same public default history. -/
def LogicalObservation.defaulted [DecidableEq Player]
    (observation : graph.LogicalObservation) : Finset Player :=
  observation.defaults.defaulted

/-- Public observation retains every completed instruction's default event. -/
@[simp] theorem publicObserve_defaults (config : graph.Config) :
    (graph.publicObserve config).defaults = config.defaults := rfl

/-- Every player receives the authoritative public default history. -/
@[simp] theorem playerObserve_defaults [DecidableEq Player] (who : Player)
    (config : graph.Config) :
    (graph.playerObserve who config).defaults = config.defaults := rfl

/-- Logical projection does not erase any public default information. -/
@[simp] theorem logicalObserve_defaults (schema : graph.LogicalSchema)
    (event : graph.EventId) (who : Player) (observation : graph.PlayerObservation who) :
    (graph.logicalObserve schema event who observation).defaults = observation.defaults := rfl

@[simp] theorem publicObserve_defaulted [DecidableEq Player] (config : graph.Config) :
    (graph.publicObserve config).defaulted = config.defaulted := rfl

@[simp] theorem playerObserve_defaulted [DecidableEq Player] (who : Player)
    (config : graph.Config) :
    (graph.playerObserve who config).defaulted = config.defaulted := rfl

@[simp] theorem logicalObserve_defaulted [DecidableEq Player] (schema : graph.LogicalSchema)
    (event : graph.EventId) (who : Player) (observation : graph.PlayerObservation who) :
    (graph.logicalObserve schema event who observation).defaulted = observation.defaulted := rfl

/-- Own recall contains precisely actual decisions at the player's completed events. -/
@[simp] theorem mem_ownCompletions [DecidableEq Player] (who : Player)
    (history : List graph.Completion) (completion : graph.Completion) :
    completion ∈ graph.ownCompletions who history ↔
      completion ∈ history ∧ graph.actor? completion.event = some who ∧
        completion.decision.isSome := by
  simp [ownCompletions]

end Vegas.EventGraph
