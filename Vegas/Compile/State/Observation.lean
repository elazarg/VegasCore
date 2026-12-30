module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Evaluation
public import Vegas.EventGraph.Information.Basic
public import Vegas.Foundation.PartialEnvironment

@[expose] public section

/-! # Source observations decoded from event-graph stores

The decoder is partial because an arbitrary graph observation need not contain
the fields required by a source decision point. It never manufactures a source
value: missing bindings, public variables, or publication fields produce `none`.
Foreign private variables remain intentionally hidden.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

namespace ContextRefs

/-- Restrict source-variable references past one context head. -/
def tail {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {name : VarId} {kind : VarTy Player L} {Γ : SourceCtx Player L}
    (refs : ContextRefs layout ((name, kind) :: Γ)) : ContextRefs layout Γ where
  get source := refs.get (.there source)

end ContextRefs

/-- Source variables whose graph fields are visible to one player. -/
def varVisibleTo (who : Player) : VarTy Player L → Prop
  | .publicData _ | .publication _ => True
  | .commitment owner _ | .privateInput owner _ => owner = who

instance (who : Player) (kind : VarTy Player L) : Decidable (varVisibleTo who kind) := by
  cases kind <;> simp only [varVisibleTo] <;> infer_instance

/-- What `who` learns from the field of one variable. The outer option is `none` when a
field that `who` should see is missing. A foreign private variable reads as hidden. -/
def readObservationVar? {Field : Type} {layout : Field → Vegas.EventGraph.EventField Player L}
    (who : Player) (store : Vegas.EventGraph.Store layout) :
    {kind : VarTy Player L} → Vegas.EventGraph.FieldRef layout (varField kind) →
      Option (SourceObservationVal L kind)
  | .publicData _, ref => ref.get? store
  | .publication _, ref => ref.get? store
  | .commitment owner _, ref =>
      if owner = who then (ref.get? store).map some else some none
  | .privateInput owner _, ref =>
      if owner = who then (ref.get? store).map some else some none

/-- Decode exactly the source observation visible to `who` at one compiler
prefix. The outer option records malformed or unavailable graph views. -/
def decodeObservation? {Field : Type} {layout : Field → Vegas.EventGraph.EventField Player L}
    (who : Player) {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ)
    (store : Vegas.EventGraph.Store layout) : Option (SourceObservation L who Γ) :=
  (PartialEnvironment.collect? (fun _ _ => True) Γ
    (fun source _ => readObservationVar? who store (refs.get source))).map
      (fun get => ⟨fun _ _ source => get source trivial⟩)

omit R in
/-- A decoded observation holds what each variable reads. -/
theorem readObservationVar?_of_decoded {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L} {Γ : SourceCtx Player L}
    (who : Player) (refs : ContextRefs layout Γ) (store : Vegas.EventGraph.Store layout)
    {observation : SourceObservation L who Γ}
    (decoded : decodeObservation? who refs store = some observation)
    {name : VarId} {kind : VarTy Player L} (source : HasVar Γ name kind) :
    readObservationVar? who store (refs.get source) = some (observation.vars.get source) := by
  obtain ⟨values, collected, rfl⟩ := Option.map_eq_some_iff.mp decoded
  exact PartialEnvironment.lookup_of_some _ Γ _ values collected source trivial

omit R in
/-- The decoder succeeds when every visible variable is available. -/
theorem exists_decodeObservation_of_available {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L} {Γ : SourceCtx Player L}
    (who : Player) (refs : ContextRefs layout Γ) (store : Vegas.EventGraph.Store layout)
    (available : ∀ {name kind} (source : HasVar Γ name kind), varVisibleTo who kind →
      ((refs.get source).get? store).isSome = true) :
    ∃ observation, decodeObservation? who refs store = some observation := by
  rw [← Option.isSome_iff_exists, decodeObservation?, Option.isSome_map]
  refine (PartialEnvironment.isSome_iff _ Γ _).mpr fun {name kind} source _ => ?_
  cases kind with
  | publicData payload | publication payload => exact available source trivial
  | commitment owner payload | privateInput owner payload =>
      by_cases same : owner = who
      · simpa [readObservationVar?, same] using available source same
      · simp [readObservationVar?, same]

omit R in
theorem decodeObservation?_congr_of_visible {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L} {Γ : SourceCtx Player L}
    (who : Player) (refs : ContextRefs layout Γ) (left right : Vegas.EventGraph.Store layout)
    (agree : ∀ {name kind} (source : HasVar Γ name kind), varVisibleTo who kind →
      (refs.get source).get? left = (refs.get source).get? right) :
    decodeObservation? who refs left = decodeObservation? who refs right := by
  unfold decodeObservation?
  congr 1
  apply PartialEnvironment.congr
  intro name kind source _
  cases kind with
  | publicData payload | publication payload => exact agree source trivial
  | commitment owner payload | privateInput owner payload =>
      by_cases same : owner = who
      · simp only [readObservationVar?, ite_eq_left same]
        rw [agree source same]
      · simp [readObservationVar?, same]

/-- Decoding depends only on public fields and `who`'s own inputs and bindings. It can
therefore consume an actual masked player observation without recovering any
foreign private value. -/
theorem decodeObservation?_playerStore {graph : Vegas.EventGraph Player L}
    (who : Player) : {Γ : SourceCtx Player L} →
    (refs : ContextRefs graph.layout Γ) →
    (store : Vegas.EventGraph.Store graph.layout) →
    decodeObservation? who refs (graph.playerStore who store) =
      decodeObservation? who refs store := by
  intro Γ refs store
  apply decodeObservation?_congr_of_visible
  intro name kind source visible
  apply (refs.get source).get?_playerStore
  cases kind with
  | publicData payload | publication payload => trivial
  | commitment owner payload | privateInput owner payload => exact visible

omit R in
/-- Agreement on the variables a player can see makes that player's decoder exact:
the decoder never reads a variable hidden from the player. -/
theorem decodeObservation?_eq_some_of_visible {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ) (who : Player)
    (state : State L Γ) (store : Vegas.EventGraph.Store layout)
    (refsAgree : ∀ {name kind} (source : HasVar Γ name kind), varVisibleTo who kind →
      (refs.get source).get? store = some (varValue (state.get source))) :
    decodeObservation? who refs store = some (sourceObserve who state) := by
  let values : ∀ {name kind}, HasVar Γ name kind → True → SourceObservationVal L kind :=
    fun source _ => (sourceObserve who state).vars.get source
  have complete : ∀ {name kind} (source : HasVar Γ name kind) (read : True),
      readObservationVar? who store (refs.get source) = some (values source read) := by
    intro name kind source _
    cases kind with
    | publicData payload | publication payload => exact refsAgree source trivial
    | commitment owner payload | privateInput owner payload =>
        by_cases same : owner = who
        · simp [readObservationVar?, values, sourceObserve, Env.get, same, refsAgree source same,
            varValue, Option.map]
        · simp [readObservationVar?, values, sourceObserve, Env.get, same]
  unfold decodeObservation?
  rw [PartialEnvironment.of_some _ Γ _ values complete]
  rfl

omit R in
/-- Typed context agreement makes the partial decoder exact. -/
theorem decodeObservation?_eq_some {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ) (who : Player)
    (state : State L Γ) (store : Vegas.EventGraph.Store layout)
    (refsAgree : refs.Agrees state store) :
    decodeObservation? who refs store = some (sourceObserve who state) := by
  exact decodeObservation?_eq_some_of_visible refs who state store
    (fun source _ => refsAgree source)

/-- Agreement with the semantic store also makes decoding exact on the actual
masked player store. -/
theorem decodeObservation?_playerStore_eq_some {graph : Vegas.EventGraph Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs graph.layout Γ) (who : Player)
    (state : State L Γ) (store : Vegas.EventGraph.Store graph.layout)
    (refsAgree : refs.Agrees state store) :
    decodeObservation? who refs (graph.playerStore who store) =
      some (sourceObserve who state) := by
  rw [decodeObservation?_playerStore]
  exact decodeObservation?_eq_some refs who state store refsAgree

end Vegas
