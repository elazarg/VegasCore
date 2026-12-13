module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CanonicalOutcomePublication
public import Vegas.Pending.EffectiveAction

@[expose] public section

/-! # Publication policies that follow the acceptance test -/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- An active owner opens a publication exactly when it would be accepted at the current store. -/
def OpensAcceptedPublications (reference : graph.BehavioralProfile) : Prop :=
  ∀ (config : graph.Config) (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks),
    nodeView graph event = .resolve owner payload binding checks outputEq codeEq →
    ∀ (actor : graph.actor? event = some owner)
      (active : owner ∉ (graph.playerObserve owner config).defaulted),
      reference owner event actor (graph.playerObserve owner config) active =
        PMF.pure (cast (congrArg EventField.Action outputEq.symm)
          (openingAccepted event config.store))

/-- Effective opening satisfies the full-store acceptance test using the owner's observation. -/
theorem effectiveOpening_opensAccepted (base : graph.BehavioralProfile) :
    OpensAcceptedPublications (effectiveOpening base) := by
  intro config event owner payload binding checks outputEq codeEq node actor active
  rw [effectiveOpening_of_resolve base node actor]
  change PMF.pure (cast _ (openingAccepted event (graph.playerStore owner config.store))) = _
  rw [openingAccepted_playerStore event actor]

/-- The acceptance test has all its inputs and yields the specified Boolean. -/
def OpeningVerdict (result : Bool) (config : graph.Config) (event : graph.EventId) : Prop :=
  (∀ field ∈ (graph.nodes event).readFields, (config.store field).isSome) ∧
    openingAccepted event config.store = result

omit [DecidableEq Player] in
/-- Once the read fields are stored, both acceptance and rejection persist. -/
theorem OpeningVerdict.keep {result : Bool} {before after : graph.Config} {event : graph.EventId}
    (kept : ∀ field value, before.store field = some value → after.store field = some value)
    (verdict : OpeningVerdict result before event) : OpeningVerdict result after event := by
  have agree : Store.AgreeOn after.store before.store (graph.nodes event).readFields := by
    intro field read
    obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (verdict.1 field read)
    rw [kept field value stored, stored]
  exact ⟨fun field read => by rw [agree field read]; exact verdict.1 field read,
    (openingAccepted_congr event agree).trans verdict.2⟩

omit [DecidableEq Player] in
/-- An accepted opening's binding holds a value. -/
theorem bindingHolds_of_openingAccepted (config : graph.Config)
    (event : graph.EventId)
    (accepted : openingAccepted event config.store = true) : BindingHolds config event := by
  unfold BindingHolds
  unfold openingAccepted at accepted
  cases view : nodeView graph event with
  | resolve owner payload binding checks outputEq codeEq =>
      rw [view] at accepted
      dsimp only at accepted ⊢
      cases bound : binding.get? config.store with
      | none => simp [EventCode.resolveOutput?, bound] at accepted
      | some result =>
          cases result with
          | success value => exact ⟨value, rfl⟩
          | failure =>
              exfalso
              cases checked : GuardCheck.allAccepted? checks config.store .failure with
              | none => simp [EventCode.resolveOutput?, bound, checked] at accepted
              | some passed =>
                  cases passed <;>
                    simp [EventCode.resolveOutput?, bound, checked] at accepted
  | bind => trivial
  | sample => trivial

omit [DecidableEq Player] in
/-- A publication whose binding holds a value can be opened. -/
theorem effectiveAction_of_bindingHolds (config : graph.Config)
    (event : graph.EventId)
    (publication : (graph.outputLayout event).IsPublication)
    (holds : BindingHolds config event) :
    EffectiveAction config event (EventField.openAction _ publication) := by
  unfold BindingHolds at holds
  unfold EffectiveAction
  cases view : nodeView graph event with
  | resolve owner payload binding checks outputEq codeEq =>
      rw [view] at holds
      exact fun _ => holds
  | bind owner payload outputEq codeEq => trivial
  | sample payload law outputEq codeEq => trivial

/-- A publication policy opens a ready binding unless an exception applies.
The exception persists as the store grows. -/
structure PublicationRule (reference : graph.BehavioralProfile) where
  exempt : graph.Config → graph.EventId → Prop
  keep : ∀ {before after : graph.Config} {event : graph.EventId},
    (∀ field value, before.store field = some value → after.store field = some value) →
    exempt before event → exempt after event
  opens : ∀ (config : graph.Config) (event : graph.EventId) (owner : Player)
    (actor : graph.actor? event = some owner)
    (publication : (graph.outputLayout event).IsPublication)
    (active : owner ∉ config.defaulted), config.cut.Ready event →
      exempt config event ∨ (BindingHolds config event ∧
        reference owner event actor (graph.playerObserve owner config) active =
          PMF.pure (EventField.openAction _ publication))

/-- Always opening permits silence only when the binding itself failed. -/
def OpensPublications.publicationRule {reference : graph.BehavioralProfile}
    (opens : OpensPublications reference) : PublicationRule reference where
  exempt := BindingFails
  keep kept failed := BindingFails.keep kept failed
  opens config event owner actor publication active ready := by
    rcases bindingHolds_or_fails config event ready publication with holds | failed
    · exact Or.inr ⟨holds, opens config event owner actor publication active⟩
    · exact Or.inl failed

/-- An effective opening is required precisely when the ready publication
would be accepted. -/
def OpensAcceptedPublications.publicationRule {reference : graph.BehavioralProfile}
    (decides : OpensAcceptedPublications reference) : PublicationRule reference where
  exempt := OpeningVerdict false
  keep := fun kept rejected => OpeningVerdict.keep kept rejected
  opens config event owner owned publication active ready := by
    obtain ⟨actorName, payload, binding, checks, outputEq, codeEq, node⟩ :=
      exists_resolve_of_publication publication
    have actorSame : actorName = owner :=
      Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
    subst actorName
    cases acceptedEq : openingAccepted event config.store
    · exact Or.inl ⟨fun field read => config.read_available ready read, acceptedEq⟩
    refine Or.inr ⟨bindingHolds_of_openingAccepted config event acceptedEq, ?_⟩
    rw [decides config event owner payload binding checks outputEq codeEq node owned active,
      acceptedEq, openAction_eq_cast_true outputEq publication]

end Vegas.EventGraphRuntime
