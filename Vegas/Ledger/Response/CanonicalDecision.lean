module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.DecisionFacts
public import Vegas.Ledger.Contract.PublicState

@[expose] public section

/-! # Prescribed decisions at the audit's canonical slot

The public conformance rule (`freshEnvelope`) expects a commitment of
`who` at the prepared slot numbered by `who`'s completed bindings
(`Vegas.Ledger.PublicView.bindingCount`). The least fresh slot
(`reactiveFreshSlot`) differs from it once a binding of `who` has expired
without a submission. The canonical decision submits at the counted slot when
it is fresh, and otherwise falls back to the least fresh slot, so a deviating
owner still prepares a fresh candidate.
Samples and resolutions are decided as by `clientAction`.

The inclusion window `PublicView.InclusionFitsDeadline` is the public condition
under which a fresh packet, included within `bound event` slots, is included
strictly before the event's deadline.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

open Classical in
/-- The audit's canonical prepared slot of `who` when it is fresh, and the
least fresh prepared slot otherwise. -/
def canonicalFreshSlot (who : Player) (view : PlayerView graph) : Option Nat :=
  if view.candidates (.prepared (view.publicView.bindingCount who)) = .fresh then
    some (view.publicView.bindingCount who) else reactiveFreshSlot view

theorem canonicalFreshSlot_spec (who : Player) (view : PlayerView graph) (serial : Nat)
    (selected : canonicalFreshSlot who view = some serial) :
    view.candidates (.prepared serial) = .fresh := by
  classical
  unfold canonicalFreshSlot at selected
  split at selected
  · rename_i fresh
    cases Option.some.inj selected
    exact fresh
  · exact reactiveFreshSlot_spec view serial selected

theorem canonicalFreshSlot_canonical (who : Player) (view : PlayerView graph)
    (fresh : view.candidates (.prepared (view.publicView.bindingCount who)) = .fresh) :
    canonicalFreshSlot who view = some (view.publicView.bindingCount who) := by
  classical
  unfold canonicalFreshSlot
  simp only [fresh, ↓reduceIte]

/-- Some slot is chosen whenever a fresh slot exists. -/
theorem canonicalFreshSlot_isSome (who : Player) (view : PlayerView graph)
    (serial : Nat) (selected : reactiveFreshSlot view = some serial) :
    ∃ chosen, canonicalFreshSlot who view = some chosen := by
  classical
  unfold canonicalFreshSlot
  split
  · exact ⟨_, rfl⟩
  · exact ⟨serial, selected⟩

/-- `clientAction` with a binding submitted at `canonicalFreshSlot`. -/
def canonicalAction (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (event : graph.EventId)
    (action : graph.Action event) (view : PlayerView graph) :
    (reactiveApplication deadlines leaks).Action where
  transmission := if who ∈ view.publicView.observation.disqualified then none else
    match nodeView graph event with
    | .sample .. => none
    | .bind _owner payload outputEq _codeEq =>
        (cast (congrArg EventField.Action outputEq) action :
          Option (PublicationResult (L.Val payload))).bind fun result =>
          (canonicalFreshSlot who view).map fun serial =>
            bindingSubmission who event payload result serial
    | .resolve _owner payload binding checks outputEq _codeEq =>
        (reactiveResolutionPacket who event payload binding checks outputEq action view).map
          fun packet => (attemptSubmission packet).normalizeReactive who view []

/-- `clientResponse` over `canonicalAction`: withheld publications
stay silent until expiry and private response aliases are normalized. -/
def canonicalResponse (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event) :
    (reactiveApplication deadlines leaks).Action :=
  (reactiveNormalization deadlines leaks).action who past view
    (canonicalAction deadlines leaks who event choice view.application)

/-- Away from bindings the canonical decision agrees with the uncounted decision. -/
theorem canonicalAction_eq_of_not_bind (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (event : graph.EventId) (action : graph.Action event)
    (view : PlayerView graph)
    (notBind : ∀ owner payload outputEq codeEq,
      nodeView graph event ≠ .bind owner payload outputEq codeEq) :
    canonicalAction deadlines leaks who event action view =
      clientAction deadlines leaks who event action view := by
  unfold canonicalAction clientAction
  congr 1
  cases node : nodeView graph event with
  | sample => rfl
  | bind owner payload outputEq codeEq => exact (notBind owner payload outputEq codeEq node).elim
  | resolve => rfl

/-- A canonical client sends no traffic after its disqualification. -/
theorem canonicalResponse_disqualified (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event)
    (inactive : who ∈ view.application.publicView.observation.disqualified) :
    canonicalResponse deadlines leaks who past view event choice = ⟨none⟩ := by
  simp only [canonicalResponse, canonicalAction, ite_eq_left inactive]
  rfl

/-- A transmitted canonical decision belongs to an owner who has not disqualified. -/
theorem canonicalResponse_active (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event)
    (material : (reactiveApplication deadlines leaks).Submission)
    (submits : (canonicalResponse deadlines leaks who past view event choice).transmission =
      some material) :
    who ∉ view.application.publicView.observation.disqualified := by
  intro inactive
  rw [canonicalResponse_disqualified deadlines leaks who past view event choice inactive]
    at submits
  cases submits

theorem canonicalResponse_eq_of_not_bind (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event)
    (notBind : ∀ owner payload outputEq codeEq,
      nodeView graph event ≠ .bind owner payload outputEq codeEq) :
    canonicalResponse deadlines leaks who past view event choice =
      clientResponse deadlines leaks who past view event choice := by
  unfold canonicalResponse clientResponse
  rw [canonicalAction_eq_of_not_bind deadlines leaks who event choice view.application
    notBind]

/-- An admitted binding submits the canonical binding at the selected slot. -/
theorem canonicalResponse_binding (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (payload : L.Ty)
    (outputEq : graph.outputLayout event = .binding who payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq)
      (graph.nodes event) = .bind who payload)
    (node : nodeView graph event = .bind who payload outputEq codeEq)
    (active : who ∉ view.application.publicView.observation.disqualified)
    (serial : Nat) (selected : canonicalFreshSlot who view.application = some serial)
    (result : PublicationResult (L.Val payload)) :
    canonicalResponse deadlines leaks who past view event
      (cast (congrArg EventField.Action outputEq.symm) (some result)) =
      reactiveBinding deadlines leaks who event payload result serial := by
  have fresh := canonicalFreshSlot_spec who view.application serial selected
  have normalized : canonicalResponse deadlines leaks who past view event
      (cast (congrArg EventField.Action outputEq.symm) (some result)) =
      (reactiveNormalization deadlines leaks).action who past view
        (reactiveBinding deadlines leaks who event payload result serial) := by
    simp only [canonicalResponse, canonicalAction, ite_eq_right active,
      node, selected, Option.map_some, cast_cast, cast_eq, Option.bind_some]
    rfl
  rw [normalized]
  exact reactiveBinding_normal_of_fresh deadlines leaks who past view event payload result serial
    fresh

/-- A selected binding omission stays silent, including when candidate slots are available. -/
theorem canonicalResponse_binding_none (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (outputEq : graph.outputLayout event = .binding owner payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .bind owner payload)
    (node : nodeView graph event = .bind owner payload outputEq codeEq) :
    canonicalResponse deadlines leaks who past view event
      (cast (congrArg EventField.Action outputEq.symm)
        (none : Option (PublicationResult (L.Val payload)))) = ⟨none⟩ := by
  simp only [canonicalResponse, canonicalAction, node, cast_cast, cast_eq,
    Option.bind_none, ite_self]
  rfl

/-- An authentic opening transmits without predicting its public guard result. -/
theorem canonicalResponse_openable (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks)
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (active : who ∉ view.application.publicView.observation.disqualified)
    (value : L.Val payload)
    (stored : binding.get? view.application.observation.store = some (.success value))
    (candidate : Handle graph)
    (accepted : view.application.publicView.accepted binding.field = some candidate)
    (owned : candidate.1 = who) :
    (canonicalResponse deadlines leaks who past view event
      (cast (congrArg EventField.Action outputEq.symm) true)).transmission ≠ none := by
  simp only [canonicalResponse, canonicalAction, ite_eq_right active, node,
    reactiveResolutionPacket_openable who event payload binding checks outputEq view.application
      active value stored candidate accepted owned,
    Option.map_some, ReactiveApplication.SubmissionNormalization.action, ne_eq,
    reduceCtorEq, not_false_eq_true]

/-- The public deadline still admits inclusion of a packet for `event`. -/
def PublicView.WithinDeadline (deadlines : EventDeadlines graph) (view : PublicView graph)
    (event : graph.EventId) : Prop :=
  match view.readySince event with
  | none => False
  | some entered => view.clock - entered < deadlines.duration event

/-- A fresh packet emitted now and included within `bound event` slots is
included strictly before `event`'s deadline. -/
def PublicView.InclusionFitsDeadline (deadlines : EventDeadlines graph)
    (bound : graph.EventId → Nat) (view : PublicView graph) (event : graph.EventId) : Prop :=
  match view.readySince event with
  | none => False
  | some entered => view.clock - entered + bound event < deadlines.duration event

instance (deadlines : EventDeadlines graph) (bound : graph.EventId → Nat)
    (view : PublicView graph) (event : graph.EventId) :
    Decidable (view.InclusionFitsDeadline deadlines bound event) := by
  unfold PublicView.InclusionFitsDeadline
  split <;> infer_instance

omit [DecidableEq Player] in
theorem PublicView.InclusionFitsDeadline.exists {deadlines : EventDeadlines graph}
    {bound : graph.EventId → Nat} {view : PublicView graph} {event : graph.EventId}
    (fits : view.InclusionFitsDeadline deadlines bound event) :
    ∃ entered, view.readySince event = some entered ∧
      view.clock - entered + bound event < deadlines.duration event := by
  unfold PublicView.InclusionFitsDeadline at fits
  cases activated : view.readySince event with
  | none => rw [activated] at fits; exact fits.elim
  | some entered =>
      rw [activated] at fits
      exact ⟨entered, rfl, fits⟩

omit [DecidableEq Player] in
theorem PublicView.InclusionFitsDeadline.withinDeadline {deadlines : EventDeadlines graph}
    {bound : graph.EventId → Nat} {view : PublicView graph} {event : graph.EventId}
    (fits : view.InclusionFitsDeadline deadlines bound event) :
    view.WithinDeadline deadlines event := by
  unfold PublicView.InclusionFitsDeadline at fits
  unfold PublicView.WithinDeadline
  cases activated : view.readySince event with
  | none => rw [activated] at fits; exact fits
  | some entered =>
      rw [activated] at fits
      change view.clock - entered < deadlines.duration event
      omega

end Vegas.Ledger
