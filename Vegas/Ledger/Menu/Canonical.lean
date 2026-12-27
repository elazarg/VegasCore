module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.CanonicalDecision
public import Vegas.Ledger.Menu.Compiled
public import Vegas.Ledger.Response.DecisionFacts

@[expose] public section

/-! # Canonical retained responses under an arbitrary builder

Every turn retains silence and one first canonical source decision.
Bindings range over the fixed typed value domain; resolutions range over
attempt and withholding. A fresh decision is available only at its owner's
ready turn and while actual inclusion is still timely. This deadline gate is
`WithinDeadline`: a packet outside the stronger protected inclusion window can
still be accepted by an earlier inclusion.

The menu imposes no roster obligation. A player may continue to defer until
expiry, and a submitted event remains recorded even if inclusion rejects its
packet. Local coverage does not claim that retained deferrals avoid public
misses or that every retained packet is accepted at settlement.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- A canonical decision emits nothing or names exactly its decision event. -/
theorem canonicalAction_transmission (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (event : graph.EventId) (choice : graph.Action event)
    (view : PlayerView graph) :
    (canonicalAction deadlines leaks who event choice view).transmission = none ∨
      ∃ material,
        (canonicalAction deadlines leaks who event choice view).transmission =
            some material ∧ material.prepared.packet.event? graph = some event := by
  by_cases inactive : who ∈ view.publicView.observation.disqualified
  · exact Or.inl (by simp only [canonicalAction, ite_eq_left inactive])
  · simp only [canonicalAction, ite_eq_right inactive]
    cases node : nodeView graph event with
    | sample => exact Or.inl rfl
    | bind owner payload outputEq codeEq =>
        simp only
        cases chosen : (cast (congrArg EventField.Action outputEq) choice :
            Option (PublicationResult (L.Val payload))) with
        | none => exact Or.inl rfl
        | some result =>
            cases selected : canonicalFreshSlot who view with
            | none => exact Or.inl rfl
            | some serial => exact Or.inr ⟨_, rfl, rfl⟩
    | resolve owner payload binding checks outputEq codeEq =>
        simp only
        cases sent : reactiveResolutionPacket who event payload binding checks outputEq choice
            view with
        | none => exact Or.inl (by simp only [Option.map_none])
        | some packet =>
            exact Or.inr ⟨_, by simp only [Option.map_some]; rfl,
              reactiveResolutionPacket_event who event payload binding checks outputEq choice view
                packet sent⟩

/-- A canonical decision is silent or names exactly its decision event. -/
theorem canonicalResponse_cases (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event) :
    canonicalResponse deadlines leaks who past view event choice = ⟨none⟩ ∨
      (submittedEvent? deadlines) leaks
        (canonicalResponse deadlines leaks who past view event choice) = some event := by
  rcases canonicalAction_transmission deadlines leaks who event choice view.application
      with silent | ⟨material, emitted, named⟩
  · have same : canonicalAction deadlines leaks who event choice view.application =
        ⟨none⟩ := congrArg (fun transmission =>
          (⟨transmission⟩ : (reactiveApplication deadlines leaks).Action)) silent
    left
    simpa only [canonicalResponse, same] using
      (show (reactiveNormalization deadlines leaks).action who past view ⟨none⟩ = ⟨none⟩ from rfl)
  · have same : canonicalAction deadlines leaks who event choice view.application =
        ⟨some material⟩ := congrArg (fun transmission =>
          (⟨transmission⟩ : (reactiveApplication deadlines leaks).Action)) emitted
    obtain ⟨⟨packet, opening⟩, evidence⟩ := material
    cases packet with
    | commitment other candidate | opening other candidate raw | malformed raw =>
        right
        simp only [canonicalResponse, same]
        rw [(submittedEvent_normalization deadlines)]
        exact named

/-- Semantic normalization preserves the submitted event identity. -/
theorem canonicalResponse_submittedEvent (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event) :
    (submittedEvent? deadlines) leaks
        (canonicalResponse deadlines leaks who past view event choice) = none ∨
      (submittedEvent? deadlines) leaks
        (canonicalResponse deadlines leaks who past view event choice) = some event := by
  rcases canonicalResponse_cases deadlines leaks who past view event choice with silent |
    named
  · rw [silent]
    exact Or.inl rfl
  · exact Or.inr named

/-- An unrecorded event's canonical decision is a first submission, including
when that decision is represented by silence. -/
theorem canonicalResponse_firstSubmission (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event)
    (unsent : eventRecorded deadlines leaks past event = false) :
    firstSubmission deadlines leaks past
        (canonicalResponse deadlines leaks who past view event choice) = true := by
  rcases canonicalResponse_submittedEvent deadlines leaks who past view event choice
    with absent | named
  · simp only [firstSubmission, absent]
  · simp only [firstSubmission, named, unsent, Bool.not_false]

namespace MessageBounds

variable (bounds : MessageBounds graph)

open Classical in
/-- The source choices represented at each constructor. Samples are supplied
by the environment and contribute no player decision. -/
def canonicalChoices (event : graph.EventId) : Finset (graph.Action event) :=
  match nodeView graph event with
  | .sample .. => ∅
  | .bind _ payload outputEq _ =>
      (bounds.bindingChoices payload).image fun choice =>
        cast (congrArg EventField.Action outputEq.symm) choice
  | .resolve _ _ _ _ outputEq _ =>
      Finset.univ.image fun attempt : Bool =>
        cast (congrArg EventField.Action outputEq.symm) attempt

variable [Fintype Player] (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- A bounded raw canonical decision is available after normalization or
representation of withholding by silence. -/
theorem canonicalResponse_available (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event)
    (available : canonicalAction deadlines leaks who event choice view.application ∈
      (bounds.rawMenu deadlines leaks).actions who past view) :
    canonicalResponse deadlines leaks who past view event choice ∈
      (bounds.menu deadlines leaks).actions who past view := by
  unfold canonicalResponse
  generalize canonicalAction deadlines leaks who event choice view.application =
    response at available ⊢
  obtain ⟨transmission⟩ := response
  cases transmission with
  | none =>
      rw [bounds.menu_mem]
      exact ⟨trivial, rfl⟩
  | some material =>
      obtain ⟨⟨packet, opening⟩, evidence⟩ := material
      cases packet with
      | commitment other candidate | opening other candidate raw | malformed raw =>
          rw [menu, ReactiveApplication.SubmissionNormalization.menu_mem]
          exact ⟨_, available, rfl⟩

open Classical in
/-- Timely canonical decisions at the player's own ready event. The delivery
bound is deliberately absent from this acceptance gate. -/
def canonicalDecisionActions (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    Finset (reactiveApplication deadlines leaks).Action :=
  match view.application.publicView.ownTurn? who with
  | none => ∅
  | some event =>
      if graph.actor? event = some who ∧ view.application.publicView.EventReady event ∧
          view.application.publicView.WithinDeadline deadlines event then
        (bounds.canonicalChoices event).image
          (canonicalResponse deadlines leaks who past view event)
      else ∅

open Classical in
/-- Every turn retains deferral. A canonical packet may be submitted
only once, and the response must fit the bounded effective menu. -/
def canonicalActions (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    Finset (reactiveApplication deadlines leaks).Action :=
  ((bounds.canonicalDecisionActions deadlines leaks who past view).filter
    (fun response => firstSubmission deadlines leaks past response) ∪ {⟨none⟩}) ∩
      (bounds.menu deadlines leaks).actions who past view

theorem silence_canonical (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    (⟨none⟩ : (reactiveApplication deadlines leaks).Action) ∈
      bounds.canonicalActions deadlines leaks who past view := by
  classical
  exact Finset.mem_inter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
      (bounds.menu_mem deadlines leaks who past view _).mpr ⟨trivial, rfl⟩⟩

theorem silent_canonical (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action)
    (chosen : response ∈ ((reactiveApplication deadlines leaks).silentPolicy past view).support) :
    response ∈ bounds.canonicalActions deadlines leaks who past view := by
  cases (reactiveApplication deadlines leaks).silentPolicy_cases past view response chosen
  exact bounds.silence_canonical deadlines leaks who past view

theorem canonicalActions_nonempty (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    (bounds.canonicalActions deadlines leaks who past view).Nonempty :=
  ⟨⟨none⟩, bounds.silence_canonical deadlines leaks who past view⟩

def canonicalMenu : (reactiveApplication deadlines leaks).ResponseMenu where
  actions := bounds.canonicalActions deadlines leaks
  nonempty := bounds.canonicalActions_nonempty deadlines leaks

theorem canonicalActions_effective (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    bounds.canonicalActions deadlines leaks who past view ⊆
      (bounds.menu deadlines leaks).actions who past view := by
  classical
  exact Finset.inter_subset_right

/-- Local source-choice coverage needs boundedness and acceptance timeliness,
but no roster or protected-delivery premise. -/
theorem canonical_decision_retained (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (choice : graph.Action event)
    (turn : view.application.publicView.ownTurn? who = some event)
    (owned : graph.actor? event = some who)
    (ready : view.application.publicView.EventReady event)
    (meets : view.application.publicView.WithinDeadline deadlines event)
    (unsent : eventRecorded deadlines leaks past event = false)
    (represented : choice ∈ bounds.canonicalChoices event)
    (available : canonicalResponse deadlines leaks who past view event choice ∈
      (bounds.menu deadlines leaks).actions who past view) :
    canonicalResponse deadlines leaks who past view event choice ∈
      bounds.canonicalActions deadlines leaks who past view := by
  classical
  apply Finset.mem_inter.mpr
  refine ⟨Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, ?_⟩), available⟩
  · simp only [canonicalDecisionActions, turn, owned, ready, meets, and_self, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨choice, represented, rfl⟩
  · exact canonicalResponse_firstSubmission deadlines leaks who past view event choice
      unsent

/-- Both resolution choices are retained whenever their actual selected packet
fits the bounds. Withholding and unavailable opening material use silence. -/
theorem canonical_resolution_retained (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (event : graph.EventId) (actor : Player) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding actor payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq)
      (graph.nodes event) = .resolve actor payload binding checks)
    (node : nodeView graph event = .resolve actor payload binding checks outputEq codeEq)
    (turn : view.application.publicView.ownTurn? who = some event)
    (owned : graph.actor? event = some who)
    (ready : view.application.publicView.EventReady event)
    (meets : view.application.publicView.WithinDeadline deadlines event)
    (unsent : eventRecorded deadlines leaks past event = false)
    (choice : Bool)
    (allowed : ∀ packet, reactiveResolutionPacket who event payload binding checks outputEq
      (cast (congrArg EventField.Action outputEq.symm) choice) view.application = some packet →
        bounds.AllowsPacket packet) :
    canonicalResponse deadlines leaks who past view event
        (cast (congrArg EventField.Action outputEq.symm) choice) ∈
      bounds.canonicalActions deadlines leaks who past view := by
  classical
  by_cases inactive : who ∈ view.application.publicView.observation.disqualified
  · rw [canonicalResponse_disqualified deadlines leaks who past view event _ inactive]
    exact bounds.silence_canonical deadlines leaks who past view
  apply bounds.canonical_decision_retained deadlines leaks who past view event _ turn owned ready
    meets unsent
  · simp only [canonicalChoices, node]
    exact Finset.mem_image.mpr ⟨choice, Finset.mem_univ _, rfl⟩
  · apply bounds.canonicalResponse_available deadlines leaks who past view
    cases sent : reactiveResolutionPacket who event payload binding checks outputEq
        (cast (congrArg EventField.Action outputEq.symm) choice) view.application with
    | none =>
      simp only [canonicalAction, ite_eq_right inactive, node, sent, Option.map_none]
      exact (ReactiveApplication.ResponseMenu.fromSubmissions_mem
        (app := reactiveApplication deadlines leaks)
        (fun _ past view => bounds.submissions
          (ReactiveApplication.ResponseMenu.knownPackets past view)) who past view _).mpr trivial
    | some packet =>
    simp only [canonicalAction, ite_eq_right inactive, node, sent, Option.map_some]
    apply (ReactiveApplication.ResponseMenu.fromSubmissions_mem
      (app := reactiveApplication deadlines leaks)
      (fun _ past view => bounds.submissions
        (ReactiveApplication.ResponseMenu.knownPackets past view)) who past view _).mpr
    have rawAllowed := bounds.attemptSubmission_allowed _ [] (allowed packet sent)
    have normalized := (bounds.submissions_mem _ _).mp
      (bounds.normalize_submission_mem who view.application _ _
        ((bounds.submissions_mem _ _).mpr rawAllowed))
    exact (bounds.submissions_mem _ _).mpr
      ⟨normalized.1, bounds.allowsCertificate_mono (List.nil_subset _) _ normalized.2⟩

end MessageBounds

end Vegas.Ledger
