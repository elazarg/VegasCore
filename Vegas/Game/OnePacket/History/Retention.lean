module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.CanonicalAcceptance
public import Vegas.Game.OnePacket.History.FreshSlots
public import Vegas.Game.SourceServiceFacts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section

/-! # Retention of first canonical packets from bounds adequacy

**What is retained.** A decision of the effective opening is a successful
binding value at a binding and the disclosure at a reveal
(`Vegas.EffectiveDecision`). The canonical menu retains every transmitting
canonical decision of that kind, at a first turn within its inclusion window,
at every history of the one-packet game (`Vegas.RetainsCoveredCanonical`).

**Bounds adequacy.** Retention follows from two conditions on the message
bounds (`Vegas.retainsCoveredCanonical_of_adequate`): every value of every
binding and publication type is a bounded value (`CoversOutputValues`), and the
candidate capacity exceeds every player's number of binding events.

The capacity suffices because, along every one-packet history, a player's
canonical slot is at most its number of binding events: its completed bindings
are distinct binding events of its own, and its commitments name pairwise
distinct binding events of its own, since the count verdict permits one packet
per event (`Vegas.canonicalFreshSlot_le_bindingEvents`). Every packet a player
of the one-packet game emits is allowed by the bounds
(`Vegas.onePacket_outputsAllowed`), so every accepted handle is within
capacity.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Generic

variable {graph : EventGraph Player L}

variable (graph) in
/-- The number of binding events owned by `who`. -/
def bindingEventCount (who : Player) : Nat :=
  (Finset.univ.filter fun event => bindingOwnedBy graph who event = true).card

/-- A decision of the effective opening at an event: a successful binding value
at a binding, and either disclosure choice at a reveal. -/
def EffectiveDecision (event : graph.EventId) (action : graph.Action event) : Prop :=
  match nodeView graph event with
  | .bind _ payload outputEq _ => ∃ value : L.Val payload,
      action = cast (congrArg EventGraph.EventField.Action outputEq.symm)
        (some (PublicationResult.success value))
  | .resolve .. | .sample .. => True

/-- A player's completed bindings are distinct binding events of its own. -/
theorem bindingCount_le_bindingEventCount (state : EventGraphRuntime.State graph)
    (who : Player) :
    state.publicView.bindingCount who ≤ bindingEventCount graph who := by
  have nodup := state.config.history_nodup
  change (state.config.history.map EventCompletion.event).countP _ ≤ _
  generalize state.config.history.map EventCompletion.event = order at nodup
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup.filter _)]
  apply Finset.card_le_card
  intro event member
  rw [List.mem_toFinset, List.mem_filter] at member
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  unfold bindingOwnedBy
  exact member.2

/-- In count-clean traffic with unique identifiers, the committed prepared
slots of `who` name pairwise distinct binding events of its own: if its first
`count` slots are all committed, it owns at least `count` binding events. -/
theorem committedSlots_le_bindingEventCount
    {inputs : List (Message Player (WitnessedPacket graph))}
    (clean : ∀ message ∈ inputs, countPermits inputs message = true)
    (unique : ∀ message ∈ inputs, ∀ other ∈ inputs, other.id = message.id → other = message)
    (who : Player) (count : Nat)
    (committed : ∀ serial < count, SlotCommitted inputs who serial) :
    count ≤ bindingEventCount graph who := by
  classical
  have bound := Finset.card_le_card_of_forall_subsingleton
    (s := Finset.range count)
    (t := Finset.univ.filter fun event => bindingOwnedBy graph who event = true)
    (fun serial event => ∃ message ∈ inputs, message.sender = who ∧
      message.payload.call = .commitment event (who, .prepared serial))
    (fun serial member => by
      obtain ⟨message, present, owner, event, call⟩ :=
        committed serial (Finset.mem_range.mp member)
      have correct := ((countPermits_eq_true_iff _ _).mp (clean message present)).2.1
      unfold CountCallCorrect at correct
      rw [call] at correct
      exact ⟨event, Finset.mem_filter.mpr ⟨Finset.mem_univ _, owner ▸ correct.1⟩,
        message, present, owner, call⟩)
    (fun event _ serial ⟨_, first, firstIn, firstOwner, firstCall⟩
        other ⟨_, second, secondIn, secondOwner, secondCall⟩ => by
      by_cases same : first = second
      · subst same
        rw [firstCall] at secondCall
        obtain ⟨_, slotEq⟩ := Payload.commitment.inj secondCall
        exact Slot.prepared.inj (Prod.mk.inj slotEq).2
      · exfalso
        have idNe : first.id ≠ second.id := fun idEq =>
          same (unique second secondIn first firstIn idEq)
        have serialNe : first.id.2 ≠ second.id.2 := fun serialEq =>
          idNe (Prod.ext (firstOwner.trans secondOwner.symm) serialEq)
        rcases Nat.lt_or_gt_of_ne serialNe with earlier | later
        · have fresh := ((countPermits_eq_true_iff _ _).mp (clean second secondIn)).2.2
          apply fresh first ⟨firstIn, firstOwner.trans secondOwner.symm, earlier⟩
          rw [firstCall, secondCall]
          rfl
        · have fresh := ((countPermits_eq_true_iff _ _).mp (clean first firstIn)).2.2
          apply fresh second ⟨secondIn, secondOwner.trans firstOwner.symm, later⟩
          rw [firstCall, secondCall]
          rfl)
  simpa [bindingEventCount] using bound

/-- In count-clean traffic with unique identifiers, the public canonical slot
of `who` is at most its number of binding events when its completed bindings
are. -/
theorem publicFreshSlot_le_bindingEventCount
    {inputs : List (Message Player (WitnessedPacket graph))}
    (clean : ∀ message ∈ inputs, countPermits inputs message = true)
    (unique : ∀ message ∈ inputs, ∀ other ∈ inputs, other.id = message.id → other = message)
    (who : Player) {count serial : Nat} (counted : count ≤ bindingEventCount graph who)
    (selected : publicFreshSlot inputs who count = some serial) :
    serial ≤ bindingEventCount graph who := by
  classical
  unfold publicFreshSlot at selected
  split at selected
  · cases Option.some.inj selected
    exact counted
  · split at selected
    · rename_i uncommitted
      cases Option.some.inj selected
      by_contra exceeds
      have filled := committedSlots_le_bindingEventCount clean unique who
        (bindingEventCount graph who + 1) fun slot below =>
          not_not.mp (Nat.find_min uncommitted (by omega))
      omega
    · cases selected

end Generic

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

section Allowed

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph)

/-- An offered response transmits a packet the bounds allow. -/
theorem offered_packet_allowed (who : Player)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) (response : (application setup timeouts
      leaks).Action)
    (member : response ∈ (bounds.menu timeouts leaks).actions who past view)
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) :
    bounds.AllowsPacket material.call.packet := by
  obtain ⟨original, rawMember, normalized⟩ :=
    (((reactiveNormalization timeouts) leaks).menu_mem
      (bounds.rawMenu timeouts leaks) who past view response).mp member
  rcases original with ⟨_ | originalMaterial⟩
  · subst normalized
    cases sends
  · subst normalized
    change some _ = some material at sends
    cases Option.some.inj sends
    exact ((bounds.submissions_mem _ _).mp
      ((ReactiveApplication.ResponseMenu.fromSubmissions_mem _ who past view _).mp
        rawMember)).1.1

variable (setup timeouts leaks) in
/-- Every packet a player recalls emitting is allowed by the bounds. -/
def OutputsAllowed (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∀ who, ∀ message ∈ (application setup timeouts leaks).outputs (execution.logs who),
    bounds.AllowsPacket message.payload.call

/-- **Emitted packets are allowed** along every history of the one-packet game,
under every scheduler. -/
theorem onePacket_outputsAllowed (scheduler : (application setup timeouts leaks).Scheduler) :
    (bounds.onePacketMenu timeouts leaks).ServiceInvariant scheduler
      (OutputsAllowed setup timeouts leaks bounds) where
  respond execution who action allowed member := by
    intro observer message output
    obtain ⟨entry, entryMember, emitted⟩ := List.mem_filterMap.mp output
    rw [respond_recall] at entryMember
    split at entryMember
    · rename_i same
      subst same
      rcases List.mem_append.mp entryMember with old | new
      · exact allowed observer message (List.mem_filterMap.mpr ⟨entry, old, emitted⟩)
      · obtain rfl := List.mem_singleton.mp new
        rcases action with ⟨_ | material⟩
        · cases emitted
        · cases Option.some.inj emitted
          exact offered_packet_allowed (timeouts := timeouts) bounds observer _ _ ⟨some material⟩
            ((bounds.mem_onePacketActions timeouts leaks observer _ _ _).mp member).1
            material rfl
    · exact allowed observer message (List.mem_filterMap.mpr ⟨entry, entryMember, emitted⟩)
  environment execution next command allowed _ reached := by
    intro who message output
    rw [(application setup timeouts leaks).environmentStep_recall execution next command reached]
      at output
    exact allowed who message output

end Allowed

section History

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph) {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler} {control : (application setup timeouts
    leaks).Control}

/-- **The canonical slot is within the binding events.** Along every history of
the one-packet game, the canonical slot of a player is at most its number of
binding events. -/
theorem canonicalFreshSlot_le_bindingEvents
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) {serial : Nat}
    (selected : canonicalFreshSlot who (control.execution.application.playerView who) =
      some serial) :
    serial ≤ bindingEventCount setup.informationGraph who := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have clean := (bounds.onePacketMenu_countClean timeouts leaks scheduler).history
    (initialDistribution setup) horizon (fun state _ => (countClean_initial timeouts) leaks state)
      trace
  have facts := legalFacts setup leaks horizon scheduler control rawTrace
  rw [canonicalFreshSlot_eq_publicFreshSlot (preparedFresh_history (timeouts := timeouts) horizon
    scheduler rawTrace)]
    at selected
  exact publicFreshSlot_le_bindingEventCount clean.2
    (fun message member other otherMember => (facts.unique.inputs message member).inputs other
      otherMember)
    who (bindingCount_le_bindingEventCount control.execution.application who) selected

/-- **Accepted handles are allowed** along every history of the one-packet
game: input handles always are, and every other accepted handle is committed by
a packet its owner emitted. -/
theorem onePacket_accepted_allowed
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (field : setup.informationGraph.Field) (candidate : Handle setup.informationGraph)
    (accepted : control.execution.application.accepted field = some candidate) :
    bounds.AllowsHandle candidate := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have signed := signedCommitments_history timeouts leaks (initialDistribution setup)
    (serviceInitialDistribution_initialized setup) horizon scheduler rawTrace
  cases field with
  | inl input =>
      unfold MessageBounds.AllowsHandle
      rw [signed.inputHandles input candidate accepted]
      trivial
  | inr event =>
      obtain ⟨message, output, call⟩ := signed.acceptedSigned event candidate accepted
      have allowed := ((onePacket_outputsAllowed (timeouts := timeouts) bounds scheduler).history
        (initialDistribution setup)
        horizon (fun _ _ _ _ output => (List.not_mem_nil output).elim) trace) candidate.1 message
        output
      rw [call] at allowed
      exact allowed

variable (setup timeouts leaks) in
/-- **Retention of first covered canonical packets.** At every history of the
one-packet game, at an owner's turn at an event its recall has not submitted
for, while a fresh call still fits the deadline, every transmitting canonical
decision of the effective opening is retained by the canonical menu. -/
def RetainsCoveredCanonical (horizon : Nat) (scheduler : (application setup timeouts
  leaks).Scheduler)
    (bound : setup.informationGraph.EventId → Nat) : Prop :=
  ∀ {control : (application setup timeouts leaks).Control},
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
    ∀ who (event : setup.informationGraph.EventId) (action : setup.informationGraph.Action event),
    control.execution.application.publicView.ownTurn? who = some event →
    (eventRecorded timeouts) leaks (control.execution.logs who) event = false →
    control.execution.application.publicView.InclusionFitsDeadline timeouts bound event →
    EffectiveDecision event action →
    ((canonicalServiceDecision timeouts) leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event
        action).transmission ≠
        none →
    (canonicalServiceDecision timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) event action ∈
      bounds.canonicalActions timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)

/-- **Retention from bounds adequacy.** If every value of every binding and
publication type is a bounded value and the candidate capacity exceeds every
player's number of binding events, the canonical menu retains every first
covered canonical packet, under every scheduler and inclusion bound. -/
theorem retainsCoveredCanonical_of_adequate (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (bound : setup.informationGraph.EventId → Nat) :
    RetainsCoveredCanonical setup timeouts leaks bounds horizon scheduler bound := by
  intro control trace who event action turn unsent fits effective transmits
  have ready := (PublicView.ownTurn?_spec _ who event turn).1
  have owned := (PublicView.ownTurn?_spec _ who event turn).2
  have active : who ∉ (control.execution.observe (application setup timeouts leaks)
      who).application.publicView.observation.defaulted := by
    intro inactive
    rw [(canonicalServiceDecision_defaulted timeouts) leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event action inactive]
      at transmits
    exact transmits rfl
  cases node : nodeView setup.informationGraph event with
  | sample payload law outputEq codeEq =>
      have noActor := nodeView_sample_actor outputEq codeEq
      rw [owned] at noActor
      cases noActor
  | bind owner payload outputEq codeEq =>
      have ownerEq : owner = who :=
        Option.some.inj ((EventGraph.actor?_of_outputLayout_binding _ outputEq).symm.trans owned)
      subst ownerEq
      simp only [EffectiveDecision, node] at effective
      obtain ⟨value, rfl⟩ := effective
      have values := covers event
      rw [outputEq] at values
      cases selected : canonicalFreshSlot owner
          (control.execution.observe (application setup timeouts leaks) owner).application with
      | none =>
          exfalso
          apply transmits
          simp only [canonicalServiceDecision, canonicalReactiveDecision, node,
            ite_eq_right active, selected, cast_cast, cast_eq, Option.bind_some, Option.map_none]
          rfl
      | some serial =>
          exact bounds.canonical_binding_value_retained timeouts leaks owner _ _ event
            payload outputEq codeEq node turn owned ready fits.withinDeadline unsent serial
            selected
            (lt_of_le_of_lt (canonicalFreshSlot_le_bindingEvents (timeouts := timeouts) bounds trace
              owner selected)
              (capacity owner))
            value (values value)
  | resolve actor payload binding checks outputEq codeEq =>
      have values := covers event
      rw [outputEq] at values
      have choiceEq : action = cast (congrArg EventGraph.EventField.Action outputEq.symm)
          (cast (congrArg EventGraph.EventField.Action outputEq) action : Bool) := by
        simp
      rw [choiceEq]
      exact bounds.canonical_resolution_retained timeouts leaks who _ _ event actor
        payload binding checks outputEq codeEq node turn owned ready fits.withinDeadline unsent _
        fun packet sent => bounds.resolutionPacket_allowed who event payload binding checks
          outputEq _ _ values
          (fun field candidate accepted =>
            onePacket_accepted_allowed (timeouts := timeouts) bounds trace field candidate accepted)
          packet sent

end History

end Vegas
