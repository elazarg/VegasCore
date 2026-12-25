module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.FreshSlots

@[expose] public section

/-! # The message bounds suffice for canonical play

Along a history of the one-packet game, the commitments of a player name distinct binding events of
its own. So its canonical slot is at most its number of binding events
(`Vegas.canonicalFreshSlot_le_bindingEvents`), and a larger candidate capacity suffices. If the
bounds also cover the output values, then the menu offers the canonical disclosure at every reveal
for which the player has not submitted (`Vegas.onePacket_disclosure_offered`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section

section Generic

variable {graph : EventGraph Player L}

variable (graph) in
/-- The number of binding events owned by `who`. -/
def bindingEventCount (who : Player) : Nat :=
  (Finset.univ.filter fun event => bindingOwnedBy graph who event = true).card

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

end History

end

section Disclosure

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **The disclosure is offered.** Along every history of the one-packet game,
at a reveal of the player's turn its recall has not submitted for, when every
publication value is a bounded value, the one-packet menu offers the canonical
decision of the disclosure whenever it transmits. -/
theorem onePacket_disclosure_offered (covers : bounds.CoversOutputValues)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (unsent : (eventRecorded timeouts) leaks (control.execution.logs who) event = false)
    {owner : Player} {payload : L.Ty} {binding : EventGraph.FieldRef setup.informationGraph.layout
      (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks}
    (node : nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq
      codeEq)
    (material : (application setup timeouts leaks).Submission)
    (sends : ((canonicalServiceDecision timeouts) leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)).transmission =
        some material) :
    (canonicalServiceDecision timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) event
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) ∈
      bounds.onePacketActions timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) := by
  classical
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have activeView := (canonicalServiceDecision_active timeouts) leaks who
    (control.execution.logs who) (control.execution.observe (application setup timeouts leaks) who)
    event (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) material sends
  have values := covers event
  rw [outputEq] at values
  have allowed : ∀ packet, reactiveResolutionPacket who event payload binding checks outputEq
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      (control.execution.observe (application setup timeouts leaks) who).application = some packet →
        bounds.AllowsPacket packet := fun packet sent =>
    bounds.resolutionPacket_allowed who event payload binding checks outputEq _ _ values
      (fun field candidate accepted =>
        onePacket_accepted_allowed (timeouts := timeouts) bounds trace field candidate accepted)
      packet sent
  have inMenu : (canonicalServiceDecision timeouts) leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) event
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) ∈
        (bounds.menu timeouts leaks).actions who (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who) := by
    apply bounds.canonicalServiceDecision_available timeouts leaks who
    cases sent : reactiveResolutionPacket who event payload binding checks outputEq
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
        (control.execution.observe (application setup timeouts leaks) who).application with
    | none =>
        simp only [EventGraphRuntime.canonicalReactiveDecision, ite_eq_right activeView, node,
          sent, Option.map_none]
        exact (ReactiveApplication.ResponseMenu.fromSubmissions_mem
          (app := (reactiveApplication timeouts) leaks)
          (fun _ past view => bounds.submissions
            (ReactiveApplication.ResponseMenu.knownPackets past view)) who _ _ _).mpr trivial
    | some packet =>
        simp only [EventGraphRuntime.canonicalReactiveDecision, ite_eq_right activeView, node,
          sent, Option.map_some]
        apply (ReactiveApplication.ResponseMenu.fromSubmissions_mem
          (app := (reactiveApplication timeouts) leaks)
          (fun _ past view => bounds.submissions
            (ReactiveApplication.ResponseMenu.knownPackets past view)) who _ _ _).mpr
        have rawAllowed := bounds.disclosureSubmission_allowed _ [] (allowed packet sent)
        have normalized := (bounds.submissions_mem _ _).mp
          (bounds.normalize_submission_mem who
            (control.execution.observe (application setup timeouts leaks) who).application _ _
            ((bounds.submissions_mem _ _).mpr rawAllowed))
        exact (bounds.submissions_mem _ _).mpr
          ⟨normalized.1, bounds.allowsEvidence_mono (List.nil_subset _) _ normalized.2⟩
  have permits := canonicalServiceDecision_countPermits rawTrace who event turn unsent _ material
    sends
  exact (bounds.mem_onePacketActions timeouts leaks who _ _ _).mpr
    ⟨inMenu, Or.inr ⟨material, sends, permits⟩⟩

end Disclosure

end Vegas
