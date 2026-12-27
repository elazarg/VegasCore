module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.FreshSlots
public import Vegas.Ledger.Response.SilentAction

@[expose] public section

/-! # The message bounds suffice for canonical play

Along a history of the one-packet game, the commitments of a player name distinct binding events of
its own. So its canonical slot is at most its number of binding events
(`Vegas.canonicalFreshSlot_le_bindingEvents`), and a larger candidate capacity suffices. If the
bounds also cover the output values, then the menu offers the canonical attempt at every reveal
for which the player has not submitted (`Vegas.onePacket_attempt_offered`), and every canonical
decision at an own turn (`Vegas.onePacket_canonical_offered`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section

section Generic

variable {graph : EventGraph Player L}

variable (graph) in
/-- The number of binding events owned by `who`. -/
def bindingEventCount (who : Player) : Nat :=
  (Finset.univ.filter fun event => bindingOwnedBy graph who event = true).card

/-- A player's completed bindings are distinct binding events of its own. -/
theorem bindingCount_le_bindingEventCount (state : Ledger.State graph)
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
    {inputs : List (Message Player (EnvelopeContent graph))}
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
      message.payload.packet = .commitment event (who, .prepared serial))
    (fun serial member => by
      obtain ⟨message, present, owner, event, call⟩ :=
        committed serial (Finset.mem_range.mp member)
      have correct := ((countPermits_eq_true_iff _ _).mp (clean message present)).2.1
      unfold CountPacketCorrect at correct
      rw [call] at correct
      exact ⟨event, Finset.mem_filter.mpr ⟨Finset.mem_univ _, owner ▸ correct.1⟩,
        message, present, owner, call⟩)
    (fun event _ serial ⟨_, first, firstIn, firstOwner, firstPacket⟩
        other ⟨_, second, secondIn, secondOwner, secondPacket⟩ => by
      by_cases same : first = second
      · subst same
        rw [firstPacket] at secondPacket
        obtain ⟨_, slotEq⟩ := Packet.commitment.inj secondPacket
        exact Slot.prepared.inj (Prod.mk.inj slotEq).2
      · exfalso
        have idNe : first.id ≠ second.id := fun idEq =>
          same (unique second secondIn first firstIn idEq)
        have serialNe : first.id.2 ≠ second.id.2 := fun serialEq =>
          idNe (Prod.ext (firstOwner.trans secondOwner.symm) serialEq)
        rcases Nat.lt_or_gt_of_ne serialNe with earlier | later
        · have fresh := ((countPermits_eq_true_iff _ _).mp (clean second secondIn)).2.2
          apply fresh first ⟨firstIn, firstOwner.trans secondOwner.symm, earlier⟩
          rw [firstPacket, secondPacket]
          rfl
        · have fresh := ((countPermits_eq_true_iff _ _).mp (clean first firstIn)).2.2
          apply fresh second ⟨secondIn, secondOwner.trans firstOwner.symm, later⟩
          rw [firstPacket, secondPacket]
          rfl)
  simpa [bindingEventCount] using bound

/-- In count-clean traffic with unique identifiers, the public canonical slot
of `who` is at most its number of binding events when its completed bindings
are. -/
theorem publicFreshSlot_le_bindingEventCount
    {inputs : List (Message Player (EnvelopeContent graph))}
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
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

section Allowed

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph)

/-- An offered response transmits a packet the bounds allow. -/
theorem offered_packet_allowed (who : Player)
    (past : List (application setup deadlines leaks).PlayerEntry)
    (view : (application setup deadlines leaks).PlayerView) (response : (application setup deadlines
      leaks).Action)
    (member : response ∈ (bounds.menu deadlines leaks).actions who past view)
    (material : (application setup deadlines leaks).Submission)
    (sends : response.transmission = some material) :
    bounds.AllowsPacket material.prepared.packet := by
  obtain ⟨original, rawMember, normalized⟩ :=
    ((reactiveNormalization deadlines leaks).menu_mem
      (bounds.rawMenu deadlines leaks) who past view response).mp member
  rcases original with ⟨_ | originalMaterial⟩
  · subst normalized
    cases sends
  · subst normalized
    change some _ = some material at sends
    cases Option.some.inj sends
    exact ((bounds.submissions_mem _ _).mp
      ((ReactiveApplication.ResponseMenu.fromSubmissions_mem _ who past view _).mp
        rawMember)).1.1

variable (setup deadlines leaks) in
/-- Every packet a player recalls emitting is allowed by the bounds. -/
def OutputsAllowed (execution : (application setup deadlines leaks).Execution) : Prop :=
  ∀ who, ∀ message ∈ (application setup deadlines leaks).outputs (execution.logs who),
    bounds.AllowsPacket message.payload.packet

/-- **Emitted packets are allowed** along every history of the one-packet game,
under every builder. -/
theorem onePacket_outputsAllowed (builder : (application setup deadlines leaks).Builder) :
    (bounds.onePacketMenu deadlines leaks).RunInvariant builder
      (OutputsAllowed setup deadlines leaks bounds) where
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
          exact offered_packet_allowed (deadlines := deadlines) bounds observer _ _ ⟨some material⟩
            ((bounds.mem_onePacketActions deadlines leaks observer _ _ _).mp member).1
            material rfl
    · exact allowed observer message (List.mem_filterMap.mpr ⟨entry, entryMember, emitted⟩)
  environment execution next command allowed _ reached := by
    intro who message output
    rw [(application setup deadlines leaks).environmentStep_recall execution next command reached]
      at output
    exact allowed who message output

end Allowed

section History

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph) {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder} {control : (application setup deadlines
    leaks).Control}

/-- **The canonical slot is within the binding events.** Along every history of
the one-packet game, the canonical slot of a player is at most its number of
binding events. -/
theorem canonicalFreshSlot_le_bindingEvents
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) {serial : Nat}
    (selected : canonicalFreshSlot who (control.execution.application.playerView who) =
      some serial) :
    serial ≤ bindingEventCount setup.programOrderGraph who := by
  have rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace
      (some control) :=
    (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
      trace
  have facts := legalFacts _ leaks _ horizon builder control rawTrace
  rw [canonicalFreshSlot_eq_publicFreshSlot (preparedFresh_history (deadlines := deadlines) horizon
    builder rawTrace)]
    at selected
  exact publicFreshSlot_le_bindingEventCount clean.2
    (fun message member other otherMember => (facts.unique.inputs message member).inputs other
      otherMember)
    who (bindingCount_le_bindingEventCount control.execution.application who) selected

/-- **Accepted handles are allowed** along every history of the one-packet
game: input handles always are, and every other accepted handle is committed by
a packet its owner emitted. -/
theorem onePacket_accepted_allowed
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (field : setup.programOrderGraph.Field) (candidate : Handle setup.programOrderGraph)
    (accepted : control.execution.application.accepted field = some candidate) :
    bounds.AllowsHandle candidate := by
  have rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace
      (some control) :=
    (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace
  have signed := signedCommitments_history deadlines leaks (initialDistribution setup)
    (ledgerInitialDistribution_initialized setup) horizon builder rawTrace
  cases field with
  | inl input =>
      unfold MessageBounds.AllowsHandle
      rw [signed.inputHandles input candidate accepted]
      trivial
  | inr event =>
      obtain ⟨message, output, call⟩ := signed.acceptedSigned event candidate accepted
      have allowed := ((onePacket_outputsAllowed (deadlines := deadlines) bounds builder).history
        (initialDistribution setup)
        horizon (fun _ _ _ _ output => (List.not_mem_nil output).elim) trace) candidate.1 message
        output
      rw [call] at allowed
      exact allowed

end History

end

section Attempt

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  [Fintype Player] {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **The attempt is offered.** Along every history of the one-packet game,
at a reveal of the player's turn its recall has not submitted for, when every
publication value is a bounded value, the one-packet menu offers the canonical
decision of the attempt whenever it transmits. -/
theorem onePacket_attempt_offered (covers : bounds.CoversOutputValues)
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) (event : setup.programOrderGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (unsent : eventRecorded deadlines leaks (control.execution.logs who) event = false)
    {owner : Player} {payload : L.Ty} {binding : EventGraph.FieldRef setup.programOrderGraph.layout
      (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.programOrderGraph.layout payload)}
    {outputEq : setup.programOrderGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.programOrderGraph.layout) outputEq)
      (setup.programOrderGraph.nodes event) = .resolve owner payload binding checks}
    (node : nodeView setup.programOrderGraph event = .resolve owner payload binding checks outputEq
      codeEq)
    (material : (application setup deadlines leaks).Submission)
    (sends : (canonicalResponse deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who) event
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)).transmission =
        some material) :
    canonicalResponse deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) event
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) ∈
      bounds.onePacketActions deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) := by
  classical
  have rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace
      (some control) :=
    (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace
  have activeView := canonicalResponse_active deadlines leaks who
    (control.execution.logs who) (control.execution.observe (application setup deadlines leaks) who)
    event (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) material sends
  have values := covers event
  rw [outputEq] at values
  have allowed : ∀ packet, reactiveResolutionPacket who event payload binding checks outputEq
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      (control.execution.observe (application setup deadlines leaks) who).application = some packet
        → bounds.AllowsPacket packet := fun packet sent =>
    bounds.resolutionPacket_allowed who event payload binding checks outputEq _ _ values
      (fun field candidate accepted =>
        onePacket_accepted_allowed (deadlines := deadlines) bounds trace field candidate accepted)
      packet sent
  have inMenu : canonicalResponse deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who) event
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) ∈
        (bounds.menu deadlines leaks).actions who (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who) := by
    apply bounds.canonicalResponse_available deadlines leaks who
    cases sent : reactiveResolutionPacket who event payload binding checks outputEq
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
        (control.execution.observe (application setup deadlines leaks) who).application with
    | none =>
        simp only [Ledger.canonicalAction, ite_eq_right activeView, node,
          sent, Option.map_none]
        exact (ReactiveApplication.ResponseMenu.fromSubmissions_mem
          (app := reactiveApplication deadlines leaks)
          (fun _ past view => bounds.submissions
            (ReactiveApplication.ResponseMenu.knownPackets past view)) who _ _ _).mpr trivial
    | some packet =>
        simp only [Ledger.canonicalAction, ite_eq_right activeView, node,
          sent, Option.map_some]
        apply (ReactiveApplication.ResponseMenu.fromSubmissions_mem
          (app := reactiveApplication deadlines leaks)
          (fun _ past view => bounds.submissions
            (ReactiveApplication.ResponseMenu.knownPackets past view)) who _ _ _).mpr
        have rawAllowed := bounds.attemptSubmission_allowed _ [] (allowed packet sent)
        have normalized := (bounds.submissions_mem _ _).mp
          (bounds.normalize_submission_mem who
            (control.execution.observe (application setup deadlines leaks) who).application _ _
            ((bounds.submissions_mem _ _).mpr rawAllowed))
        exact (bounds.submissions_mem _ _).mpr
          ⟨normalized.1, bounds.allowsCertificate_mono (List.nil_subset _) _ normalized.2⟩
  have permits := canonicalResponse_countPermits rawTrace who event turn unsent _ material
    sends
  exact (bounds.mem_onePacketActions deadlines leaks who _ _ _).mpr
    ⟨inMenu, Or.inr ⟨material, sends, permits⟩⟩

/-- **Canonical packets are offered.** Along every history of the one-packet game, at an own turn
for which the player has not submitted, the one-packet menu offers every canonical decision, also
if the player has used other handles before. -/
theorem onePacket_canonical_offered (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount)
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) (event : setup.programOrderGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (unsent : eventRecorded deadlines leaks (control.execution.logs who) event = false)
    (choice : setup.programOrderGraph.Action event) :
    canonicalResponse deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) event choice ∈
      bounds.onePacketActions deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) := by
  classical
  cases sent : (canonicalResponse deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who) event
        choice).transmission with
  | none =>
      generalize canonicalResponse deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) event choice = response
        at sent ⊢
      cases response
      cases sent
      exact bounds.silence_onePacket deadlines leaks who _ _
  | some material =>
      have active := canonicalResponse_active deadlines leaks who _ _ event choice material sent
      have owned := (PublicView.ownTurn?_spec _ who event turn).2
      cases node : nodeView setup.programOrderGraph event with
      | sample payload law outputEq codeEq =>
          cases (nodeView_sample_actor outputEq codeEq).symm.trans owned
      | resolve owner payload binding checks outputEq codeEq =>
          obtain ⟨attempt, rfl⟩ : ∃ attempt : Bool,
              choice = cast (congrArg EventGraph.EventField.Action outputEq.symm) attempt :=
            ⟨cast (congrArg EventGraph.EventField.Action outputEq) choice, by simp⟩
          cases attempt with
          | true =>
              exact onePacket_attempt_offered covers trace who event turn unsent node material
                sent
          | false =>
              have quiet := canonicalResponse_silent (deadlines := deadlines) (leaks := leaks) who
                (control.execution.logs who)
                (control.execution.observe (application setup deadlines leaks) who) event
                (cast (congrArg EventGraph.EventField.Action outputEq.symm) false)
                (by simp [SilentAction, node])
              cases quiet.symm.trans sent
      | bind owner payload outputEq codeEq =>
          obtain rfl : owner = who :=
            Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
          obtain ⟨result, rfl⟩ : ∃ result : Option (PublicationResult (L.Val payload)),
              choice = cast (congrArg EventGraph.EventField.Action outputEq.symm) result :=
            ⟨cast (congrArg EventGraph.EventField.Action outputEq) choice, by simp⟩
          have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace
            (initialDistribution setup) horizon builder trace
          have permits := canonicalResponse_countPermits rawTrace owner event turn unsent _ material
            sent
          refine (bounds.mem_onePacketActions deadlines leaks owner _ _ _).mpr
            ⟨?_, Or.inr ⟨material, sent, permits⟩⟩
          cases result with
          | none =>
              rw [canonicalResponse_binding_none deadlines leaks owner _ _ event owner payload
                outputEq codeEq node] at sent
              cases sent
          | some result =>
              obtain ⟨serial, selected⟩ := onePacket_canonicalFreshSlot_exists trace owner
              rw [canonicalResponse_binding deadlines leaks owner _ _ event payload outputEq codeEq
                node active _ selected result, ← reactiveBinding_normal_of_fresh deadlines leaks
                owner _ _ event payload result _ (canonicalFreshSlot_spec owner _ _ selected)]
              apply bounds.binding_normalized_available deadlines leaks owner _ _ event payload
                result _ ((canonicalFreshSlot_le_bindingEvents bounds trace owner
                  selected).trans_lt (capacity owner))
              intro value _
              have all := covers event
              rw [outputEq] at all
              exact all value

end Attempt

end Vegas
