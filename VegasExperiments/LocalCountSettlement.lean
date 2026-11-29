module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.TimedDelivery
public import Vegas.Pending.ThinnedCountCollection
public import Vegas.Pending.ReactiveServiceProgress

@[expose] public section

/-! # Local count reports and a reserved challenge window

The watcher receives signed envelopes, selects at most one report per
sender, and broadcasts it. The builder first sees a report at its report
arrival clock, and has a reserved slot for that sender in the next block.
The verifier operates on the authenticated archive carried in the
report. Admission supplies the authentic, unique sender serials.
-/

noncomputable section

namespace VegasExperiments.LocalCountSettlement

open Vegas Vegas.EventGraphRuntime Interaction
  GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : Vegas.IExpr} [Vegas.IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

abbrev Packet (graph : Vegas.EventGraph Player L) := Message Player (WitnessedPacket graph)

/-- Transport bounds for a watcher and for its report broadcast. The last
block allowance is one tick after reports become visible to its builder. -/
structure Window (graph : Vegas.EventGraph Player L) where
  captureBound : Nat
  reportBound : Nat
  captureDelay : Packet graph → Nat
  /-- Additional routes deliver copies under the original signature and ID.
  Each arrival clock is relative to the original emission. -/
  replayOffsets : Packet graph → List Nat := fun _ => []
  reportDelay : CountEvidence graph → Nat
  captures : ∀ envelope, captureDelay envelope ≤ captureBound
  delivers : ∀ evidence, reportDelay evidence ≤ reportBound

/-- A bounded route with one tick each for watching packets and sending
reports. The block after the report cutoff settles the covered traffic. -/
def Window.oneTick (graph : Vegas.EventGraph Player L)
    (replayOffsets : Packet graph → List Nat := fun _ => []) : Window graph where
  captureBound := 1
  reportBound := 1
  captureDelay := fun _ => 1
  replayOffsets := replayOffsets
  reportDelay := fun _ => 1
  captures := fun _ => le_rfl
  delivers := fun _ => le_rfl

def Window.inspectAt (window : Window graph) (closed : Nat) : Nat := closed + window.captureBound

def Window.settleAt (window : Window graph) (closed : Nat) : Nat :=
  window.inspectAt closed + window.reportBound + 1

variable (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

local notation "nativeApp" => reactiveApplication timeouts leaks

/-- The clock assigned to a traffic record is at most the current clock at
every legal prefix. In particular all authored packets were emitted by the
clock from which the challenge window starts. -/
theorem emission_clock_le (initial : PMF (nativeApp).State) (horizon : Nat)
    (scheduler : (nativeApp).Scheduler) :
    ∀ {state} (_ : ((nativeApp).protocol initial horizon scheduler).Trace state),
      ∀ control : (nativeApp).Control, state = some control →
      ∀ record ∈ (nativeApp).stateTraffic state,
        record.observation.clock ≤ control.execution.application.clock := by
  intro state trace
  induction trace with
  | start =>
    intro control impossible
    cases impossible
  | @extend before after prior joint legal moved ih =>
    intro control stateEq record member
    change after = some control at stateEq
    subst after
    have traffic := (nativeApp).trafficAudit_eq_stateTraffic initial horizon scheduler
      (prior.extend joint legal moved)
    rw [ReactiveApplication.trafficAudit,
      (nativeApp).trafficAudit_eq_stateTraffic initial horizon scheduler prior] at traffic
    rw [← traffic, List.mem_append] at member
    cases before with
    | none =>
      rcases member with member | member
      · exact (List.not_mem_nil member).elim
      · exact (List.not_mem_nil member).elim
    | some current =>
      rcases current with ⟨left, actor, execution⟩
      cases actor with
      | some who =>
        have same : some control = some ⟨left, none,
            execution.respond (nativeApp) who ((joint who).getD ⟨none⟩)⟩ :=
          (PMF.mem_support_pure_iff _ _).mp moved
        cases Option.some.inj same
        rw [reactive_respond_clock timeouts leaks]
        rcases member with earlier | new
        · exact ih _ rfl record earlier
        · obtain ⟨_, _, rfl⟩ := (List.mem_map.mp new)
          exact le_rfl
      | none =>
        cases left with
        | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
        | succ left =>
          obtain ⟨command, _, child⟩ := (PMF.mem_support_bind_iff _ _ _).mp moved
          obtain ⟨next, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp child
          cases Option.some.inj same
          rw [(nativeApp).trafficStep_environment execution next command reached left] at member
          rcases member with earlier | impossible
          · have clock := reactive_environmentStep_clock timeouts leaks execution next command
              reached
            rw [clock]
            exact (ih _ rfl record earlier).trans (Nat.le_add_right _ _)
          · exact (List.not_mem_nil impossible).elim

/-- A receiver deciding at a clock can use the entire archive already
delivered to it, whether or not each envelope has been included. -/
def primaryArchive (window : Window graph) (closed : Nat)
    (traffic : List (nativeApp).TrafficRecord) : List (Packet graph) :=
  (nativeApp).deliveredPackets PublicView.clock (fun (_ : Unit) => window.captureDelay) ()
    (window.inspectAt closed) traffic

private theorem primaryArchive_eq_envelopes (window : Window graph) (closed : Nat)
    (traffic : List (nativeApp).TrafficRecord)
    (emitted : ∀ record ∈ traffic, record.observation.clock ≤ closed) :
    primaryArchive timeouts leaks window closed traffic = traffic.map
      ReactiveApplication.TrafficRecord.envelope := by
  unfold primaryArchive
  induction traffic with
  | nil => rfl
  | cons head rest ih =>
    have arrives : head.observation.clock + window.captureDelay head.envelope ≤
        window.inspectAt closed :=
      Nat.add_le_add (emitted head (List.mem_cons_self ..)) (window.captures _)
    simp only [ReactiveApplication.deliveredPackets, List.filterMap_cons, arrives, ↓reduceIte,
      List.map_cons]
    exact congrArg (head.envelope :: ·)
      (ih (fun record present => emitted record (List.mem_cons_of_mem _ present)))

/-- A replay route only repeats the original authenticated envelope. Such
traffic cannot allocate a new sender serial. -/
def replayArchive (window : Window graph) (closed : Nat)
    (traffic : List (nativeApp).TrafficRecord) : List (Packet graph) :=
  traffic.flatMap fun record =>
    (window.replayOffsets record.envelope).filterMap fun offset =>
      if record.observation.clock + offset ≤ window.inspectAt closed then
        some record.envelope else none

private theorem replayArchive_subset (window : Window graph) (closed : Nat)
    (traffic : List (nativeApp).TrafficRecord) :
    replayArchive timeouts leaks window closed traffic ⊆
      traffic.map ReactiveApplication.TrafficRecord.envelope := by
  intro envelope arrived
  obtain ⟨record, sent, copies⟩ := List.mem_flatMap.mp arrived
  obtain ⟨offset, _, same⟩ := List.mem_filterMap.mp copies
  split at same
  · exact List.mem_map.mpr ⟨record, sent, Option.some.inj same⟩
  · cases same

/-- The local archive deduplicates packets before building reports. Identical
signed envelopes can arrive via both direct delivery and public rebroadcast. -/
def watcherArchive (window : Window graph) (closed : Nat)
    (traffic : List (nativeApp).TrafficRecord) : List (Packet graph) := by
  classical
  exact (primaryArchive timeouts leaks window closed traffic ++
    replayArchive timeouts leaks window closed traffic).toFinset.toList

/-- At inspection the direct transport has delivered every authored packet.
Replay routes can supply copies of these packets earlier or later. -/
theorem mem_watcherArchive (window : Window graph) (closed : Nat)
    (traffic : List (nativeApp).TrafficRecord)
    (emitted : ∀ record ∈ traffic, record.observation.clock ≤ closed)
    (envelope : Packet graph) :
    envelope ∈ watcherArchive timeouts leaks window closed traffic ↔
      envelope ∈ traffic.map ReactiveApplication.TrafficRecord.envelope := by
  classical
  rw [watcherArchive, Finset.mem_toList, List.mem_toFinset, List.mem_append,
    primaryArchive_eq_envelopes timeouts leaks window closed traffic emitted]
  exact or_iff_left_of_imp fun found => replayArchive_subset timeouts leaks window closed
    traffic found

variable [Fintype Player]

/-- The report builder has at most one reserved report slot per sender for
this game. Each report carries the archive the watcher actually received. -/
def selectedReports (seen : List (Packet graph)) : List (CountEvidence graph) :=
  Finset.univ.toList.filterMap fun sender =>
    ((observedCountReports seen).find? (fun message => message.sender == sender)).map
      fun message => (seen, message)

theorem selectedReports_capacity (seen : List (Packet graph)) :
    (selectedReports seen).length ≤ Fintype.card Player := by
  unfold selectedReports
  exact (List.length_filterMap_le _ _).trans (by simp)

/-- The report conveyor's block cutoff sees only reports whose delivery
clock has passed. A report is included in the next block after arrival. -/
def scheduledReports (window : Window graph) (closed : Nat)
    (seen : List (Packet graph)) : List (EvidenceReport (CountEvidence graph)) :=
  (selectedReports seen).map fun evidence =>
    ⟨evidence, window.inspectAt closed, window.inspectAt closed + window.reportDelay evidence + 1⟩

/-- A block builder can inspect only report broadcasts whose transit time
has elapsed by its cutoff. One reserved slot per author suffices to include the
entire inbox from this watcher. -/
def builderInbox (window : Window graph) (closed cutoff : Nat)
    (seen : List (Packet graph)) : List (CountEvidence graph) :=
  (selectedReports seen).filter fun evidence =>
    window.inspectAt closed + window.reportDelay evidence ≤ cutoff

theorem builderInbox_capacity (window : Window graph) (closed cutoff : Nat)
    (seen : List (Packet graph)) :
    (builderInbox window closed cutoff seen).length ≤ Fintype.card Player :=
  (List.length_filter_le _ _).trans (selectedReports_capacity seen)

theorem delivered_reports_eq_builderInbox (window : Window graph) (closed cutoff : Nat)
    (seen : List (Packet graph)) :
    EvidenceReport.deliveredEvidence (cutoff + 1) (scheduledReports window closed seen) =
      builderInbox window closed cutoff seen := by
  unfold scheduledReports builderInbox EvidenceReport.deliveredEvidence
  rw [List.filter_map]
  simp only [List.map_map, Function.comp_def, Nat.add_le_add_iff_right]
  exact List.map_id _

/-- The verifier checks the carried sender history, including every lower
serial. A claim alone cannot make the verdict true. -/
def accepted (reports : List (CountEvidence graph)) (who : Player) : Bool := by
  classical
  exact decide (∃ evidence ∈ reports, evidence.2.sender = who ∧
    evidence.2 ∈ observedCountReports evidence.1)

def audit (window : Window graph) (closed : Nat) (traffic : List (nativeApp).TrafficRecord) :
    Player → Bool :=
  let seen := watcherArchive timeouts leaks window closed traffic
  accepted (builderInbox window closed (window.inspectAt closed + window.reportBound) seen)

theorem delivered_reports_eq_selected (window : Window graph) (closed : Nat)
    (seen : List (Packet graph)) :
    EvidenceReport.deliveredEvidence (window.settleAt closed)
      (scheduledReports window closed seen) = selectedReports seen := by
  unfold scheduledReports
  induction selectedReports seen with
  | nil => rfl
  | cons first rest ih =>
    have met : window.inspectAt closed + window.reportDelay first + 1 ≤ window.settleAt closed :=
      Nat.add_le_add_right (Nat.add_le_add_left (window.delivers first) _) _
    simpa only [EvidenceReport.deliveredEvidence, List.map_cons, List.filter_cons,
      met, decide_true, ite_true] using congrArg (first :: ·) ih

theorem accepts_iff_seen (seen : List (Packet graph)) (who : Player) :
    accepted (selectedReports seen) who = true ↔
      ((observedCountReports seen).find? (fun message => message.sender == who)).isSome := by
  classical
  rw [accepted, decide_eq_true_eq]
  constructor
  · rintro ⟨evidence, member, owner, valid⟩
    unfold selectedReports at member
    obtain ⟨sender, _, selected⟩ := List.mem_filterMap.mp member
    obtain ⟨packet, found, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact List.find?_isSome.mpr ⟨packet, valid, by simp [owner]⟩
  · intro reported
    obtain ⟨packet, read⟩ := Option.isSome_iff_exists.mp reported
    have found := (List.find?_eq_some_iff_append.mp read).1
    exact ⟨(seen, packet), List.mem_filterMap.mpr
      ⟨who, by simp, by simp [read]⟩, beq_iff_eq.mp found, List.mem_of_find?_eq_some read⟩

omit [Fintype Player] in
/-- The verifier cannot charge on an authentic report archive unless its
named sender actually violated the count rule, regardless of how reports are
selected or repeated. -/
theorem accepted_sound (network : MessageNetwork Player (WitnessedPacket graph))
    (unique : network.UniqueIds) (reports : List (CountEvidence graph))
    (authentic : ∀ evidence ∈ reports, evidence.1 ⊆ network.inputs)
    (who : Player) (charged : accepted reports who = true) :
    ∃ packet ∈ network.inputs, packet.sender = who ∧
      countPermits network.inputs packet = false := by
  classical
  rw [accepted, decide_eq_true_eq] at charged
  obtain ⟨evidence, included, owner, checked⟩ := charged
  obtain ⟨seen, _, violation⟩ := (mem_observedCountReports network unique _
    (authentic evidence included) evidence.2).mp checked
  exact ⟨evidence.2, authentic evidence included seen, owner, violation⟩

/-- Complete synchrony is stronger than local evidence requires. A watcher
can charge exactly when a visible violation has all lower sender serials
visible. Repeated copies of a signed envelope introduce no new serial. -/
theorem accepts_iff_certifiable_violation
    (network : MessageNetwork Player (WitnessedPacket graph)) (unique : network.UniqueIds)
    (seen : List (Packet graph)) (authentic : seen ⊆ network.inputs) (who : Player) :
    accepted (selectedReports seen) who = true ↔
      ∃ packet ∈ seen, packet.sender = who ∧
        (∀ n < packet.id.2, (who, n) ∈ seen.map Message.id) ∧
        countPermits network.inputs packet = false := by
  rw [accepts_iff_seen, List.find?_isSome]
  constructor
  · rintro ⟨packet, reported, own⟩
    obtain ⟨present, lower, bad⟩ :=
      (mem_observedCountReports network unique seen authentic packet).mp reported
    have owner := beq_iff_eq.mp own
    exact ⟨packet, present, owner, fun n below => owner ▸ lower n below, bad⟩
  · rintro ⟨packet, present, rfl, lower, bad⟩
    exact ⟨packet, (mem_observedCountReports network unique seen authentic packet).mpr
      ⟨present, lower, bad⟩, by simp⟩

open Classical in
/-- Exact collection requires one verifiable witness for each violating
sender. The archive may omit any other traffic. -/
theorem verdict_eq_iff_covered
    (network : MessageNetwork Player (WitnessedPacket graph)) (unique : network.UniqueIds)
    (seen : List (Packet graph)) (authentic : seen ⊆ network.inputs) :
    (accepted (selectedReports seen) = fun who => decide
      (∃ packet ∈ network.inputs, packet.sender = who ∧
        countPermits network.inputs packet = false)) ↔
    ∀ who, (∃ packet ∈ network.inputs, packet.sender = who ∧
        countPermits network.inputs packet = false) →
      ∃ packet ∈ seen, packet.sender = who ∧
        (∀ n < packet.id.2, (who, n) ∈ seen.map Message.id) ∧
        countPermits network.inputs packet = false := by
  classical
  constructor
  · intro equal who violation
    apply (accepts_iff_certifiable_violation network unique seen authentic who).mp
    rw [equal, decide_eq_true_eq]
    exact violation
  · intro covered
    funext who
    rw [Bool.eq_iff_iff, accepts_iff_certifiable_violation network unique seen authentic who,
      decide_eq_true_eq]
    exact ⟨fun ⟨packet, arrived, owner, _, bad⟩ => ⟨packet, authentic arrived, owner, bad⟩,
      covered who⟩

/-- A network can rebroadcast authentic copies freely when it has already
delivered the envelopes in question. The verifier uses membership and
authenticated serials, so neither multiplicity nor order changes a charge. -/
theorem relay_copies_preserve_charges
    (network : MessageNetwork Player (WitnessedPacket graph)) (unique : network.UniqueIds)
    (seen copies : List (Packet graph)) (authentic : seen ⊆ network.inputs)
    (duplicate : copies ⊆ seen) :
    accepted (selectedReports (seen ++ copies)) = accepted (selectedReports seen) := by
  have same (packet : Packet graph) : packet ∈ seen ++ copies ↔ packet ∈ seen :=
    ⟨fun present => (List.mem_append.mp present).elim id (fun found => duplicate found),
      fun present => List.mem_append_left _ present⟩
  have identifiers (id : MessageId Player) :
      id ∈ (seen ++ copies).map Message.id ↔ id ∈ seen.map Message.id := by
    simp only [List.mem_map]
    exact exists_congr fun packet => and_congr_left' (same packet)
  funext who
  rw [Bool.eq_iff_iff, accepts_iff_certifiable_violation network unique _ _ who,
    accepts_iff_certifiable_violation network unique seen authentic who]
  · simp only [same, identifiers]
  · exact fun packet member => authentic ((same packet).mp member)

/-- This compiler-facing service collects all evidence. The local settlement
implements its charge vector, which only needs one report per sender. -/
def fullRate : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩

abbrev referenceService : EvidenceReportService (CountEvidence graph) :=
  EvidenceReportService.thinned fullRate fullRate

omit [DecidableEq Player] [Fintype Player] in
theorem referenceService_sample (actual : List (CountEvidence graph)) :
    (referenceService : EvidenceReportService (CountEvidence graph)).sample actual =
      PMF.pure actual := by
  rw [EvidenceReportService.sample,
    show (referenceService (graph := graph)).observations actual =
      EvidenceReportService.erase fullRate actual from rfl]
  simp only [EvidenceReportService.thinned_delivered_distribution, EvidenceReportService.erase,
    fullRate, mix_one, PMF.pure_bind]

/-- For every legal trace, the local reports delivered by the reserved
settlement time produce the reference charge vector. The comparison includes
invalid packets and rejected inclusions. -/
theorem audit_eq_reference (window : Window graph)
    (initial : PMF (nativeApp).State) (horizon : Nat) (scheduler : (nativeApp).Scheduler)
    (control : (nativeApp).Control)
    (trace : ((nativeApp).protocol initial horizon scheduler).Trace (some control)) :
    PMF.pure (audit timeouts leaks window control.execution.application.clock
      ((nativeApp).executionTraffic control.execution)) =
      countAudit timeouts leaks (referenceService (graph := graph)).sample
        ((nativeApp).executionTraffic control.execution) := by
  let traffic := (nativeApp).executionTraffic control.execution
  have emissions : ∀ record ∈ traffic,
      record.observation.clock ≤ control.execution.application.clock :=
    emission_clock_le timeouts leaks initial horizon scheduler trace control rfl
  have inputs : traffic.map ReactiveApplication.TrafficRecord.envelope =
      control.execution.network.inputs :=
    (nativeApp).stateTraffic_inputs initial horizon scheduler trace
  unfold countAudit ReactiveApplication.sampledTrafficAudit
  rw [referenceService_sample, PMF.pure_map]
  congr 1
  funext who
  change accepted _ who = decide _
  rw [show builderInbox window control.execution.application.clock
      (window.inspectAt control.execution.application.clock + window.reportBound) _ = _ from
    (delivered_reports_eq_builderInbox window _ _ _).symm.trans
      (delivered_reports_eq_selected window _ _)]
  let seen := watcherArchive timeouts leaks window control.execution.application.clock traffic
  have seenIff (packet : Packet graph) :
      packet ∈ seen ↔ packet ∈ control.execution.network.inputs := by
    change packet ∈ watcherArchive timeouts leaks window _ traffic ↔ _
    rw [mem_watcherArchive timeouts leaks window _ traffic emissions, inputs]
  have detector := observedCountReports_sender_history timeouts leaks initial horizon scheduler
    control trace who seen (fun packet present => (seenIff packet).mp present)
    (fun packet present _ => (seenIff packet).mpr present)
  rw [Bool.eq_iff_iff, accepts_iff_seen, detector, decide_eq_true_eq]
  constructor
  · rintro ⟨packet, present, owner, bad⟩
    rw [← inputs] at present
    obtain ⟨record, sent, rfl⟩ := List.mem_map.mp present
    refine ⟨countEvidence timeouts leaks traffic record, List.mem_map_of_mem sent, owner, ?_⟩
    change countPermits (traffic.map ReactiveApplication.TrafficRecord.envelope) record.envelope =
      false
    rwa [inputs]
  · rintro ⟨evidence, present, owner, bad⟩
    obtain ⟨record, sent, rfl⟩ := List.mem_map.mp present
    refine ⟨record.envelope, inputs ▸ List.mem_map_of_mem sent, owner, ?_⟩
    change countPermits (traffic.map ReactiveApplication.TrafficRecord.envelope) record.envelope =
      false at bad
    rwa [inputs] at bad

end VegasExperiments.LocalCountSettlement
