module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.RetainedQueueBackend
public import VegasExperiments.AgeGossip
public import Vegas.Examples.OddsEvensSetup
public import Vegas.Game.SourceServiceFacts
public import Vegas.Pending.ReadyRosterService

@[expose] public section

/-! # An earlier packet enlarges the raw response menu -/

noncomputable section

namespace VegasExperiments.RetainedQueueWitness

open Vegas Vegas.Examples Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability
open ReactiveApplication

abbrev Player := OddsEvens.Player
abbrev graph := OddsEvens.setup.dataflowGraph
abbrev compiled := OddsEvens.compiled
abbrev timeouts := rosterTimeouts graph
abbrev initial := Vegas.initialDistribution OddsEvens.setup
abbrev inputs := OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs
abbrev Packet := RetainedQueueBackend.Packet graph
abbrev Observation := RetainedQueueBackend.Observation graph
abbrev menu (observe : Observation) := OddsEvens.bounds.rawMenu timeouts observe

def calendar : RetainedQueueBackend.Calendar graph where
  poll event := if event.val = 0 then [false, true] else [true, false]
  covers := by
    intro event who _
    by_cases first : event.val = 0 <;> cases who <;> simp [first]

abbrev horizon := RetainedQueueBackend.horizon graph calendar
abbrev delayedGossip : Observation := AgeGossip.fixedDelay (fun _ _ => 1)
abbrev physical := RetainedQueueBackend.app graph delayedGossip
abbrev scheduler : physical.Scheduler :=
  readyRosterScheduler graph delayedGossip calendar.poll (idleNetwork timeouts delayedGossip)
abbrev raw := (menu delayedGossip).protocol initial horizon scheduler

def malformed (request : EvidenceRequest compiled) : physical.Action :=
  ⟨some ⟨⟨.malformed ⟨.bool, false⟩, none⟩, request⟩⟩

def initialState : physical.State :=
  State.initial (OddsEvens.setup.eventInputs (Env.empty (CellVal simpleExpr)))

def beginning : physical.Execution := Execution.initial physical initialState

def recorded (before after : physical.Execution) (command : physical.Command) :
    physical.Execution :=
  { after with environmentRecall := before.environmentRecall ++
      [⟨before.observeEnvironment physical, command⟩] }

def firstCallback : physical.Execution :=
  beginning.sampledActivation physical false ∅

def emitted : physical.Execution :=
  firstCallback.respond physical false (malformed .none)

def earlyCallback : physical.Execution :=
  emitted.sampledActivation physical true ∅

def afterEarlyRead : physical.Execution := earlyCallback.respond physical true ⟨none⟩

def afterLane : physical.Execution := recorded afterEarlyRead afterEarlyRead .wait

def laterTick : physical.Execution :=
  recorded afterLane
    { afterLane with application :=
        ({ afterLane.application with clock := afterLane.application.clock + 1 }).drain }
    (.application .advanceClock)

def firstEvent : compiled.EventId := ⟨0, by decide⟩

def afterExpiry : physical.Execution :=
  recorded laterTick
    { laterTick with application := (expire timeouts laterTick.application firstEvent).drain }
    (.application (.expire firstEvent))

def oldPacket : Packet :=
  ⟨(false, 0), ⟨.malformed ⟨.bool, false⟩, none, none⟩⟩

def laterCallback : physical.Execution :=
  afterExpiry.sampledActivation physical true {oldPacket.id}

private theorem player_slot (execution : physical.Execution) (event : compiled.EventId)
    (who : Player)
    (planned : (rosterPlan graph calendar.poll)[execution.environmentRecall.length]? =
      some (event, .player who))
    (ready : (execution.observeEnvironment physical).application.EventReady event) :
    scheduler execution.environmentRecall (execution.observeEnvironment physical) =
      PMF.pure (.activate who) := by
  simp only [scheduler, readyRosterScheduler, planned, ready, ↓reduceIte]

private theorem lane_wait :
    scheduler afterEarlyRead.environmentRecall
      (afterEarlyRead.observeEnvironment physical) = PMF.pure .wait := by
  have planned : (rosterPlan graph calendar.poll)[afterEarlyRead.environmentRecall.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.includeLatest firstEvent false) := rfl
  rw [scheduler, readyRosterScheduler, planned, rosterScheduler, planned]
  change PMF.pure (reactiveLatest timeouts delayedGossip firstEvent false
    (afterEarlyRead.observeEnvironment physical)) = _
  rfl

private theorem clock_step :
    scheduler afterLane.environmentRecall (afterLane.observeEnvironment physical) =
      PMF.pure (.application .advanceClock) := by
  have planned : (rosterPlan graph calendar.poll)[afterLane.environmentRecall.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.tick) := rfl
  rw [scheduler, readyRosterScheduler, planned, rosterScheduler, planned]
  have incomplete : ¬ rosterBlockCompleted graph delayedGossip calendar.poll
      afterLane.environmentRecall (afterLane.observeEnvironment physical) ⟨0, by decide⟩ := by
    change ¬ (⟨0, by decide⟩ : compiled.EventId) ∈ ([] : List compiled.EventId)
    exact List.not_mem_nil
  change PMF.pure (if rosterBlockCompleted graph delayedGossip calendar.poll
      afterLane.environmentRecall (afterLane.observeEnvironment physical) ⟨0, by decide⟩ then
        (.wait : physical.Command)
      else .application .advanceClock) = _
  rw [ite_eq_right incomplete]

private theorem scheduled_expiry :
    scheduler laterTick.environmentRecall (laterTick.observeEnvironment physical) =
      PMF.pure (.application (.expire firstEvent)) := by
  have planned : (rosterPlan graph calendar.poll)[laterTick.environmentRecall.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.expire firstEvent) := rfl
  rw [scheduler, readyRosterScheduler, planned, rosterScheduler, planned]
  rfl

def environmentTrace {remaining : Nat} {before next : physical.Execution}
    (trace : (raw).Trace (some ⟨remaining + 1, none, before⟩)) (command : physical.Command)
    (chosen : scheduler before.environmentRecall
      (before.observeEnvironment physical) = PMF.pure command)
    (moved : next ∈ (before.environmentStep physical command).support) :
    (raw).Trace (some ⟨remaining, command.actor? physical, next⟩) := by
  have legal : (raw).Legal (some ⟨remaining + 1, none, before⟩) (fun _ => none) := by
    refine ⟨fun impossible => Nat.noConfusion impossible.1, fun who => ?_⟩
    intro impossible
    cases impossible
  refine trace.extend (fun _ => none) legal ?_
  change some (⟨remaining, command.actor? physical, next⟩ : physical.Control) ∈
    (((scheduler before.environmentRecall (before.observeEnvironment physical)).bind
      fun cmd => (before.environmentStep physical cmd).map fun execution =>
        some (⟨remaining, cmd.actor? physical, execution⟩ : physical.Control))).support
  rw [chosen, PMF.pure_bind]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, moved, rfl⟩

def playerTrace {remaining : Nat} {before : physical.Execution} (who : Player)
    (trace : (raw).Trace (some ⟨remaining, some who, before⟩)) (response : physical.Action)
    (allowed : response ∈ (menu delayedGossip).actions who (before.logs who)
      (before.observe physical who)) :
    (raw).Trace (some ⟨remaining, none, before.respond physical who response⟩) := by
  let joint := (raw).singletonJoint who (some response)
  have legal : (raw).Legal (some ⟨remaining, some who, before⟩) joint := by
    refine ⟨fun impossible => ?_, fun i => ?_⟩
    · cases impossible.2
    by_cases same : i = who
    · subst i
      simp only [joint, singletonJoint, ↓reduceDIte]
      exact ⟨rfl, allowed⟩
    · simp only [joint, singletonJoint, same, ↓reduceDIte]
      exact fun active => same (Option.some.inj active).symm
  refine trace.extend joint legal ?_
  change some (⟨remaining, none, before.respond physical who response⟩ : physical.Control) ∈
    (PMF.pure (some (⟨remaining, none, before.respond physical who
      ((joint who).getD ⟨none⟩)⟩ : physical.Control))).support
  rw [PMF.mem_support_pure_iff]
  simp [joint]

private theorem initial_pure : initial = PMF.pure initialState := by
  have same : initial = rosterInitialDistribution graph inputs :=
    serviceInitialDistribution_eq_inputs (deps := OddsEvens.setup.informationDependencies) _
  rw [same]
  simp [rosterInitialDistribution, inputs, initialState, OddsEvens.setup, PMF.pure_map]

private def startTrace : (raw).Trace (some ⟨horizon, none, beginning⟩) := by
  have legal : (raw).Legal none (fun _ => none) := ⟨id, fun _ impossible => by cases impossible⟩
  refine Trace.extend Trace.start (fun _ => none) legal ?_
  change some (⟨horizon, none, beginning⟩ : physical.Control) ∈
    (initial.map (fun state =>
      some (⟨horizon, none, Execution.initial physical state⟩ : physical.Control))).support
  rw [initial_pure, PMF.pure_map, PMF.mem_support_pure_iff]
  rfl

private theorem malformed_allowed :
    malformed .none ∈ (menu delayedGossip).actions false (firstCallback.logs false)
      (firstCallback.observe physical false) := by
  unfold menu MessageBounds.rawMenu
  rw [ResponseMenu.fromSubmissions_mem]
  change WitnessedSubmission.mk _ .none ∈ OddsEvens.bounds.submissions _
  rw [MessageBounds.submissions_mem]
  exact ⟨⟨Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩, trivial⟩, trivial⟩

private theorem silent_allowed (execution : physical.Execution) (who : Player) :
    ⟨none⟩ ∈ (menu delayedGossip).actions who (execution.logs who)
      (execution.observe physical who) := by
  unfold menu MessageBounds.rawMenu
  rw [ResponseMenu.fromSubmissions_mem]
  trivial

private theorem activation_support (before : physical.Execution) (who : Player)
    (ids : Finset (MessageId Player))
    (sample : delayedGossip who (before.observationContext physical) = PMF.pure ids) :
    before.sampledActivation physical who ids ∈
      (before.environmentStep physical (.activate who)).support := by
  rw [Execution.activation_samples, show physical.observePending who (before.observationContext _) =
    PMF.pure ids from sample, PMF.pure_map, PMF.mem_support_pure_iff]

private theorem tick_moves :
    laterTick ∈ (afterLane.environmentStep physical (.application .advanceClock)).support := by
  have step : physical.environment afterLane.application .advanceClock =
      PMF.pure ({ afterLane.application with clock := afterLane.application.clock + 1 }.drain) := by
    change (PMF.pure _).map State.drain = _
    rw [PMF.pure_map]
  simp only [Execution.environmentStep, step, PMF.pure_map, PMF.mem_support_pure_iff]
  rfl

private theorem expiry_moves :
    afterExpiry ∈
      (laterTick.environmentStep physical (.application (.expire firstEvent))).support := by
  have step : physical.environment laterTick.application (.expire firstEvent) =
      PMF.pure ((expire timeouts laterTick.application firstEvent).drain) := by
    change (PMF.pure _).map State.drain = _
    rw [PMF.pure_map]
  simp only [Execution.environmentStep, step, PMF.pure_map, PMF.mem_support_pure_iff]
  rfl

private theorem early_sample :
    delayedGossip true (emitted.observationContext physical) = PMF.pure ∅ := by
  change AgeGossip.fixedDelay (fun _ _ => 1) true ⟨[oldPacket], [oldPacket], 0, [(0, 0)]⟩ = _
  exact (AgeGossip.fixedDelay_distinguishes_ages true oldPacket 0 1 (by decide)).1

private theorem late_sample :
    delayedGossip true (afterExpiry.observationContext physical) = PMF.pure {oldPacket.id} := by
  have clock : afterExpiry.application.clock = 1 := rfl
  have snapshots : (afterExpiry.observationContext physical).history =
      [(0, 0), (0, 1), (0, 1), (0, 1), (1, 1)] := rfl
  have sent : AgeGossip.emittedAt (afterExpiry.observationContext physical) oldPacket.id =
      some 0 := by
    simp [AgeGossip.emittedAt, snapshots, show (afterExpiry.observationContext physical).inputs =
      [oldPacket] from rfl, List.idxOf?_cons]
  change PMF.pure ((([oldPacket] : List Packet).filter fun packet =>
    ((AgeGossip.emittedAt (afterExpiry.observationContext physical) packet.id).bind
      (fun sent => some (sent + 1))).any (· ≤ (afterExpiry.observationContext physical).clock)).map
        Message.id).toFinset = _
  simp [sent, show (afterExpiry.observationContext physical).clock = 1 from clock]

/-- The first read misses and the later read sees the same authentic
packet. Its age changes while the pending pool is unchanged. -/
theorem samples_change_with_age :
    emitted.network.pending = afterExpiry.network.pending ∧
      delayedGossip true (emitted.observationContext physical) = PMF.pure ∅ ∧
      delayedGossip true (afterExpiry.observationContext physical) = PMF.pure {oldPacket.id} :=
  ⟨rfl, early_sample, late_sample⟩

/-- A pending-list sampler gives the same response law at these two reading
opportunities. The delayed transport gives different laws. -/
theorem no_pending_only_sampler :
    ¬ ∃ sample : Player → List Packet → PMF (Finset (MessageId Player)),
      sample true emitted.network.pending = delayedGossip true
          (emitted.observationContext physical) ∧
      sample true afterExpiry.network.pending = delayedGossip true
          (afterExpiry.observationContext physical) := by
  rintro ⟨sample, early, late⟩
  rw [early_sample] at early
  rw [late_sample, ← samples_change_with_age.1, early] at late
  have member : (∅ : Finset (MessageId Player)) ∈ (PMF.pure {oldPacket.id}).support :=
    late ▸ (PMF.mem_support_pure_iff _ _).mpr rfl
  have equal := (PMF.mem_support_pure_iff _ _).mp member
  exact (Finset.notMem_empty oldPacket.id) (equal.symm ▸ Finset.mem_singleton_self _)

/-- An actual legal history in the raw bounded menu reaches a new callback
with an authentic envelope emitted in the previous clock tick. -/
theorem witnessedTrace : Nonempty ((raw).Trace (some ⟨horizon - 6, some true, laterCallback⟩)) := by
  refine ⟨?_⟩
  have first := environmentTrace startTrace (.activate false)
    (player_slot beginning firstEvent false rfl (by decide))
    (activation_support beginning false ∅ rfl)
  have issued := playerTrace false first (malformed .none) malformed_allowed
  have early := environmentTrace issued (.activate true)
    (player_slot emitted firstEvent true rfl (by decide))
    (activation_support emitted true ∅ early_sample)
  have silence := playerTrace true early ⟨none⟩ (silent_allowed earlyCallback true)
  have skipped := environmentTrace silence .wait lane_wait
    (next := afterLane) (by
      rw [Execution.environmentStep, PMF.pure_map, PMF.mem_support_pure_iff]; rfl)
  have tick := environmentTrace skipped (.application .advanceClock) clock_step tick_moves
  have expired := environmentTrace tick (.application (.expire firstEvent)) scheduled_expiry
    expiry_moves
  exact environmentTrace expired (.activate true)
    (player_slot afterExpiry ⟨1, by decide⟩ true rfl (by decide))
    (activation_support afterExpiry true {oldPacket.id} late_sample)

/-- At reception the envelope is older than the originating block, remains
pending, and is available as a forwarding input to the ordinary raw menu. -/
theorem delayed_forwarding :
    emitted.application.clock < laterCallback.application.clock ∧
      oldPacket ∈ laterCallback.network.pending ∧
      malformed (.forward oldPacket.id) ∈ (menu delayedGossip).actions true
        (laterCallback.logs true) (laterCallback.observe physical true) := by
  have tick := reactive_environmentStep_clock timeouts delayedGossip afterLane laterTick
    (.application .advanceClock) tick_moves
  have expiry := reactive_environmentStep_clock timeouts delayedGossip laterTick afterExpiry
    (.application (.expire firstEvent)) expiry_moves
  have now : laterCallback.application.clock = emitted.application.clock + 1 :=
    (expiry.trans (Nat.add_zero _)).trans tick
  refine ⟨by omega, ?_, ?_⟩
  · exact List.mem_singleton.mpr rfl
  · unfold menu MessageBounds.rawMenu
    rw [ResponseMenu.fromSubmissions_mem]
    change WitnessedSubmission.mk _ (.forward oldPacket.id) ∈ OddsEvens.bounds.submissions _
    rw [MessageBounds.submissions_mem]
    exact ⟨⟨Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩, trivial⟩,
      ⟨oldPacket, by
        change oldPacket ∈ [oldPacket]
        exact List.mem_singleton.mpr rfl, rfl⟩⟩

/-- At the earlier read the recipient cannot cite the still undelivered
envelope. -/
theorem forwarding_unavailable_before_arrival :
    malformed (.forward oldPacket.id) ∉ (menu delayedGossip).actions true
      (earlyCallback.logs true) (earlyCallback.observe physical true) := by
  unfold menu MessageBounds.rawMenu
  rw [ResponseMenu.fromSubmissions_mem]
  change WitnessedSubmission.mk _ (.forward oldPacket.id) ∉ OddsEvens.bounds.submissions _
  rw [MessageBounds.submissions_mem]
  rintro ⟨_, ⟨packet, present, _⟩⟩
  change packet ∈ ([] : List Packet) at present
  exact List.not_mem_nil present

end VegasExperiments.RetainedQueueWitness
