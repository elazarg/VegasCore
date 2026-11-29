module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OddsEvensRetainedQueue

@[expose] public section

/-! # An earlier packet enlarges the raw response menu -/

noncomputable section

namespace VegasExperiments.RetainedQueueWitness

open Vegas Vegas.Examples Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability
open OddsEvensRetainedQueue (Player graph compiled timeouts horizon initial scheduler calendar
  peerGossip menu)
open ReactiveApplication

abbrev physical := OddsEvensRetainedQueue.app peerGossip
abbrev raw := (menu peerGossip).protocol initial horizon (scheduler peerGossip)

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

def retryCallback : physical.Execution :=
  emitted.sampledActivation physical false ∅

def afterRetry : physical.Execution := retryCallback.respond physical false ⟨none⟩

def afterLane : physical.Execution := recorded afterRetry afterRetry .wait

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

def oldPacket : OddsEvensRetainedQueue.Packet :=
  ⟨(false, 0), ⟨.malformed ⟨.bool, false⟩, none, none⟩⟩

def laterCallback : physical.Execution :=
  afterExpiry.sampledActivation physical true {oldPacket.id}

-- The following calculations use the first two event blocks of the actual
-- roster. Their first polled participants are distinct.
private theorem player_slot_first (past : List physical.EnvironmentEntry)
    (length : past.length = 0) (view : physical.EnvironmentView) :
    scheduler peerGossip past view = PMF.pure (.activate false) := by
  have planned : (rosterPlan graph calendar.poll)[past.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.player false) := by rw [length]; rfl
  rw [scheduler, RetainedQueueBackend.scheduler, rosterScheduler, planned]
  rfl

private theorem player_slot_retry (past : List physical.EnvironmentEntry)
    (length : past.length = 1) (view : physical.EnvironmentView) :
    scheduler peerGossip past view = PMF.pure (.activate false) := by
  have planned : (rosterPlan graph calendar.poll)[past.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.player false) := by rw [length]; rfl
  rw [scheduler, RetainedQueueBackend.scheduler, rosterScheduler, planned]
  rfl

private theorem player_slot_later (past : List physical.EnvironmentEntry)
    (length : past.length = 5) (view : physical.EnvironmentView) :
    scheduler peerGossip past view = PMF.pure (.activate true) := by
  have planned : (rosterPlan graph calendar.poll)[past.length]? =
      some (⟨1, by decide⟩, ServiceInstruction.player true) := by rw [length]; rfl
  rw [scheduler, RetainedQueueBackend.scheduler, rosterScheduler, planned]
  rfl

private theorem lane_wait :
    scheduler peerGossip afterRetry.environmentRecall (afterRetry.observeEnvironment physical) =
      PMF.pure .wait := by
  have planned : (rosterPlan graph calendar.poll)[afterRetry.environmentRecall.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.includeLatest firstEvent false) := rfl
  rw [scheduler, RetainedQueueBackend.scheduler, rosterScheduler, planned]
  change PMF.pure (reactiveLatest timeouts peerGossip firstEvent false
    (afterRetry.observeEnvironment physical)) = _
  rfl

private theorem clock_step :
    scheduler peerGossip afterLane.environmentRecall (afterLane.observeEnvironment physical) =
      PMF.pure (.application .advanceClock) := by
  have planned : (rosterPlan graph calendar.poll)[afterLane.environmentRecall.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.tick) := rfl
  rw [scheduler, RetainedQueueBackend.scheduler, rosterScheduler, planned]
  have incomplete : ¬ rosterBlockCompleted graph peerGossip calendar.poll
      afterLane.environmentRecall (afterLane.observeEnvironment physical) ⟨0, by decide⟩ := by
    change ¬ (⟨0, by decide⟩ : compiled.EventId) ∈ ([] : List compiled.EventId)
    exact List.not_mem_nil
  change PMF.pure (if rosterBlockCompleted graph peerGossip calendar.poll
      afterLane.environmentRecall (afterLane.observeEnvironment physical) ⟨0, by decide⟩ then
        (.wait : physical.Command)
      else .application .advanceClock) = _
  rw [ite_eq_right incomplete]

private theorem scheduled_expiry :
    scheduler peerGossip laterTick.environmentRecall (laterTick.observeEnvironment physical) =
      PMF.pure (.application (.expire firstEvent)) := by
  have planned : (rosterPlan graph calendar.poll)[laterTick.environmentRecall.length]? =
      some (⟨0, by decide⟩, ServiceInstruction.expire firstEvent) := rfl
  rw [scheduler, RetainedQueueBackend.scheduler, rosterScheduler, planned]
  rfl

def environmentTrace {remaining : Nat} {before next : physical.Execution}
    (trace : (raw).Trace (some ⟨remaining + 1, none, before⟩)) (command : physical.Command)
    (chosen : scheduler peerGossip before.environmentRecall (before.observeEnvironment physical) =
      PMF.pure command)
    (moved : next ∈ (before.environmentStep physical command).support) :
    (raw).Trace (some ⟨remaining, command.actor? physical, next⟩) := by
  have legal : (raw).Legal (some ⟨remaining + 1, none, before⟩) (fun _ => none) := by
    refine ⟨fun impossible => Nat.noConfusion impossible.1, fun who => ?_⟩
    intro impossible
    cases impossible
  refine trace.extend (fun _ => none) legal ?_
  change some (⟨remaining, command.actor? physical, next⟩ : physical.Control) ∈
    (((scheduler peerGossip before.environmentRecall (before.observeEnvironment physical)).bind
      fun cmd => (before.environmentStep physical cmd).map fun execution =>
        some (⟨remaining, cmd.actor? physical, execution⟩ : physical.Control))).support
  rw [chosen, PMF.pure_bind]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, moved, rfl⟩

def playerTrace {remaining : Nat} {before : physical.Execution} (who : Player)
    (trace : (raw).Trace (some ⟨remaining, some who, before⟩)) (response : physical.Action)
    (allowed : response ∈ (menu peerGossip).actions who (before.logs who)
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
  rw [OddsEvensRetainedQueue.initial_eq]
  simp [rosterInitialDistribution, OddsEvensRetainedQueue.inputs, initialState, OddsEvens.setup,
    PMF.pure_map]

private def startTrace : (raw).Trace (some ⟨horizon, none, beginning⟩) := by
  have legal : (raw).Legal none (fun _ => none) := ⟨id, fun _ impossible => by cases impossible⟩
  refine Trace.extend Trace.start (fun _ => none) legal ?_
  change some (⟨horizon, none, beginning⟩ : physical.Control) ∈
    (initial.map (fun state =>
      some (⟨horizon, none, Execution.initial physical state⟩ : physical.Control))).support
  rw [initial_pure, PMF.pure_map, PMF.mem_support_pure_iff]
  rfl

private theorem malformed_allowed :
    malformed .none ∈ (menu peerGossip).actions false (firstCallback.logs false)
      (firstCallback.observe physical false) := by
  unfold OddsEvensRetainedQueue.menu MessageBounds.rawMenu
  rw [ResponseMenu.fromSubmissions_mem]
  change WitnessedSubmission.mk _ .none ∈ OddsEvens.bounds.submissions _
  rw [MessageBounds.submissions_mem]
  exact ⟨⟨Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩, trivial⟩, trivial⟩

private theorem silent_allowed (execution : physical.Execution) (who : Player) :
    ⟨none⟩ ∈ (menu peerGossip).actions who (execution.logs who)
      (execution.observe physical who) := by
  unfold OddsEvensRetainedQueue.menu MessageBounds.rawMenu
  rw [ResponseMenu.fromSubmissions_mem]
  trivial

private theorem activation_support (before : physical.Execution) (who : Player)
    (ids : Finset (MessageId Player))
    (sample : peerGossip who before.network.pending = PMF.pure ids) :
    before.sampledActivation physical who ids ∈
      (before.environmentStep physical (.activate who)).support := by
  rw [Execution.activation_samples, show physical.observePending who before.network.pending =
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

/-- An actual legal history in the raw bounded menu reaches a new callback
with an authentic envelope emitted in the previous clock tick. -/
theorem witnessedTrace : Nonempty ((raw).Trace (some ⟨horizon - 6, some true, laterCallback⟩)) := by
  refine ⟨?_⟩
  have first := environmentTrace startTrace (.activate false) (player_slot_first _ rfl _)
    (activation_support beginning false ∅ rfl)
  have issued := playerTrace false first (malformed .none) malformed_allowed
  have retry := environmentTrace issued (.activate false) (player_slot_retry _ rfl _)
    (activation_support emitted false ∅ rfl)
  have silence := playerTrace false retry ⟨none⟩ (silent_allowed retryCallback false)
  have skipped := environmentTrace silence .wait lane_wait
    (next := afterLane) (by
      rw [Execution.environmentStep, PMF.pure_map, PMF.mem_support_pure_iff]; rfl)
  have tick := environmentTrace skipped (.application .advanceClock) clock_step tick_moves
  have expired := environmentTrace tick (.application (.expire firstEvent)) scheduled_expiry
    expiry_moves
  exact environmentTrace expired (.activate true) (player_slot_later _ rfl _)
    (activation_support afterExpiry true {oldPacket.id} (by
      unfold peerGossip RetainedQueueBackend.peerGossip RetainedQueueBackend.gossip
      congr 1))

/-- At reception the envelope is older than the originating block, remains
pending, and is available as a forwarding input to the ordinary raw menu. -/
theorem delayed_forwarding :
    emitted.application.clock < laterCallback.application.clock ∧
      oldPacket ∈ laterCallback.network.pending ∧
      malformed (.forward oldPacket.id) ∈ (menu peerGossip).actions true
        (laterCallback.logs true) (laterCallback.observe physical true) := by
  have tick := reactive_environmentStep_clock timeouts peerGossip afterLane laterTick
    (.application .advanceClock) tick_moves
  have expiry := reactive_environmentStep_clock timeouts peerGossip laterTick afterExpiry
    (.application (.expire firstEvent)) expiry_moves
  have now : laterCallback.application.clock = emitted.application.clock + 1 :=
    (expiry.trans (Nat.add_zero _)).trans tick
  refine ⟨by omega, ?_, ?_⟩
  · exact List.mem_singleton.mpr rfl
  · unfold OddsEvensRetainedQueue.menu MessageBounds.rawMenu
    rw [ResponseMenu.fromSubmissions_mem]
    change WitnessedSubmission.mk _ (.forward oldPacket.id) ∈ OddsEvens.bounds.submissions _
    rw [MessageBounds.submissions_mem]
    exact ⟨⟨Finset.mem_image.mpr ⟨false, Finset.mem_univ _, rfl⟩, trivial⟩,
      ⟨oldPacket, by
        change oldPacket ∈ [oldPacket]
        exact List.mem_singleton.mpr rfl, rfl⟩⟩

/-- At that same callback the undisclosed packet cannot be cited when
the recipient's route has supplied no copy. -/
theorem forwarding_requires_reception :
    let unseen := afterExpiry.sampledActivation physical true ∅
    malformed (.forward oldPacket.id) ∉ (menu peerGossip).actions true
      (unseen.logs true) (unseen.observe physical true) := by
  dsimp only
  unfold OddsEvensRetainedQueue.menu MessageBounds.rawMenu
  rw [ResponseMenu.fromSubmissions_mem]
  change WitnessedSubmission.mk _ (.forward oldPacket.id) ∉ OddsEvens.bounds.submissions _
  rw [MessageBounds.submissions_mem]
  rintro ⟨_, ⟨packet, present, _⟩⟩
  change packet ∈ ([] : List OddsEvensRetainedQueue.Packet) at present
  exact List.not_mem_nil present

end VegasExperiments.RetainedQueueWitness
