module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ServiceSettledEvidence
public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Pending.ReactiveRuntime
public import Vegas.Pending.ReactiveCanonicalDecision
public import Vegas.Pending.ReactiveSignedCommitments

@[expose] public section

/-! # Fresh prepared slots are public

A prepared slot of a player stops being fresh only when that player submits a
commitment naming it: registration and freezing touch only the sender's own
handle, inclusion freezes only a handle whose commitment was already submitted,
and no other step changes the catalogue. So at every legal history of the
supplied runtime, under arbitrary responses and every scheduler, a player's
prepared slot is fresh exactly when none of its submitted packets commits to
it (`Vegas.preparedFresh_history`). Submitted packets are public inputs, so the
canonical slot a player's decisions use is a function of the public view and
the inputs (`Vegas.canonicalFreshSlot_eq_publicFreshSlot`): the slot of a
canonical commitment reveals nothing private beyond what the operational state
records.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Generic

variable {graph : EventGraph Player L}

/-- A packet of `who` among `inputs` commits to its prepared slot `serial`. -/
def SlotCommitted (inputs : List (Message Player (WitnessedPacket graph))) (who : Player)
    (serial : Nat) : Prop :=
  ∃ message ∈ inputs, message.sender = who ∧
    ∃ event, message.payload.call = .commitment event (who, .prepared serial)

open Classical in
/-- The canonical slot read from public data: the slot numbered by the player's
completed bindings when no packet of the player commits to it, and otherwise
the least such slot. -/
def publicFreshSlot (inputs : List (Message Player (WitnessedPacket graph))) (who : Player)
    (count : Nat) : Option Nat :=
  if ¬ SlotCommitted inputs who count then some count
  else if uncommitted : ∃ serial, ¬ SlotCommitted inputs who serial then
    some (Nat.find uncommitted)
  else none

/-- Every prepared slot is fresh exactly when no submitted packet of its owner
commits to it. -/
def PreparedFresh (state : EventGraphRuntime.State graph)
    (inputs : List (Message Player (WitnessedPacket graph))) : Prop :=
  ∀ who serial, state.candidates.lookup (who, .prepared serial) = .fresh ↔
    ¬ SlotCommitted inputs who serial

open Classical in
/-- **The canonical slot is public.** Where prepared freshness holds, the
canonical slot of a player's view is read from its public view and the
inputs. -/
theorem canonicalFreshSlot_eq_publicFreshSlot {state : EventGraphRuntime.State graph}
    {inputs : List (Message Player (WitnessedPacket graph))}
    (fresh : PreparedFresh state inputs) (who : Player) :
    canonicalFreshSlot who (state.playerView who) =
      publicFreshSlot inputs who ((state.playerView who).publicView.bindingCount who) := by
  have same : ∀ serial, (state.playerView who).candidates (.prepared serial) = .fresh ↔
      ¬ SlotCommitted inputs who serial := fresh who
  unfold canonicalFreshSlot publicFreshSlot reactiveFreshSlot
  by_cases current : SlotCommitted inputs who ((state.playerView who).publicView.bindingCount who)
  · have notFresh : ¬ (state.playerView who).candidates
        (.prepared ((state.playerView who).publicView.bindingCount who)) = .fresh :=
      fun isFresh => (same _).mp isFresh current
    simp only [notFresh, current, not_true_eq_false, ↓reduceIte]
    by_cases exists_ : ∃ serial, ¬ SlotCommitted inputs who serial
    · have freshExists : ∃ serial, (state.playerView who).candidates (.prepared serial) = .fresh :=
        let ⟨serial, uncommitted⟩ := exists_
        ⟨serial, (same serial).mpr uncommitted⟩
      simp only [freshExists, exists_, ↓reduceDIte]
      congr 1
      apply le_antisymm
      · exact Nat.find_min' freshExists ((same _).mpr (Nat.find_spec exists_))
      · exact Nat.find_min' exists_ ((same _).mp (Nat.find_spec freshExists))
    · have noFresh : ¬ ∃ serial, (state.playerView who).candidates (.prepared serial) = .fresh :=
        fun ⟨serial, isFresh⟩ => exists_ ⟨serial, (same serial).mp isFresh⟩
      simp only [noFresh, exists_, ↓reduceDIte]
  · have isFresh := (same _).mpr current
    simp only [isFresh, current, not_false_eq_true, ↓reduceIte]

omit [DecidableEq Player] in
/-- Appending a packet commits a slot of `who` exactly when an earlier packet
did, or the new packet is `who`'s commitment to it. -/
theorem slotCommitted_append (inputs : List (Message Player (WitnessedPacket graph)))
    (message : Message Player (WitnessedPacket graph)) (who : Player) (serial : Nat) :
    SlotCommitted (inputs ++ [message]) who serial ↔ SlotCommitted inputs who serial ∨
      (message.sender = who ∧ ∃ event, message.payload.call = .commitment event
        (who, .prepared serial)) := by
  unfold SlotCommitted
  constructor
  · rintro ⟨other, member, owner, committed⟩
    rcases List.mem_append.mp member with old | new
    · exact Or.inl ⟨other, old, owner, committed⟩
    · rw [List.mem_singleton.mp new] at owner committed
      exact Or.inr ⟨owner, committed⟩
  · rintro (⟨other, member, owner, committed⟩ | ⟨owner, committed⟩)
    · exact ⟨other, List.mem_append_left _ member, owner, committed⟩
    · exact ⟨message, List.mem_append_right _ (List.mem_singleton.mpr rfl), owner, committed⟩

end Generic

section Runtime

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- A submission keeps freshness of prepared slots in step with the inputs. -/
theorem preparedFresh_submit (state : EventGraphRuntime.State setup.informationGraph)
    (inputs : List (Message Player (WitnessedPacket setup.informationGraph))) (who : Player)
    (material : (application setup timeouts leaks).Submission)
    (message : Message Player (WitnessedPacket setup.informationGraph))
    (sender : message.sender = who) (call : message.payload.call = material.call.packet)
    (fresh : PreparedFresh state inputs) :
    PreparedFresh ((application setup timeouts leaks).submit state who material) (inputs ++
      [message]) := by
  intro owner serial
  rw [slotCommitted_append]
  by_cases same : owner = who
  · subst same
    change (submitStep (material.call.register state owner) owner
      material.call.packet).candidates.lookup (owner, .prepared serial) = .fresh ↔ _
    rw [Submission.candidateAfter_eq]
    unfold Submission.candidateAfter
    have old := fresh owner serial
    cases packet : material.call.packet with
    | commitment event handle =>
        rcases handle with ⟨handleOwner, slot⟩
        by_cases target : handleOwner = owner ∧ (Slot.prepared serial :
            CandidateSlot setup.informationGraph) = slot
        · obtain ⟨rfl, rfl⟩ := target
          have newCommitted : message.sender = handleOwner ∧ ∃ event',
              message.payload.call = .commitment event' (handleOwner, .prepared serial) :=
            ⟨sender, event, call.trans packet⟩
          refine ⟨fun isFresh => ?_, fun uncommitted => (uncommitted (Or.inr newCommitted)).elim⟩
          exfalso
          simp only [true_and, ↓reduceIte] at isFresh
          cases meaning : state.candidates.lookup (handleOwner, Slot.prepared serial) <;>
            rw [meaning] at isFresh
          · cases opening : material.call.opening <;> simp [opening] at isFresh
          · cases isFresh
          · cases isFresh
        · simp only [target, ↓reduceIte, old]
          constructor
          · intro uncommitted committed
            rcases committed with committed | ⟨_, otherEvent, otherCall⟩
            · exact uncommitted committed
            · rw [call, packet] at otherCall
              cases otherCall
              exact target ⟨rfl, rfl⟩
          · intro uncommitted committed
            exact uncommitted (Or.inl committed)
    | opening event handle raw =>
        simp only [old]
        constructor
        · intro uncommitted committed
          rcases committed with committed | ⟨_, otherEvent, otherCall⟩
          · exact uncommitted committed
          · rw [call, packet] at otherCall
            cases otherCall
        · intro uncommitted committed
          exact uncommitted (Or.inl committed)
    | malformed raw =>
        simp only [old]
        constructor
        · intro uncommitted committed
          rcases committed with committed | ⟨_, otherEvent, otherCall⟩
          · exact uncommitted committed
          · rw [call, packet] at otherCall
            cases otherCall
        · intro uncommitted committed
          exact uncommitted (Or.inl committed)
  · have unchanged : ((application setup timeouts leaks).submit state who
    material).candidates.lookup
        (owner, .prepared serial) = state.candidates.lookup (owner, .prepared serial) := by
      change (submitStep (material.call.register state who) who
        material.call.packet).candidates.lookup (owner, .prepared serial) = _
      rw [submitStep_lookup_other _ who owner same]
      rw [Submission.register_eq]
      split
      · rfl
      · rename_i command _
        have view := privateStep_playerView_other state who owner same command
        exact congrFun (congrArg EventGraphRuntime.PlayerView.candidates view) _
    rw [unchanged, fresh owner serial]
    constructor
    · intro uncommitted committed
      rcases committed with committed | ⟨otherSender, _⟩
      · exact uncommitted committed
      · exact same (otherSender.symm.trans sender)
    · intro uncommitted committed
      exact uncommitted (Or.inl committed)

/-- A scheduler command keeps every prepared slot's meaning: inclusion freezes
only the handle of a commitment already submitted, which is no longer fresh. -/
theorem environment_lookup_prepared (execution next : (application setup timeouts leaks).Execution)
    (command : (application setup timeouts leaks).Command)
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support)
    (facts : SettledFacts setup leaks execution)
    (fresh : PreparedFresh execution.application execution.network.inputs)
    (owner : Player) (serial : Nat) :
    next.application.candidates.lookup (owner, .prepared serial) =
      execution.application.candidates.lookup (owner, .prepared serial) := by
  cases command with
  | activate who =>
      unfold ReactiveApplication.Execution.environmentStep at reached
      rw [PMF.support_map] at reached
      obtain ⟨updated, supported, rfl⟩ := reached
      rw [PMF.support_map] at supported
      obtain ⟨_, _, rfl⟩ := supported
      rfl
  | wait =>
      unfold ReactiveApplication.Execution.environmentStep at reached
      rw [PMF.support_map] at reached
      obtain ⟨updated, supported, rfl⟩ := reached
      cases (PMF.mem_support_pure_iff _ _).mp supported
      rfl
  | application command =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      rw [(reactiveApplication_environment_tables timeouts leaks execution.application state
        command changed).2]
  | «include» id =>
      unfold ReactiveApplication.Execution.environmentStep at reached
      rw [PMF.support_map] at reached
      obtain ⟨updated, supported, rfl⟩ := reached
      cases (PMF.mem_support_pure_iff _ _).mp supported
      change (execution.includePending (application setup timeouts leaks)
        id).application.candidates.lookup _ = _
      cases found : execution.network.lookup id with
      | none =>
          simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
            found]
      | some message =>
          obtain ⟨identified, present, _⟩ := includePending_found execution.network id message found
          cases accepted : (application setup timeouts leaks).handle execution.application message
            with
          | none =>
              simp only [ReactiveApplication.Execution.includePending,
                MessageNetwork.includePending, found, accepted, Option.getD_none]
          | some after =>
              have applicationEq :
                  (execution.includePending (application setup timeouts leaks) id).application =
                    after := by
                simp only [ReactiveApplication.Execution.includePending,
                  MessageNetwork.includePending, found, accepted, Option.getD_some]
              rw [applicationEq]
              rcases reactiveHandle_tables_cases timeouts leaks execution.application after
                  message accepted with
                ⟨event, handle, packet, frozen, _accepted, handleOwner⟩ | ⟨_accepted, same⟩
              · rw [frozen]
                by_cases same : (owner, (Slot.prepared serial : CandidateSlot
                  setup.informationGraph)) =
                    handle
                · subst same
                  apply CommitmentCandidates.lookup_freeze_eq_of_not_fresh
                  intro isFresh
                  apply (fresh owner serial).mp isFresh
                  exact ⟨message, facts.carried.pending message present, handleOwner.symm,
                    event, packet⟩
                · exact CommitmentCandidates.lookup_freeze_other _ _ _ same
              · rw [same]

/-- Prepared freshness, with the settled facts it rests on. -/
def FreshFacts (execution : (application setup timeouts leaks).Execution) : Prop :=
  SettledFacts setup leaks execution ∧
    PreparedFresh execution.application execution.network.inputs

theorem freshFacts_serviceInvariant (scheduler : (application setup timeouts leaks).Scheduler) :
    (application setup timeouts leaks).ServiceInvariant scheduler
      (FreshFacts (timeouts := timeouts)) where
  respond execution who action valid := by
    refine ⟨settledFacts_respond execution valid.1 who action, ?_⟩
    rcases action with ⟨transmission⟩
    cases transmission with
    | none => exact valid.2
    | some material =>
        exact preparedFresh_submit (timeouts := timeouts) execution.application
          execution.network.inputs who material _
          rfl rfl valid.2
  environment execution next command valid _ reached := by
    refine ⟨settledFacts_environment ((toInformationGraph_barrierOrdered
      setup.program).revealRelaxedOrdered.actorSerial) execution next command valid.1 reached, ?_⟩
    intro owner serial
    rw [environment_lookup_prepared (timeouts := timeouts) execution next command reached valid.1
      valid.2 owner serial,
      (environmentStep_shape setup leaks execution next command reached).1]
    exact valid.2 owner serial

/-- **Prepared freshness at every history.** At every legal history of the
supplied runtime from its initial law, under arbitrary responses and every
scheduler, a prepared slot is fresh exactly when no submitted packet of its
owner commits to it. -/
theorem preparedFresh_history (horizon : Nat) (scheduler : (application setup timeouts
  leaks).Scheduler)
    {control : (application setup timeouts leaks).Control}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control)) :
    PreparedFresh control.execution.application control.execution.network.inputs :=
  ((freshFacts_serviceInvariant (timeouts := timeouts) scheduler).history
    (initialDistribution setup) horizon
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      refine ⟨settledFacts_initial _, fun owner serial => ?_⟩
      change (EventGraphRuntime.State.initial (graph := setup.informationGraph) _).candidates.lookup
        (owner, .prepared serial) = .fresh ↔ ¬ SlotCommitted [] owner serial
      rw [EventGraphRuntime.State.initial_candidate]
      simp [SlotCommitted])
    trace).2

variable [Fintype Player]
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **One-packet commitments use fresh slots.** At a history of the one-packet
game, a transmission of the one-packet menu committing an event to a prepared
slot of the player carries no evidence, and the slot is fresh before the
response. -/
theorem onePacket_commitment_fresh {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (response : (application setup timeouts leaks).Action)
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (control.execution.logs who) (control.execution.observe (application setup timeouts leaks)
        who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {event : setup.informationGraph.EventId}
    {serial : Nat} (packet : material.call.packet = .commitment event (who, .prepared serial)) :
    control.execution.application.candidates.lookup (who, .prepared serial) = .fresh ∧
      material.evidence = .none := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have recalled := (countRecall_history timeouts) leaks rawTrace
  obtain ⟨effective, permitted⟩ := (bounds.mem_onePacketActions timeouts leaks who _ _
    response).mp member
  have verdict : CountPermits ((application setup timeouts leaks).outputs (control.execution.logs
    who))
      ((localEnvelope timeouts) leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) material) := by
    rcases permitted with silent | ⟨other, otherSends, counted⟩
    · rw [sends] at silent
      cases silent
    · rw [sends] at otherSends
      cases Option.some.inj otherSends
      exact (countPermits_eq_true_iff _ _).mp counted
  have callEq : ((localEnvelope timeouts) leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) material).payload.call =
      material.call.packet := rfl
  have correct := verdict.2.1
  unfold CountCallCorrect at correct
  rw [callEq, packet] at correct
  obtain ⟨_, evidenceNone, _, _, unused⟩ := correct
  refine ⟨?_, ?_⟩
  · refine ((preparedFresh_history (timeouts := timeouts) horizon scheduler rawTrace) who
      serial).mpr ?_
    rintro ⟨message, input, sender, committed, call⟩
    have output : message ∈ (application setup timeouts leaks).outputs (control.execution.logs
      who) := by
      rw [← recalled.1 who]
      exact List.mem_filter.mpr ⟨input, by simp [sender]⟩
    have earlier := earlierOwnPacket_of_output rawTrace who
      ((application setup timeouts leaks).packet ((application setup timeouts leaks).submit
        control.execution.application who material) who (control.execution.network.known who)
          material) message output
    rw [← (localEnvelope_eq_of_recall timeouts) leaks control.execution recalled.1
      recalled.2.1 who material] at earlier
    exact unused message earlier committed call
  · have normal := ((reactiveNormalization timeouts) leaks).menu_normal
      (bounds.rawMenu timeouts leaks) who _ _ response effective
    have materialNormal : material.normalizeReactive who
        (control.execution.observe (application setup timeouts leaks) who).application
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who)) = material := by
      have transmitted := congrArg ReactiveApplication.Action.transmission normal
      rcases response with ⟨transmission⟩
      change transmission = some material at sends
      subst sends
      exact Option.some.inj transmitted
    have evidence := congrArg WitnessedSubmission.evidence materialNormal
    change EvidenceRequest.canonical (ReactiveApplication.ResponseMenu.knownPackets
      (control.execution.logs who) (control.execution.observe (application setup timeouts leaks)
        who))
      (material.evidence.resolve who (material.call.candidateAfter who
        (control.execution.observe (application setup timeouts leaks) who).application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who))) = material.evidence
      at evidence
    rw [show material.evidence.resolve who (material.call.candidateAfter who
        (control.execution.observe (application setup timeouts leaks) who).application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who)) = none
      from evidenceNone] at evidence
    exact evidence.symm

end Runtime

end Vegas
