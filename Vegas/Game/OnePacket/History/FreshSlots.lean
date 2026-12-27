module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Audit.SettledFacts
public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Ledger.Execution.Application
public import Vegas.Ledger.Response.CanonicalDecision
public import Vegas.Ledger.Execution.SignedCommitments

@[expose] public section

/-! # Which slots are fresh is public

A prepared slot of a player stops being fresh only if the player sends a commitment that names it.
So at every legal history, under arbitrary responses and every builder, a slot is fresh exactly
if no packet of the player commits to it (`Vegas.preparedFresh_history`). The slot of a canonical
commitment is therefore a function of public data
(`Vegas.canonicalFreshSlot_eq_publicFreshSlot`) and tells nothing about the value. In the one-packet
game, a commitment that the menu offers names a fresh slot (`Vegas.onePacket_commitment_fresh`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Generic

variable {graph : EventGraph Player L}

/-- A packet of `who` among `inputs` commits to its prepared slot `serial`. -/
def SlotCommitted (inputs : List (Message Player (EnvelopeContent graph))) (who : Player)
    (serial : Nat) : Prop :=
  ∃ message ∈ inputs, message.sender = who ∧
    ∃ event, message.payload.packet = .commitment event (who, .prepared serial)

open Classical in
/-- The canonical slot read from public data: the slot numbered by the player's
completed bindings when no packet of the player commits to it, and otherwise
the least such slot. -/
def publicFreshSlot (inputs : List (Message Player (EnvelopeContent graph))) (who : Player)
    (count : Nat) : Option Nat :=
  if ¬ SlotCommitted inputs who count then some count
  else if uncommitted : ∃ serial, ¬ SlotCommitted inputs who serial then
    some (Nat.find uncommitted)
  else none

/-- Every prepared slot is fresh exactly when no submitted packet of its owner
commits to it. -/
def PreparedFresh (state : Ledger.State graph)
    (inputs : List (Message Player (EnvelopeContent graph))) : Prop :=
  ∀ who serial, state.candidates.lookup (who, .prepared serial) = .fresh ↔
    ¬ SlotCommitted inputs who serial

open Classical in
/-- **The canonical slot is public.** Where prepared freshness holds, the
canonical slot of a player's view is read from its public view and the
inputs. -/
theorem canonicalFreshSlot_eq_publicFreshSlot {state : Ledger.State graph}
    {inputs : List (Message Player (EnvelopeContent graph))}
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
theorem slotCommitted_append (inputs : List (Message Player (EnvelopeContent graph)))
    (message : Message Player (EnvelopeContent graph)) (who : Player) (serial : Nat) :
    SlotCommitted (inputs ++ [message]) who serial ↔ SlotCommitted inputs who serial ∨
      (message.sender = who ∧ ∃ event, message.payload.packet = .commitment event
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

section OnLedger

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

/-- A submission keeps freshness of prepared slots in step with the inputs. -/
theorem preparedFresh_submit (state : Ledger.State setup.programOrderGraph)
    (inputs : List (Message Player (EnvelopeContent setup.programOrderGraph))) (who : Player)
    (material : (application setup deadlines leaks).Submission)
    (message : Message Player (EnvelopeContent setup.programOrderGraph))
    (sender : message.sender = who) (call : message.payload.packet = material.prepared.packet)
    (fresh : PreparedFresh state inputs) :
    PreparedFresh ((application setup deadlines leaks).submit state who material) (inputs ++
      [message]) := by
  intro owner serial
  rw [slotCommitted_append]
  by_cases same : owner = who
  · subst same
    change (submitStep (material.prepared.register state owner) owner
      material.prepared.packet).candidates.lookup (owner, .prepared serial) = .fresh ↔ _
    rw [PreparedPacket.candidateAfter_eq]
    unfold PreparedPacket.candidateAfter
    have old := fresh owner serial
    cases packet : material.prepared.packet with
    | commitment event handle =>
        rcases handle with ⟨handleOwner, slot⟩
        by_cases target : handleOwner = owner ∧ (Slot.prepared serial :
            CandidateSlot setup.programOrderGraph) = slot
        · obtain ⟨rfl, rfl⟩ := target
          have newCommitted : message.sender = handleOwner ∧ ∃ event',
              message.payload.packet = .commitment event' (handleOwner, .prepared serial) :=
            ⟨sender, event, call.trans packet⟩
          refine ⟨fun isFresh => ?_, fun uncommitted => (uncommitted (Or.inr newCommitted)).elim⟩
          exfalso
          simp only [true_and, ↓reduceIte] at isFresh
          cases meaning : state.candidates.lookup (handleOwner, Slot.prepared serial) <;>
            rw [meaning] at isFresh
          · cases opening : material.prepared.opening <;> simp [opening] at isFresh
          · cases isFresh
          · cases isFresh
        · simp only [target, ↓reduceIte, old]
          constructor
          · intro uncommitted committed
            rcases committed with committed | ⟨_, otherEvent, otherPacket⟩
            · exact uncommitted committed
            · rw [call, packet] at otherPacket
              cases otherPacket
              exact target ⟨rfl, rfl⟩
          · intro uncommitted committed
            exact uncommitted (Or.inl committed)
    | opening event handle raw =>
        simp only [old]
        constructor
        · intro uncommitted committed
          rcases committed with committed | ⟨_, otherEvent, otherPacket⟩
          · exact uncommitted committed
          · rw [call, packet] at otherPacket
            cases otherPacket
        · intro uncommitted committed
          exact uncommitted (Or.inl committed)
    | malformed raw =>
        simp only [old]
        constructor
        · intro uncommitted committed
          rcases committed with committed | ⟨_, otherEvent, otherPacket⟩
          · exact uncommitted committed
          · rw [call, packet] at otherPacket
            cases otherPacket
        · intro uncommitted committed
          exact uncommitted (Or.inl committed)
  · have unchanged : ((application setup deadlines leaks).submit state who
    material).candidates.lookup
        (owner, .prepared serial) = state.candidates.lookup (owner, .prepared serial) := by
      change (submitStep (material.prepared.register state who) who
        material.prepared.packet).candidates.lookup (owner, .prepared serial) = _
      rw [submitStep_lookup_other _ who owner same]
      rw [PreparedPacket.register_eq]
      split
      · rfl
      · rename_i command _
        have view := privateStep_playerView_other state who owner same command
        exact congrFun (congrArg Ledger.PlayerView.candidates view) _
    rw [unchanged, fresh owner serial]
    constructor
    · intro uncommitted committed
      rcases committed with committed | ⟨otherSender, _⟩
      · exact uncommitted committed
      · exact same (otherSender.symm.trans sender)
    · intro uncommitted committed
      exact uncommitted (Or.inl committed)

/-- A builder command keeps every prepared slot's meaning: inclusion freezes
only the handle of a commitment already submitted, which is no longer fresh. -/
theorem environment_lookup_prepared (execution next : (application setup deadlines leaks).Execution)
    (command : (application setup deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support)
    (facts : SettledFacts execution)
    (fresh : PreparedFresh execution.application execution.network.inputs)
    (owner : Player) (serial : Nat) :
    next.application.candidates.lookup (owner, .prepared serial) =
      execution.application.candidates.lookup (owner, .prepared serial) := by
  apply environment_lookup_of_freeze deadlines leaks execution next command reached
  intro message present event handle packet handleOwner
  by_cases same : (owner, (Slot.prepared serial : CandidateSlot setup.programOrderGraph)) = handle
  · subst same
    apply CommitmentCandidates.lookup_freeze_eq_of_not_fresh
    intro isFresh
    exact (fresh owner serial).mp isFresh
      ⟨message, facts.carried.pending message present, handleOwner.symm, event, packet⟩
  · exact CommitmentCandidates.lookup_freeze_other _ _ _ same

/-- Prepared freshness, with the settled facts it rests on. -/
def FreshFacts (execution : (application setup deadlines leaks).Execution) : Prop :=
  SettledFacts execution ∧
    PreparedFresh execution.application execution.network.inputs

theorem freshFacts_runInvariant (builder : (application setup deadlines leaks).Builder) :
    (application setup deadlines leaks).RunInvariant builder
      (FreshFacts (deadlines := deadlines)) where
  respond execution who action valid := by
    refine ⟨settledFacts_respond execution valid.1 who action, ?_⟩
    rcases action with ⟨transmission⟩
    cases transmission with
    | none => exact valid.2
    | some material =>
        exact preparedFresh_submit (deadlines := deadlines) execution.application
          execution.network.inputs who material _
          rfl rfl valid.2
  environment execution next command valid _ reached := by
    refine ⟨settledFacts_environment ((toProgramOrderGraph_barrierOrdered
      setup.program).revealRelaxedOrdered.actorSerial) execution next command valid.1 reached, ?_⟩
    intro owner serial
    rw [environment_lookup_prepared (deadlines := deadlines) execution next command reached valid.1
      valid.2 owner serial,
      (environmentStep_shape execution next command reached).1]
    exact valid.2 owner serial

/-- **Prepared freshness at every history.** At every legal history of the
supplied ledger from its initial law, under arbitrary responses and every
builder, a prepared slot is fresh exactly when no submitted packet of its
owner commits to it. -/
theorem preparedFresh_history (horizon : Nat) (builder : (application setup deadlines
  leaks).Builder)
    {control : (application setup deadlines leaks).Control}
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace
      (some control)) :
    PreparedFresh control.execution.application control.execution.network.inputs :=
  ((freshFacts_runInvariant (deadlines := deadlines) builder).history
    (initialDistribution setup) horizon
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      refine ⟨settledFacts_initial _, fun owner serial => ?_⟩
      change (Ledger.State.initial (graph := setup.programOrderGraph) _).candidates.lookup
        (owner, .prepared serial) = .fresh ↔ ¬ SlotCommitted [] owner serial
      rw [Ledger.State.initial_candidate]
      simp [SlotCommitted])
    trace).2

variable [Fintype Player]
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **One-packet commitments use fresh slots.** At a history of the one-packet
game, a transmission of the one-packet menu committing an event to a prepared
slot of the player carries no certificate, and the slot is fresh before the
response. -/
theorem onePacket_commitment_fresh {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) (response : (application setup deadlines leaks).Action)
    (member : response ∈ bounds.onePacketActions deadlines leaks who
      (control.execution.logs who) (control.execution.observe (application setup deadlines leaks)
        who))
    (material : (application setup deadlines leaks).Submission)
    (sends : response.transmission = some material) {event : setup.programOrderGraph.EventId}
    {serial : Nat} (packet : material.prepared.packet = .commitment event (who, .prepared serial)) :
    control.execution.application.candidates.lookup (who, .prepared serial) = .fresh ∧
      material.certificate = .none := by
  have rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace
      (some control) :=
    (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace
  have recalled := countRecall_history deadlines leaks rawTrace
  obtain ⟨effective, permitted⟩ := (bounds.mem_onePacketActions deadlines leaks who _ _
    response).mp member
  have verdict : CountPermits ((application setup deadlines leaks).outputs (control.execution.logs
    who))
      (localEnvelope deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) material) := by
    rcases permitted with silent | ⟨other, otherSends, counted⟩
    · rw [sends] at silent
      cases silent
    · rw [sends] at otherSends
      cases Option.some.inj otherSends
      exact (countPermits_eq_true_iff _ _).mp counted
  have packetEq : (localEnvelope deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who) material).payload.packet =
      material.prepared.packet := rfl
  have correct := verdict.2.1
  unfold CountPacketCorrect at correct
  rw [packetEq, packet] at correct
  obtain ⟨_, evidenceNone, _, _, unused⟩ := correct
  refine ⟨?_, ?_⟩
  · refine ((preparedFresh_history (deadlines := deadlines) horizon builder rawTrace) who
      serial).mpr ?_
    rintro ⟨message, input, sender, committed, call⟩
    have output : message ∈ (application setup deadlines leaks).outputs (control.execution.logs
      who) := by
      rw [← recalled.1 who]
      exact List.mem_filter.mpr ⟨input, by simp [sender]⟩
    have earlier := earlierOwnPacket_of_output rawTrace who
      ((application setup deadlines leaks).packet ((application setup deadlines leaks).submit
        control.execution.application who material) who (control.execution.network.known who)
          material) message output
    rw [← localEnvelope_eq_of_recall deadlines leaks control.execution recalled.1
      recalled.2.1 who material] at earlier
    exact unused message earlier committed call
  · have normal := (reactiveNormalization deadlines leaks).menu_normal
      (bounds.rawMenu deadlines leaks) who _ _ response effective
    have materialNormal : material.normalizeReactive who
        (control.execution.observe (application setup deadlines leaks) who).application
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who)) = material := by
      have transmitted := congrArg ReactiveApplication.Action.transmission normal
      rcases response with ⟨transmission⟩
      change transmission = some material at sends
      subst sends
      exact Option.some.inj transmitted
    have evidence := congrArg Submission.certificate materialNormal
    change CertificateRequest.canonical (ReactiveApplication.ResponseMenu.knownPackets
      (control.execution.logs who) (control.execution.observe (application setup deadlines leaks)
        who))
      (material.certificate.resolve who (material.prepared.candidateAfter who
        (control.execution.observe (application setup deadlines leaks) who).application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who))) =
          material.certificate
      at evidence
    rw [show material.certificate.resolve who (material.prepared.candidateAfter who
        (control.execution.observe (application setup deadlines leaks) who).application.candidates)
        (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who)) = none
      from evidenceNone] at evidence
    exact evidence.symm

end OnLedger

end Vegas
