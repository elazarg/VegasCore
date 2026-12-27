module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.TurnSubmission
public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Menu.Canonical
public import Interaction.Trace.RawRoundTrace

@[expose] public section

/-! # The packets that a prescribed client sends

A client that follows its turn policy submits at most one fresh packet for each of its events, early
enough to be included before the deadline.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- Every fresh packet of `who` is its own and addressed to the event it
submitted for, early enough to be included before the deadline within
`bound`. -/
def OwnFreshPackets (bound : graph.EventId → Nat)
    (execution : (app).Execution) (who : Player) : Prop :=
  ∀ entry ∈ execution.logs who, ∀ material,
    entry.action.transmission = some material →
    ∃ event message, entry.emitted = some message ∧ message.sender = who ∧
      message.payload.packet.event? graph = some event ∧
      submittedEvent? deadlines leaks entry.action = some event ∧
      entry.beforeView.application.publicView.InclusionFitsDeadline
          deadlines bound event

/-- Two fresh packets of `who` for one event emitted the same identifier. -/
def OnePacketPerEvent (execution : (app).Execution)
    (who : Player) : Prop := ∀ first ∈ execution.logs who, ∀ second ∈ execution.logs who,
    ∀ event
      (firstMessage secondMessage : Message Player (EnvelopeContent graph)),
    submittedEvent? deadlines leaks first.action = some event →
    submittedEvent? deadlines leaks second.action = some event →
    first.emitted = some firstMessage → second.emitted = some secondMessage → firstMessage.id =
    secondMessage.id

/-- A recorded fresh packet is the owner's only identifier for its event when the
owner sends one packet per event. -/
theorem FreshPacket.sole {horizon : Nat}
    {builder : (app).Builder}
    {bound : graph.EventId → Nat}
    {control : (app).Control}
    (trace : ((app).protocol (inputs.map State.initial) horizon builder).Trace (some control))
    (owner : Player) (event : graph.EventId)
    (once : OnePacketPerEvent control.execution owner)
    (earlier : List (app).PlayerEntry)
    (entry : (app).PlayerEntry)
    (later : List (app).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (split : control.execution.logs owner = earlier ++ entry :: later)
    (call : FreshPacket deadlines leaks owner event bound entry message) :
    ∀ other ∈ earlier ++ later, ¬ EmitsOtherFor deadlines leaks
      other event message.id := by
  have signed := signedCommitments_history deadlines leaks
    (inputs.map State.initial) (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact ⟨_, rfl⟩) horizon builder trace
  have submitted (current : (app).PlayerEntry)
      (recorded : current ∈ control.execution.logs owner)
      (sent : Message Player (EnvelopeContent graph))
      (emitted : current.emitted = some sent)
      (named : sent.payload.packet.event? graph = some event) :
      submittedEvent? deadlines leaks current.action = some event
        := by
    obtain ⟨_sender, material, transmitted, packet⟩ :=
      signed.emissions owner current recorded sent emitted
    simp only [submittedEvent?, transmitted]
    rw [← packet]
    exact named
  have entryMember : entry ∈ control.execution.logs owner := by rw [split]; simp
  intro other otherMember ⟨second, emittedOther, _, secondAddressed, differentId⟩
  have otherRecall : other ∈ control.execution.logs owner := by
    rw [split]
    rcases List.mem_append.mp otherMember with inside | inside
    · exact List.mem_append_left _ inside
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ inside)
  exact differentId (once other otherRecall entry entryMember event second message
    (submitted other otherRecall second emittedOther secondAddressed)
    (submitted entry entryMember message call.emitted call.addressed) emittedOther call.emitted)

/-- A completed round preserves the owner's timely packets, one per event. -/
theorem turnPolicy_round_freshPackets
    {builder : (app).Builder}
    {players : Player → (app).Policy} {who : Player}
    {bound : graph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming graph turns) (reference : graph.BehavioralProfile)
    (follows : players who = turnPolicy deadlines leaks bound turns timing reference who)
    {execution next : (app).Execution}
    (calls : OwnFreshPackets bound execution who)
    (once : OnePacketPerEvent execution who)
    (reached : next ∈ ((app).round builder players execution).support) :
    OwnFreshPackets bound next who ∧ OnePacketPerEvent next who := by
  obtain ⟨command, _, middle, moved, cases⟩ := round_cases deadlines leaks reached
  have recallEq := (app).environmentStep_recall execution middle command moved
  have packetsMiddle : OwnFreshPackets bound middle who := by
    unfold OwnFreshPackets
    rw [recallEq]
    exact calls
  have onceMiddle : OnePacketPerEvent middle who := by
    unfold OnePacketPerEvent
    rw [recallEq]
    exact once
  rcases cases with ⟨_, rfl⟩ | ⟨responder, _, response, chosen, rfl⟩
  · exact ⟨packetsMiddle, onceMiddle⟩
  · by_cases same : responder = who
    · subst responder
      rw [follows] at chosen
      rcases response with ⟨transmission⟩
      cases transmission with
      | none =>
          obtain ⟨emitted, recalled, _⟩ :=
            respond_recall_self _ leaks middle who ⟨none⟩
          refine ⟨?_, ?_⟩
          · intro entry member material submitted
            rw [recalled] at member
            rcases List.mem_append.mp member with old | fresh
            · exact packetsMiddle entry old material submitted
            · obtain rfl := List.mem_singleton.mp fresh
              cases submitted
          · intro first firstMember second secondMember event firstMessage secondMessage
              firstEvent secondEvent firstEmitted secondEmitted
            rw [recalled] at firstMember secondMember
            rcases List.mem_append.mp firstMember with firstOld | firstNew
            · rcases List.mem_append.mp secondMember with secondOld | secondNew
              · exact onceMiddle first firstOld second secondOld event _ _ firstEvent secondEvent
                  firstEmitted secondEmitted
              · obtain rfl := List.mem_singleton.mp secondNew
                cases secondEvent
            · obtain rfl := List.mem_singleton.mp firstNew
              cases firstEvent
      | some material =>
          obtain ⟨event, action, _turn, unrecorded, fits, decided⟩ :=
            turnPolicy_canonical_transmission deadlines leaks chosen rfl
          have canonical := canonicalResponse_cases deadlines leaks who (middle.logs who)
            (middle.observe app who) event action
          rw [← decided] at canonical
          have named : submittedEvent? deadlines leaks (⟨some material⟩ : (app).Action) =
              some event := by
            rcases canonical with silent | named
            · have impossible := congrArg
                (fun response : (app).Action => response.transmission) silent
              cases impossible
            · exact named
          let message : Message Player (EnvelopeContent graph) :=
            ⟨(who, middle.network.nextSerial who), (app).packet
              ((app).submit middle.application who material) who (middle.network.known who)
              material⟩
          let entry : (app).PlayerEntry :=
            ⟨middle.observe app who, ⟨some material⟩, some message⟩
          have recalled : (middle.respond app who ⟨some material⟩).logs who =
              middle.logs who ++ [entry] := by
            simp only [ReactiveApplication.Execution.respond, ↓reduceIte]
            rfl
          have absent : ∀ old ∈ middle.logs who,
              submittedEvent? deadlines leaks old.action ≠ some event := by
            intro old present submitted
            have recorded := (eventRecorded_iff deadlines leaks _ event).mpr ⟨old, present,
              submitted⟩
            rw [unrecorded] at recorded
            cases recorded
          refine ⟨?_, ?_⟩
          · intro current member content submitted
            rw [recalled] at member
            rcases List.mem_append.mp member with old | fresh
            · exact packetsMiddle current old content submitted
            · obtain rfl := List.mem_singleton.mp fresh
              exact ⟨event, message, rfl, rfl, named, named, fits⟩
          · intro first firstMember second secondMember shared firstMessage secondMessage
              firstEvent secondEvent firstEmitted secondEmitted
            rw [recalled] at firstMember secondMember
            rcases List.mem_append.mp firstMember with firstOld | firstNew <;>
              rcases List.mem_append.mp secondMember with secondOld | secondNew
            · exact onceMiddle first firstOld second secondOld shared _ _ firstEvent secondEvent
                firstEmitted secondEmitted
            · obtain rfl := List.mem_singleton.mp secondNew
              rw [named] at secondEvent
              cases Option.some.inj secondEvent
              exact (absent first firstOld firstEvent).elim
            · obtain rfl := List.mem_singleton.mp firstNew
              rw [named] at firstEvent
              cases Option.some.inj firstEvent
              exact (absent second secondOld secondEvent).elim
            · obtain rfl := List.mem_singleton.mp firstNew
              obtain rfl := List.mem_singleton.mp secondNew
              exact congrArg Message.id (Option.some.inj (firstEmitted.symm.trans secondEmitted))
    · have different : who ≠ responder := fun equal => same equal.symm
      have recallSame := (app).respond_recall_other middle responder who different response
      refine ⟨?_, ?_⟩
      · unfold OwnFreshPackets
        rw [recallSame]
        exact packetsMiddle
      · unfold OnePacketPerEvent
        rw [recallSame]
        exact onceMiddle

/-- Every prescribed player's transmitted packets are timely and use one identifier
per event, under arbitrary other policies and builder, for every turn timing. -/
theorem turnPolicy_freshPackets
    (builder : (app).Builder)
    (players : Player → (app).Policy) (who : Player)
    {bound : graph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming graph turns) (reference : graph.BehavioralProfile)
    (follows : players who = turnPolicy deadlines leaks
      bound turns timing
      reference who) (count : Nat)
    (execution : (app).Execution)
    (reached : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) builder players count).support) :
    OwnFreshPackets bound execution who ∧
      OnePacketPerEvent execution who := by
  induction count generalizing execution with
  | zero =>
      obtain ⟨state, _, supported⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      cases (PMF.mem_support_pure_iff _ _).mp supported
      constructor
      · intro entry member
        cases member
      · intro entry member
        cases member
  | succ count ih =>
      rw [(app).roundsFrom_succ] at reached
      obtain ⟨prior, priorMem, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      obtain ⟨calls, once⟩ := ih prior priorMem
      exact turnPolicy_round_freshPackets timing reference follows calls once moved

end Vegas
