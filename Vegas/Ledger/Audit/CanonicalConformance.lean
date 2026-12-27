module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Client.OwnFreshPackets
public import Vegas.Ledger.Event.CanonicalAcceptance
public import Vegas.Ledger.Response.CompiledResolution

@[expose] public section

/-! # Prescribed fresh packets conform to the audit

On the support of the turn-counted policy, deferral trembles included and under
every builder, every fresh submission of a player following the policy
satisfies the audit's public conformance rule
(`Vegas.Ledger.freshEnvelope`) on the view it was made from.
A commitment names the counted slot, which is fresh there
(`Vegas.Ledger.canonicalSlot_fresh_of_used`), and the inclusion gate keeps every fresh
packet within its event's deadline.
The slot argument uses the graph's actor serialization.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

section Decision

/-- **A canonical decision conforms.** At a legal history where `event` is the
turn of `who`, within its deadline, with the counted slot fresh, every fresh
packet of the canonical decision satisfies the audit's conformance rule on the
current public view. -/
theorem canonicalResponse_freshEnvelope {horizon remaining : Nat}
    {builder : (app).Builder}
    {who : Player} {middle : (app).Execution}
    (trace :
        ((app).protocol
          (inputs.map State.initial)
        horizon builder).Trace (some ⟨remaining, some who, middle⟩))
    (event : graph.EventId)
    (turn : middle.application.publicView.ownTurn? who = some event)
    (within : middle.application.publicView.WithinDeadline deadlines event)
    (fresh : middle.application.candidates.lookup
      (who, .prepared (middle.application.publicView.bindingCount who)) = .fresh)
    (action : graph.Action event)
    (material : (app).Submission)
    (submits :
        (canonicalResponse deadlines leaks who (middle.logs
          who)
        (middle.observe (app) who) event
        action).transmission = some material) :
    (freshEnvelope deadlines) middle.application.publicView
      ⟨(who, middle.network.nextSerial who), (app).packet
        ((app).submit middle.application who material) who
        (middle.network.known who) material⟩ := by
  have acceptable := canonicalResponse_freshPacketAcceptable trace who event turn within
    action material submits
  have owned := (PublicView.ownTurn?_spec _ who event turn).2
  have active := canonicalResponse_active deadlines leaks who (middle.logs who)
    (middle.observe app who) event action material submits
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have ownerless := nodeView_sample_actor outputEq codeEq
      rw [owned] at ownerless
      cases ownerless
  | bind actor payload outputEq codeEq =>
      have same : actor = who :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      subst actor
      obtain ⟨choice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
          action = cast (congrArg EventGraph.EventField.Action outputEq.symm) choice :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) action, by simp⟩
      cases choice with
      | none =>
          rw [canonicalResponse_binding_none deadlines leaks who (middle.logs who)
            (middle.observe app who) event who payload outputEq codeEq node] at submits
          cases submits
      | some result =>
          have canonical := canonicalFreshSlot_canonical who (middle.observe app who).application
            fresh
          rw [canonicalResponse_binding deadlines leaks who (middle.logs who)
            (middle.observe app who) event payload outputEq codeEq node active _ canonical result]
            at submits
          cases Option.some.inj submits
          exact ⟨acceptable.1, rfl, rfl, acceptable.2⟩
  | resolve actor payload binding checks outputEq codeEq =>
      obtain ⟨choice, rfl⟩ : ∃ choice : Bool,
          action = cast (congrArg EventGraph.EventField.Action outputEq.symm) choice :=
        ⟨cast (congrArg EventGraph.EventField.Action outputEq) action, by simp⟩
      rw [canonicalResponse_eq_of_not_bind deadlines leaks who (middle.logs who)
        (middle.observe app who) event _
        (fun _ _ _ _ different => by rw [node] at different; cases different)] at submits
      rcases clientResponse_resolution_cases deadlines leaks who (middle.logs who)
        (middle.observe app who) event actor payload binding checks outputEq codeEq node choice
        with silent | ⟨candidate, value, evidence, _, _, _, responseEq⟩
      · rw [silent] at submits
        cases submits
      · rw [responseEq] at submits
        cases Option.some.inj submits
        exact acceptable

end Decision

section Support

/-- Every fresh packet of `who` conforms to the audit on the view it was made
from. -/
def FreshPacketsConform (execution : (app).Execution)
    (who : Player) : Prop := ∀ entry ∈ execution.logs who, ∀ material message,
    entry.action.transmission = some material → entry.emitted = some message →
    (freshEnvelope deadlines)
    entry.beforeView.application.publicView message

/-- One round keeps the fresh packets of a player following the turn-counted
policy conforming. -/
theorem turnPolicy_round_freshPacketsConform
    (serial : graph.ActorSerial) {horizon remaining : Nat}
    {builder : (app).Builder}
    {players : Player → (app).Policy} {who : Player}
    {bound : graph.EventId → Nat} {turns : Nat}
    {timing : TurnTiming graph turns}
    {reference : graph.BehavioralProfile}
    (follows : players who = turnPolicy deadlines leaks bound turns timing reference who)
    {execution next : (app).Execution}
    (trace :
        ((app).protocol
          (inputs.map State.initial)
        horizon builder).Trace (some ⟨remaining + 1, none, execution⟩))
    (atTurn : OwnSubmissionsAtTurn deadlines leaks execution who)
    (valid : CanonicalSlotsUsed deadlines leaks execution who)
    (conform : FreshPacketsConform execution who)
    (reached : next ∈ ((app).round builder players execution).support) :
    FreshPacketsConform next who := by
  obtain ⟨command, selected, middle, moved, cases⟩ := round_cases deadlines leaks reached
  have recallEq := (app).environmentStep_recall execution middle command moved
  have conformMiddle : FreshPacketsConform middle who := by
    unfold FreshPacketsConform
    rw [recallEq]
    exact conform
  have atMiddle : OwnSubmissionsAtTurn deadlines leaks middle who := by
    unfold OwnSubmissionsAtTurn
    rw [recallEq]
    exact atTurn
  have validMiddle := canonicalSlotsUsed_environment deadlines leaks
    moved who valid
  rcases cases with ⟨_, rfl⟩ | ⟨responder, active, response, chosen, rfl⟩
  · exact conformMiddle
  · obtain ⟨middleTrace⟩ := (app).raw_trace_environment (inputs.map State.initial)
      horizon
        builder remaining execution middle command trace selected moved
    rw [active] at middleTrace
    by_cases same : responder = who
    · subst responder
      rw [follows] at chosen
      obtain ⟨emittedOption, recalled, _⟩ := respond_recall_self _ leaks middle who response
      intro entry member material message submitted emitted
      rw [recalled] at member
      rcases List.mem_append.mp member with old | new
      · exact conformMiddle entry old material message submitted emitted
      · rw [List.mem_singleton] at new
        subst new
        change response.transmission = some material at submitted
        obtain ⟨event, action, turn, unrecorded, fits, decided⟩ :=
          turnPolicy_canonical_transmission deadlines leaks
            chosen submitted
        have responseEq : response = ⟨some material⟩ := by
          rcases response with ⟨transmission⟩
          change transmission = _ at submitted
          rw [submitted]
        subst responseEq
        have submitRecall : (middle.respond app who ⟨some material⟩).logs who =
            middle.logs who ++ [⟨middle.observe app who, ⟨some material⟩,
              some ⟨(who, middle.network.nextSerial who),
                (app).packet ((app).submit middle.application who material) who
                  (middle.network.known who) material⟩⟩] := by
          simp [ReactiveApplication.Execution.respond, MessageNetwork.submit]
        rw [recalled] at submitRecall
        have lastEq := List.append_cancel_left submitRecall
        simp only [List.cons.injEq, ReactiveApplication.PlayerEntry.mk.injEq, true_and,
          and_true] at lastEq
        change emittedOption = some message at emitted
        rw [lastEq] at emitted
        cases emitted
        have fresh := canonicalSlot_fresh_of_used deadlines leaks middleTrace who atMiddle
            validMiddle event
          (serial event) turn unrecorded
        exact canonicalResponse_freshEnvelope middleTrace event turn
          fits.withinDeadline fresh action material
          (congrArg ReactiveApplication.Action.transmission decided.symm)
    · have different : who ≠ responder := fun equal => same equal.symm
      unfold FreshPacketsConform
      rw [(app).respond_recall_other middle responder who different response]
      exact conformMiddle

/-- **Prescribed fresh packets conform to the audit.** Under every builder, in
every reference in which `who` follows the turn-counted policy, deferral
trembles included, every fresh submission of `who` satisfies the audit's
public conformance rule on the view it was made from. -/
theorem turnPolicy_freshEnvelope
    (serial : graph.ActorSerial)
    (builder : (app).Builder)
    (players : Player → (app).Policy) (who : Player)
    {bound : graph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming graph turns)
    (reference : graph.BehavioralProfile)
    (follows : players who = turnPolicy deadlines leaks bound turns timing reference who)
    (count : Nat) (execution : (app).Execution)
    (reached : execution ∈
        ((app).roundsFrom (inputs.map State.initial) builder players count).support)
    (entry : (app).PlayerEntry)
    (member : entry ∈ execution.logs who)
    (material : (app).Submission)
    (fresh : entry.action.transmission = some material)
    (message : Message Player (EnvelopeContent graph))
    (emitted : entry.emitted = some message) :
    (freshEnvelope deadlines)
    entry.beforeView.application.publicView message := by
  suffices conform : FreshPacketsConform execution who from
    conform entry member material message fresh emitted
  clear member
  induction count generalizing execution with
  | zero =>
      obtain ⟨state, _, supported⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      cases (PMF.mem_support_pure_iff _ _).mp supported
      intro entry member
      cases member
  | succ count ih =>
      rw [(app).roundsFrom_succ] at reached
      obtain ⟨prior, priorMem, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      obtain ⟨atTurn, valid⟩ := canonicalSlots_roundsFrom deadlines leaks inputs serial builder
          players who
        timing reference follows count prior priorMem
      obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) (count + 1)
          builder players count (Nat.le_succ count) prior priorMem
      rw [show count + 1 - count = 0 + 1 by omega] at trace
      exact turnPolicy_round_freshPacketsConform serial follows trace atTurn valid
        (ih prior priorMem) moved

end Support

end Vegas
