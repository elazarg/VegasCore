module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Invariant.Policy
public import Vegas.Ledger.Client.HonestHistory
public import Vegas.Ledger.Event.FirstActivation
public import Vegas.Ledger.Event.FirstTurnAction
public import Vegas.Ledger.Execution.CompletionRecords
public import Vegas.Ledger.Event.Untouched
public import Vegas.EventGraph.Failure.StoredBinding

@[expose] public section

/-! # Ledger records of a fixed commitment

If a player commits to the same result whatever it sees, then the ledger records that result unless
it disqualifies the player. The event need not be ready at the start, and the other players and the
builder are arbitrary.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

omit [DecidableEq Player] in
/-- When a commitment expires, its action is the omission. -/
theorem expired_binding_action {event : graph.EventId}
    {action : graph.Action event} (expired : ExpiredAction event action)
    (owner : Player) (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload) :
    action = cast (congrArg EventField.Action binding.symm)
      (none : Option (PublicationResult (L.Val payload))) := by
  cases expired with
  | binding actor ty other =>
      have same := EventField.binding.inj (other.symm.trans binding)
      rcases same with ⟨rfl, rfl⟩
      rfl
  | publication ty other => cases other.symm.trans binding

variable {event : graph.EventId} {owner : Player} {payload : L.Ty}
  {binding : graph.outputLayout event = .binding owner payload}
  {result : PublicationResult (L.Val payload)}

/-- Every packet that the owner has sent for the event commits to `result`. -/
private def PacketsCommit (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload)) (execution : (app).Execution) : Prop :=
  ∀ message ∈ (app).outputs (execution.logs owner),
    message.payload.packet.event? graph = some event →
      AcceptanceWitness event message execution.application.config
        (cast (congrArg EventField.Action binding.symm) (some result))
        (cast (congrArg EventField.Value binding.symm) result) execution.application

/-- Once the event is complete with its owner active, the ledger has the commitment. -/
private def RecordsCommit (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload)) (execution : (app).Execution) : Prop :=
  owner ∉ execution.application.config.disqualified →
    event ∈ execution.application.config.cut.completed →
      execution.application.config.Committed binding result

section Client

variable {bound : graph.EventId → Nat} {turns : Nat} {reference : graph.BehavioralProfile}
  {players : Player → (reactiveApplication deadlines leaks).Policy}

/-- What the client sends for the event is the commitment to `result`. -/
private theorem fixed_commitment_response (commits : CommitsTo reference binding result)
    {execution : (app).Execution} {response : (app).Action}
    (supported : response ∈ (turnPolicy deadlines leaks bound turns firstTurnTiming reference owner
      (execution.logs owner) (execution.observe (app) owner)).support)
    {material : (app).Submission} (sends : response.transmission = some material)
    (named : material.prepared.packet.event? graph = some event) :
    execution.application.publicView.ownTurn? owner = some event ∧
      response = canonicalResponse deadlines leaks owner (execution.logs owner)
        (execution.observe (app) owner) event
          (cast (congrArg EventField.Action binding.symm) (some result)) := by
  have owned := EventCode.actor_eq_of_binding (graph.nodes event) binding
  have fixed : ∀ view active, reference owner event owned view active = PMF.pure _ := commits
  have submitted : submittedEvent? deadlines leaks response = some event := by
    simp only [submittedEvent?, sends]
    exact named
  have turn := turnPolicy_submitsAtTurn deadlines leaks bound turns
    firstTurnTiming reference owner _ _ response supported event submitted
  refine ⟨turn, ?_⟩
  have first : turnIndex deadlines leaks owner event (execution.logs owner)
      (execution.observe (app) owner) = some 0 := by
    by_contra later
    rw [turnPolicy_later owned turn later, PMF.mem_support_pure_iff] at supported
    cases supported
    cases sends
  rw [turnPolicy_first owned first] at supported
  unfold referenceTurn at supported
  split at supported
  · cases (PMF.mem_support_pure_iff _ _).mp supported
    cases sends
  · split at supported
    · obtain ⟨chosen, kernel, selected⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
      by_cases silent : chosen.transmission = none
      · rw [ite_eq_left silent, ReactiveApplication.silentPolicy_apply,
          PMF.mem_support_pure_iff] at selected
        subst response
        cases sends
      · rw [ite_eq_right silent, PMF.mem_support_pure_iff] at selected
        subst response
        rw [referencePolicy_at_turn reference owner execution event turn owned] at kernel
        split at kernel
        · cases (PMF.mem_support_pure_iff _ _).mp kernel
          cases sends
        · rw [fixed, PMF.pure_map, PMF.mem_support_pure_iff] at kernel
          exact kernel
    · cases (PMF.mem_support_pure_iff _ _).mp supported
      cases sends

private theorem fixed_commitment_witness (commits : CommitsTo reference binding result)
    {execution : (app).Execution} {response : (app).Action}
    (supported : response ∈ (turnPolicy deadlines leaks bound turns firstTurnTiming reference owner
      (execution.logs owner) (execution.observe (app) owner)).support)
    {material : (app).Submission} (sends : response.transmission = some material)
    (named : material.prepared.packet.event? graph = some event) :
    AcceptanceWitness event (sentEnvelope deadlines leaks execution owner material)
      execution.application.config (cast (congrArg EventField.Action binding.symm) (some result))
      (cast (congrArg EventField.Value binding.symm) result)
      (execution.respond (app) owner response).application := by
  obtain ⟨turn, chosen⟩ := fixed_commitment_response commits supported sends named
  obtain ⟨output, witness⟩ := canonical_response_witness execution owner event turn _ material
    (chosen ▸ sends)
  have certified := witness.binding_action_output binding
  simp only [cast_cast, cast_eq, Option.some.injEq] at certified
  have valueEq : output = cast (congrArg EventField.Value binding.symm) result := by
    have reversed := congrArg (cast (congrArg EventField.Value binding.symm)) certified.symm
    simpa only [cast_cast, cast_eq] using reversed
  have same : (execution.respond app owner response).application =
      (app).submit execution.application owner material := by
    unfold ReactiveApplication.Execution.respond
    rw [sends]
  rw [same, ← valueEq]
  exact witness

private theorem PacketsCommit.respond (commits : CommitsTo reference binding result)
    (follows : players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference
      owner)
    {execution : (app).Execution} (actor : Player) {response : (app).Action}
    (valid : PacketsCommit binding result execution)
    (supported : response ∈ (players actor (execution.logs actor)
      (execution.observe (app) actor)).support) :
    PacketsCommit binding result (execution.respond (app) actor response) := by
  have old (message) (member : message ∈ (app).outputs (execution.logs owner))
      (named : message.payload.packet.event? graph = some event) :=
    ((valid message member named).keep ((keepsFixedCandidates_step deadlines leaks).respond
      execution actor response)).binding_rebase
        (current := (execution.respond app actor response).application.config) binding
  intro message member named
  by_cases same : actor = owner
  · subst actor
    rw [follows] at supported
    rcases response with ⟨transmission⟩
    cases transmission with
    | none =>
        simp only [ReactiveApplication.Execution.respond, ↓reduceIte,
          ReactiveApplication.outputs, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil, List.append_nil] at member
        exact old message member named
    | some material =>
        simp only [ReactiveApplication.Execution.respond, ↓reduceIte,
          ReactiveApplication.outputs, List.filterMap_append, List.filterMap_cons,
          List.filterMap_nil] at member
        rcases List.mem_append.mp member with previous | fresh
        · exact old message previous named
        · obtain rfl := List.mem_singleton.mp fresh
          exact (fixed_commitment_witness commits supported rfl named).binding_rebase binding
  · rw [(app).respond_recall_other execution actor owner (Ne.symm same) response] at member
    exact old message member named

end Client

private theorem PacketsCommit.environment {execution next : (app).Execution}
    {command : (app).Command} (valid : PacketsCommit binding result execution)
    (reached : next ∈ (execution.environmentStep (app) command).support) :
    PacketsCommit binding result next := by
  have recallEq := (app).environmentStep_recall execution next command reached
  intro message member named
  rw [recallEq] at member
  exact ((valid message member named).keep
    ((keepsFixedCandidates_step deadlines leaks).environmentStep execution next command
      reached)).binding_rebase binding

private theorem RecordsCommit.environment {execution next : (app).Execution}
    {command : (app).Command} (provenance : execution.Provenance (app))
    (calls : PacketsCommit binding result execution)
    (records : RecordsCommit binding result execution)
    (reached : next ∈ (execution.environmentStep (app) command).support) :
    RecordsCommit binding result next := by
  intro active completed
  have owned : graph.actor? event = some owner :=
    EventCode.actor_eq_of_binding (graph.nodes event) binding
  have path := (reactiveApplication_graphSteps deadlines leaks).environmentStep execution next
    command reached
  have beforeActive : owner ∉ execution.application.config.disqualified :=
    fun inactive => active (Config.Step.path_disqualified_mono path inactive)
  by_cases previous : event ∈ execution.application.config.cut.completed
  · exact (records beforeActive previous).path path
  obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
    ((completionOf_isSome_iff next.application.config event).mpr completed)
  obtain ⟨present, eventEq⟩ :=
    (completionOf_eq_some_iff next.application.config event record).mp found
  subst event
  have fresh : record ∉ execution.application.config.history := by
    intro earlier
    exact previous ((execution.application.config.history_exact record.event).mp
      (List.mem_map.mpr ⟨record, earlier, rfl⟩))
  rcases reactive_new_completion_cases deadlines leaks execution next command reached record fresh
      present with accepted | expired | ownerless | automatic
  · obtain ⟨message, pending, onLedger, _, _, named, sender, handled, drained, _⟩ := accepted
    have senderEq : message.sender = owner := Option.some.inj (sender.symm.trans owned)
    obtain ⟨entry, remembered, material, transmitted, emitted, _⟩ :=
      provenance.pending message pending
    rw [senderEq] at remembered
    have recalled : message ∈ (app).outputs (execution.logs owner) :=
      List.mem_filterMap.mpr ⟨entry, remembered, emitted⟩
    obtain ⟨ready, actual, ledgerEq⟩ := (calls message recalled named).complete deadlines rfl
      handled
    have committed : onLedger.config.Committed binding result := by
      constructor
      · rw [ledgerEq, completionOf_complete, Function.update_self, actual]
      · rw [ledgerEq, Config.complete_output_same]
    rw [← drained]
    exact committed.path onLedger.drain_graph_steps
  · obtain ⟨_, _, _, _, expiredAction, value, expired, recordEq⟩ := expired
    have expiredEq := expired_binding_action expired owner payload binding
    have codeEq : cast (congrArg (EventCode graph.layout) binding)
        (graph.nodes record.event) = .bind owner payload :=
      EventCode.cast_eq_bind _ binding
    have disqualifiedEq := congrArg EventCompletion.newlyDisqualified recordEq
    rw [expiredEq] at disqualifiedEq
    have omitted := execution.application.config.completion_bind_none_newlyDisqualified
      record.event owner payload binding codeEq (cast (congrArg EventField.Value binding) value)
    simp only [cast_cast, cast_eq, ite_eq_right beforeActive] at omitted
    rw [omitted] at disqualifiedEq
    exact (active ((mem_disqualified_iff_completionOf next.application.config owner).mpr
      ⟨record.event, by rw [found]; exact disqualifiedEq⟩)).elim
  · rw [owned] at ownerless
    cases ownerless
  · obtain ⟨onLedger, drained, _, _, _, _, actor, acting, inactive⟩ := automatic
    have same : actor = owner := Option.some.inj (acting.symm.trans owned)
    subst actor
    apply (active ?_).elim
    rw [← drained, onLedger.drain_disqualified]
    exact inactive

/-- **A fixed commitment is recorded.** If the owner commits to `result` whatever it sees, then
the ledger records `result` when the event completes, unless it disqualifies the owner. -/
theorem fixed_commitment_recorded {bound : graph.EventId → Nat} {turns horizon : Nat}
    {builder : (app).Builder} {reference : graph.BehavioralProfile}
    {players : Player → (app).Policy} {honest : Player → Prop}
    (commits : CommitsTo reference binding result)
    (follows : players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference
      owner)
    {execution : (app).Execution}
    (history : HonestHistory inputs horizon builder bound honest execution) (member : honest owner)
    (untouched : Untouched event execution)
    (unfinished : event ∉ execution.application.config.cut.completed)
    {count : Nat} {next : (app).Execution}
    (reached : next ∈ ((app).runRounds builder players count execution).support)
    (completed : event ∈ next.application.config.cut.completed) :
    owner ∈ next.application.config.disqualified ∨
      next.application.config.Committed binding result := by
  obtain ⟨trace⟩ := history.trace
  have signed := signedCommitments_history deadlines leaks
    (inputs.map State.initial) (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact ⟨_, rfl⟩) horizon builder trace
  have clean : PacketsCommit binding result execution := by
    intro message sent named
    obtain ⟨entry, remembered, emitted⟩ := List.mem_filterMap.mp sent
    obtain ⟨_, material, transmission, packet⟩ := signed.emissions owner entry remembered message
      emitted
    have submitted : submittedEvent? deadlines leaks entry.action = some event := by
      simp only [submittedEvent?, transmission]
      rw [← packet]
      exact named
    have turn := (history.submissions owner member).atTurn entry remembered event submitted
    exact (untouched owner entry remembered
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1).elim
  have invariant : (app).PolicyInvariant players fun execution => execution.Provenance (app) ∧
      PacketsCommit binding result execution ∧ RecordsCommit binding result execution :=
    { respond := fun execution actor response valid supported => by
        refine ⟨(app).respond_provenance execution actor response valid.1,
          valid.2.1.respond commits follows actor supported, ?_⟩
        intro active completed
        have same := (reactive_respond_application deadlines leaks execution actor response).1
        rw [same] at active completed ⊢
        exact valid.2.2 active completed
      environment := fun execution next command valid reached =>
        ⟨(app).environment_provenance execution next command valid.1 reached,
          valid.2.1.environment reached, valid.2.2.environment valid.1 valid.2.1 reached⟩ }
  have valid := invariant.runRounds builder count execution next
    ⟨signed.provenance, clean, fun _ completed => (unfinished completed).elim⟩ reached
  exact or_iff_not_imp_left.mpr fun active => valid.2.2 active completed

end Vegas
