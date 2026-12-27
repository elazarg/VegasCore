module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ForeignPublicationTraffic
public import Vegas.Pending.ForeignBindingTraffic
public import Vegas.Pending.UntouchedEvents
public import Vegas.Pending.TerminalRuns
public import Vegas.EventGraph.BarrierBlocks
public import Vegas.Pending.CanonicalKeyPublication
public import Vegas.Pending.AcceptedPublications

@[expose] public section

/-! # Deviator traffic across a block of concurrent reveals

In a block of concurrently ready reveals, several honest owners open while the
deviator acts. The deviator's view after including any packet depends only on
its view before and on the stored bindings of the ready reveals: an opening is
accepted only for a stored successful binding, and then it reveals exactly the
stored value.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Handle

variable {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}

/-- An opening of a reveal whose binding stores no successful value is rejected. -/
theorem handle_opening_eq_none_of_not_success
    (state : State graph) (id : MessageId Player) (event : graph.EventId)
    (candidate : Handle graph) (raw : Raw L) {owner : Player} {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (failed : ∀ value, binding.get? state.config.store ≠ some (.success value)) :
    handle timeouts state ⟨id, .opening event candidate raw⟩ = none := by
  simp only [handle, node, failed, dite_false]
  split_ifs <;> first | rfl | (split <;> rfl)

/-- An opening of a reveal sent by anyone but its owner is rejected. -/
theorem handle_opening_eq_none_of_sender_ne
    (state : State graph) (id : MessageId Player) (event : graph.EventId)
    (candidate : Handle graph) (raw : Raw L) {owner : Player} {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (other : (⟨id, .opening event candidate raw⟩ : Message Player (Payload graph)).sender ≠ owner) :
    handle timeouts state ⟨id, .opening event candidate raw⟩ = none := by
  simp only [handle, node, other, dite_false]
  split_ifs <;> rfl

/-- An opening of a reveal that is not ready is rejected. -/
theorem handle_opening_eq_none_of_not_ready
    (state : State graph) (id : MessageId Player) (event : graph.EventId)
    (candidate : Handle graph) (raw : Raw L) (pending : ¬ state.config.cut.Ready event) :
    handle timeouts state ⟨id, .opening event candidate raw⟩ = none := by
  simp [handle, pending]

end Handle

variable {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- **Inclusion in a block**, packet by packet: two states with equal deviator
views give the deviator equal views after handling a packet, when an opening
of a ready reveal sent by its owner finds equal stored bindings. -/
theorem block_handle_playerView_congr_of
    (left right : State graph) (focal : Player)
    (views : left.playerView focal = right.playerView focal)
    (leftInvariant : left.BindingInvariant) (rightInvariant : right.BindingInvariant)
    (message : Message Player (Payload graph))
    (bindings : ∀ (event : graph.EventId) candidate raw,
      message.payload = .opening event candidate raw →
      ∀ (owner : Player) (payload : L.Ty)
      (binding : FieldRef graph.layout (.binding owner payload))
      (checks : List (GuardCheck graph.layout payload))
      (outputEq : graph.outputLayout event = .publication payload)
      (codeEq : cast (congrArg (EventCode graph.layout) outputEq)
        (graph.nodes event) = .resolve owner payload binding checks),
      nodeView graph event =
        .resolve owner payload binding checks outputEq codeEq →
      left.config.cut.Ready event → message.sender = owner →
        binding.get? left.config.store = binding.get? right.config.store) :
    (handle timeouts left message).map
        (fun state => state.playerView focal) =
      (handle timeouts right message).map
        (fun state => state.playerView focal) := by
  classical
  obtain ⟨id, packet⟩ := message
  have cuts := cut_eq_of_publicView_eq (congrArg PlayerView.publicView views)
  cases packet with
  | malformed raw => simp [handle]
  | commitment named candidate =>
      exact handle_commitment_playerView_congr _ left right focal id named candidate views
  | opening named candidate raw =>
      by_cases namedReady : left.config.cut.Ready named
      · have rightReady : right.config.cut.Ready named := by rw [← cuts]; exact namedReady
        cases node : nodeView graph named with
        | resolve owner payload binding checks outputEq codeEq =>
            by_cases sent : (⟨id, .opening named candidate raw⟩ :
                Message Player (Payload graph)).sender = owner
            swap
            · rw [handle_opening_eq_none_of_sender_ne left id named candidate raw node sent,
                handle_opening_eq_none_of_sender_ne right id named candidate raw node sent]
            have same := bindings named candidate raw rfl owner payload binding checks outputEq
              codeEq node namedReady sent
            by_cases successful : ∃ value, binding.get? left.config.store = some (.success value)
            · obtain ⟨value, leftStored⟩ := successful
              exact handle_opening_playerView_congr node left right focal views namedReady
                rightReady leftInvariant rightInvariant value leftStored (same ▸ leftStored) id
                candidate raw
            · push Not at successful
              rw [handle_opening_eq_none_of_not_success left id named candidate raw node
                  successful,
                handle_opening_eq_none_of_not_success right id named candidate raw node
                  (fun value stored => successful value (same.trans stored))]
        | bind owner payload outputEq codeEq => simp [handle, node]
        | sample payload law outputEq codeEq => simp [handle, node]
      · have rightNot : ¬ right.config.cut.Ready named := by rw [← cuts]; exact namedReady
        rw [handle_opening_eq_none_of_not_ready left id named candidate raw namedReady,
          handle_opening_eq_none_of_not_ready right id named candidate raw rightNot]

/-- Every owner's turns at every event and whether it has submitted for it. -/
def blockCounters (execution : (app).Execution) :
    Player → graph.EventId → Nat × Bool :=
  fun owner event => (ownerTurns owner event execution,
    eventRecorded timeouts leaks (execution.logs owner) event)

/-- Responding alike from executions with equal counters of an owner at an
event, with equal public views of the responder and equal submitted events,
keeps those counters equal. -/
theorem blockCounters_respond_congr_at
    {left right : (app).Execution} (actor : Player)
    (leftResponse rightResponse : (app).Action)
    (owner : Player) (event : graph.EventId)
    (base : blockCounters left owner event = blockCounters right owner event)
    (publics : (left.observe (app)
        actor).application.publicView =
      (right.observe (app) actor).application.publicView)
    (submitted : submittedEvent? timeouts leaks leftResponse =
      submittedEvent? timeouts leaks rightResponse) :
    blockCounters (left.respond (app) actor leftResponse) owner event =
      blockCounters (right.respond (app) actor rightResponse) owner event := by
  obtain ⟨_, leftRecalled, _⟩ := respond_recall_self _ _ left actor leftResponse
  obtain ⟨_, rightRecalled, _⟩ := respond_recall_self _ _ right actor rightResponse
  by_cases owned : owner = actor
  · subst owner
    simp only [blockCounters, ownerTurns, eventRecorded, Prod.mk.injEq]
      at base ⊢
    rw [leftRecalled, rightRecalled, List.countP_append, List.countP_append, List.any_append,
      List.any_append, base.1, base.2]
    simp only [List.countP_singleton, List.any_cons, List.any_nil, publics, submitted]
    exact ⟨trivial, trivial⟩
  · simp only [blockCounters, ownerTurns] at base ⊢
    rw [(app).respond_recall_other left actor owner owned leftResponse,
      (app).respond_recall_other right actor owner owned
        rightResponse]
    exact base

/-- The counters at the events a window admits. -/
def blockCountersOn (window : graph.EventId → Bool)
    (execution : (app).Execution) :
    Player → graph.EventId → Nat × Bool :=
  fun owner event => if window event then blockCounters execution owner event else (0, false)

/-- The readout compared across a block through a window: the deviator's
traffic and every owner's counters at the admitted events. -/
def blockReadoutOn (who : Player) (window : graph.EventId → Bool)
    (execution : (app).Execution) :=
  (bindingTraffic timeouts leaks who execution, blockCountersOn window execution)

/-- Responding alike keeps the counters equal through a window. -/
theorem blockCountersOn_respond_congr (window : graph.EventId → Bool)
    {left right : (app).Execution} (actor : Player)
    (leftResponse rightResponse : (app).Action)
    (same : blockCountersOn window left = blockCountersOn window right)
    (publics : (left.observe (app)
        actor).application.publicView =
      (right.observe (app) actor).application.publicView)
    (submitted : submittedEvent? timeouts leaks leftResponse =
      submittedEvent? timeouts leaks rightResponse) :
    blockCountersOn window (left.respond (app) actor leftResponse) =
      blockCountersOn window (right.respond (app) actor rightResponse) := by
  funext owner event
  have base := congrFun (congrFun same owner) event
  unfold blockCountersOn at base ⊢
  by_cases inside : window event = true
  · rw [ite_eq_left inside, ite_eq_left inside] at base ⊢
    exact blockCounters_respond_congr_at actor leftResponse rightResponse owner event base
      publics submitted
  · rw [ite_eq_right inside, ite_eq_right inside]

/-- The counters are read from the logs. -/
theorem blockCounters_of_logs
    {left right : (app).Execution}
    (same : left.logs = right.logs) : blockCounters left = blockCounters right := by
  unfold blockCounters ownerTurns
  rw [same]

/-- The windowed counters are read from the logs. -/
theorem blockCountersOn_of_logs (window : graph.EventId → Bool)
    {left right : (app).Execution}
    (same : left.logs = right.logs) :
    blockCountersOn window left = blockCountersOn window right := by
  unfold blockCountersOn
  rw [blockCounters_of_logs same]

/-- A law on which every player's recall stays that of `execution` has the
windowed readout of its traffic. -/
theorem map_blockReadoutOn_of_recall (who : Player)
    (window : graph.EventId → Bool)
    (execution : (app).Execution)
    (law : PMF (app).Execution)
    (kept : ∀ next ∈ law.support, next.logs = execution.logs) :
    law.map (blockReadoutOn (leaks := leaks) who window) =
      (law.map (bindingTraffic timeouts leaks who)).map fun
        traffic =>
        (traffic, blockCountersOn window execution) := by
  rw [PMF.map_comp]
  apply map_congr_on_support _
  intro next member
  simp only [Function.comp_apply, blockReadoutOn, blockCountersOn_of_logs window (kept next member)]

/-- **One round of a block**, through a window: from executions with equal
deviator traffic and windowed counters, if every other player's response at
every activation is a point mass leaving equal deviator traffic and submitting
alike, and every packet is handled alike for the deviator, one round gives
equal laws of the windowed readout. -/
theorem blockRoundOn_readout_congr
    (scheduler : (app).Scheduler)
    (who : Player) (window : graph.EventId → Bool)
    (players : Player → (app).Policy)
    {left right : (app).Execution}
    (same : blockReadoutOn who window left = blockReadoutOn who window right)
    (matched : ∀ actor, actor ≠ who →
      (.activate actor : (app).Command) ∈
        (scheduler left.environmentRecall (left.observeEnvironment (app))).support →
      ∀ sample ∈ ((app).observePending actor (left.observationContext _)).support,
      let leftActive := left.sampledActivation
          (app) actor sample
      let rightActive := right.sampledActivation
          (app) actor sample
      ∃ leftResponse rightResponse,
        players actor (leftActive.logs actor)
            (leftActive.observe (app) actor) = PMF.pure leftResponse ∧
        players actor (rightActive.logs actor)
            (rightActive.observe (app) actor) = PMF.pure rightResponse ∧
        submittedEvent? timeouts leaks leftResponse =
          submittedEvent? timeouts leaks rightResponse ∧
        bindingTraffic timeouts leaks who
            (leftActive.respond (app) actor leftResponse) =
          bindingTraffic timeouts leaks who
            (rightActive.respond (app) actor rightResponse))
    (included : ∀ id message, left.network.lookup id = some message →
      Option.map (fun state => state.playerView who)
          (handle timeouts left.application ⟨message.id, message.payload.call⟩) =
        Option.map (fun state => state.playerView who)
          (handle timeouts right.application ⟨message.id, message.payload.call⟩)) :
    ((app).round scheduler players left).map
        (blockReadoutOn who window) =
      ((app).round scheduler players right).map
        (blockReadoutOn who window) := by
  have sameTraffic : bindingTraffic timeouts leaks who left =
      bindingTraffic timeouts leaks who right := congrArg
        Prod.fst same
  have sameCounters : blockCountersOn window left = blockCountersOn window right :=
    congrArg Prod.snd same
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) sameTraffic
  have observed := observeEnvironment_eq_of_bindingTraffic who sameTraffic
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) sameTraffic
  have views : left.application.playerView who = right.application.playerView who :=
    congrArg (fun value => value.2.2.2.2.1) sameTraffic
  have includeTraffic (id : MessageId Player) :
      bindingTraffic timeouts leaks who (left.includePending app id) =
        bindingTraffic timeouts leaks who
            (right.includePending app id) :=
    include_bindingTraffic_of_handled sameTraffic id fun message found =>
      included id message found
  refine (app).round_map_congr scheduler _ _ left right _ environments observed ?_ ?_
  · intro actor selected sample sampled
    let leftActive := left.sampledActivation app actor sample
    let rightActive := right.sampledActivation app actor sample
    have activated : bindingTraffic timeouts leaks who leftActive =
        bindingTraffic timeouts leaks who rightActive :=
      bindingTraffic_activation
          timeouts leaks left right who actor sameTraffic sample
    have leftCounters : blockCountersOn window leftActive = blockCountersOn window left := rfl
    have rightCounters : blockCountersOn window rightActive = blockCountersOn window right :=
      rfl
    have activePublics : (leftActive.observe app actor).application.publicView =
        (rightActive.observe app actor).application.publicView := publics
    change ((players actor (leftActive.logs actor)
        (leftActive.observe app actor)).map (leftActive.respond app actor)).map _ =
      ((players actor (rightActive.logs actor)
        (rightActive.observe app actor)).map (rightActive.respond app actor)).map _
    by_cases isWho : actor = who
    · subst actor
      have recalled : leftActive.logs who = rightActive.logs who :=
        congrArg (fun value => value.2.2.2.1) activated
      rw [recalled, observe_eq_of_bindingTraffic who activated, PMF.map_comp, PMF.map_comp]
      apply map_congr_on_support _
      intro response _
      refine Prod.ext (bindingTraffic_owner_response
          timeouts leaks leftActive rightActive who activated
          response) ?_
      exact blockCountersOn_respond_congr window who response response
        (leftCounters.trans (sameCounters.trans rightCounters.symm)) activePublics rfl
    · obtain ⟨leftResponse, rightResponse, leftPure, rightPure, submitted, traffic⟩ :=
        matched actor isWho (by rw [environments, observed]; exact selected) sample
          (by
            rw [ReactiveApplication.Execution.observationContext_congr _ environments observed]
            exact sampled)
      rw [leftPure, rightPure, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
      apply congrArg PMF.pure
      refine Prod.ext traffic ?_
      exact blockCountersOn_respond_congr window actor leftResponse rightResponse
        (leftCounters.trans (sameCounters.trans rightCounters.symm)) activePublics submitted
  · intro command selected inactive
    cases command with
    | activate actor => cases inactive
    | «include» id =>
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
        apply congrArg PMF.pure
        have includedTraffic := includeTraffic id
        have leftKeeps := ReactiveApplication.Execution.includePending_recall app left id
        have rightKeeps := ReactiveApplication.Execution.includePending_recall app right id
        refine Prod.ext ?_ ?_
        · change bindingTraffic timeouts leaks who
              { left.includePending app id with environmentRecall := _ } =
            bindingTraffic timeouts leaks who
              { right.includePending app id with environmentRecall := _ }
          rw [environments, observed]
          exact bindingTraffic_with_environmentRecall who includedTraffic _
        · change blockCountersOn window
              { left.includePending app id with environmentRecall := _ } =
            blockCountersOn window { right.includePending app id with environmentRecall := _ }
          exact (blockCountersOn_of_logs window leftKeeps).trans
            (sameCounters.trans (blockCountersOn_of_logs window rightKeeps).symm)
    | application command =>
        rw [map_blockReadoutOn_of_recall who window left _ (fun next reached => by
            rw [(app).environmentStep_recall left next _ reached]),
          map_blockReadoutOn_of_recall who window right _ (fun next reached => by
            rw [(app).environmentStep_recall right next _ reached]),
          application_environmentStep_traffic_congr sameTraffic command, sameCounters]
    | wait =>
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
        apply congrArg PMF.pure
        refine Prod.ext (bindingTraffic_record (leaks := leaks) who sameTraffic .wait) ?_
        change blockCountersOn window left = blockCountersOn window right
        exact sameCounters

/-- A first-turn reference client at its own event, where the reference's
kernel is a point mass, is the decided client of that action there. -/
theorem referenceTurnPolicy_eq_decided_of_kernel
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile) (owner : Player)
    (event : graph.EventId)
    (owned : graph.actor? event = some owner)
    (execution : (app).Execution)
    (turn : execution.application.publicView.ownTurn? owner = some event)
    (active : owner ∉ execution.application.config.defaulted)
    (action : graph.Action event)
    (opens : reference owner event owned
        (graph.playerObserve owner execution.application.config) active =
      PMF.pure action) :
    turnPolicy timeouts leaks bound turns
        firstTurnTiming reference owner (execution.logs owner)
        (execution.observe (app) owner) =
      decidedTurnPolicy timeouts leaks bound owner event action
        (execution.logs owner)
        (execution.observe (app) owner) := by
  let family := turnFamily timeouts leaks bound reference owner event
    turns
  have pin : ((app).policyMixture (PMF.pure (0 : Fin (turns + 1))) family).posterior
      (execution.logs owner) = PMF.pure 0 := by
    simpa only [List.nil_append] using (app).policyMixture_posterior_pure_append
      (PMF.pure (0 : Fin (turns + 1))) family [] (execution.logs owner) 0 rfl
  rw [turnPolicy_at_turn bound turns _ reference owner _ _ event owned turn]
  change ((app).policyMixture (PMF.pure (0 : Fin (turns + 1))) family).policy _ _ = _
  rw [(app).policyMixture_policy, pin, PMF.pure_bind]
  change (app).turnScheduledPolicy (turnIndex timeouts leaks owner event)
    (some (0 : Fin (turns + 1)))
    (referenceOpportunity timeouts leaks bound reference owner event)
    (app).silentPolicy _ _ = _
  unfold decidedTurnPolicy
  by_cases selected : turnIndex timeouts
    leaks owner event (execution.logs owner)
      (execution.observe app owner) = some 0
  · rw [(app).turnScheduledPolicy_selected _ (0 : Fin (turns + 1)) _ _ _ _ selected,
      (app).turnScheduledPolicy_selected _ (0 : Fin 1) _ _ _ _ selected]
    unfold referenceOpportunity fixedOpportunity
    rw [referencePolicy_at_turn reference owner execution event turn owned, dite_eq_right active]
    have opened : reference owner event owned
        (id (graph.playerObserve owner execution.application.config))
        active = PMF.pure action := opens
    rw [opened, PMF.pure_map, PMF.pure_bind]
  · have unselected : ∀ (slot : Fin (turns + 1)), some (0 : Fin (turns + 1)) = some slot →
        turnIndex timeouts leaks owner event (execution.logs owner)
          (execution.observe app owner) ≠ some slot.val := by
      intro slot same
      cases same
      exact selected
    have unselectedOne : ∀ (slot : Fin 1), some (0 : Fin 1) = some slot →
        turnIndex timeouts leaks owner event (execution.logs owner)
          (execution.observe app owner) ≠ some slot.val := by
      intro slot same
      cases same
      exact selected
    rw [(app).turnScheduledPolicy_unselected _ _ _ _ _ _ unselected,
      (app).turnScheduledPolicy_unselected _ _ _ _ _ _ unselectedOne]

/-- A decided client that withholds at its reveal is silent at every view. -/
theorem decidedTurnPolicy_withhold_silent (bound : graph.EventId → Nat)
    {owner : Player} {event : graph.EventId}
    (execution : (app).Execution)
    {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq)
      (graph.nodes event) = .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq) :
    decidedTurnPolicy timeouts leaks bound owner event
        (cast (congrArg EventField.Action outputEq.symm) false) (execution.logs owner)
        (execution.observe (app) owner) =
      PMF.pure ⟨none⟩ := by
  exact decidedTurnPolicy_silent _ (by
    unfold SilentAction
    rw [node]
    simp only [cast_cast, cast_eq]) _ _

/-- **An honest client in a block**, from first-turn agreement: among
concurrently ready reveals, a reference client that opens a publication exactly
when the opening would be accepted answers an activation with a point mass,
alike from executions with equal deviator traffic, agreeing at ready events on
whether the client has had its turn and, before its first turn, on its
submissions, and ready reveals accepted alike with equal stored bindings when
accepted: the opening of its stored value, or silence. -/
theorem honest_block_matched_of_turns {horizon leftRemaining rightRemaining : Nat}
    {scheduler : (app).Scheduler}
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (decides : OpensAcceptedPublications reference) (who : Player)
    (deviation : (app).Policy)
    {left right : (app).Execution}
    (sameTraffic : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (leftTrace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨leftRemaining + 1, none, left⟩))
    (rightTrace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨rightRemaining + 1, none, right⟩))
    (publications : ∀ event, left.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (agree : ∀ (event : graph.EventId) (owner : Player) (payload : L.Ty)
      (binding : FieldRef graph.layout (.binding owner payload))
      (checks : List (GuardCheck graph.layout payload))
      (outputEq : graph.outputLayout event = .publication payload)
      (codeEq : cast (congrArg (EventCode graph.layout) outputEq)
        (graph.nodes event) = .resolve owner payload binding checks),
      nodeView graph event =
        .resolve owner payload binding checks outputEq codeEq → owner ≠ who →
      left.application.config.cut.Ready event →
        openingAccepted event left.application.config.store =
          openingAccepted event right.application.config.store ∧
        (openingAccepted event left.application.config.store = true →
          binding.get? left.application.config.store =
            binding.get? right.application.config.store))
    (actor : Player) (other : actor ≠ who)
    (sameTurns : ∀ event, left.application.config.cut.Ready event →
      (ownerTurns actor event left = 0 ↔ ownerTurns actor event right = 0) ∧
      (ownerTurns actor event left = 0 →
        eventRecorded timeouts leaks (left.logs actor) event =
          eventRecorded timeouts leaks (right.logs actor) event))
    (selected : (.activate actor : (app).Command) ∈
      (scheduler left.environmentRecall (left.observeEnvironment (app))).support)
    (sample : Finset (MessageId Player))
    (sampled : sample ∈ ((app).observePending actor (left.observationContext _)).support) :
    let players := Function.update (turnPolicy timeouts leaks bound
      turns firstTurnTiming reference) who deviation
    let leftActive := left.sampledActivation (app)
      actor sample
    let rightActive := right.sampledActivation (app)
      actor sample
    ∃ leftResponse rightResponse,
      players actor (leftActive.logs actor) (leftActive.observe
          (app) actor) = PMF.pure leftResponse ∧
      players actor (rightActive.logs actor) (rightActive.observe
          (app) actor) = PMF.pure rightResponse ∧
      submittedEvent? timeouts leaks leftResponse =
        submittedEvent? timeouts leaks rightResponse ∧
      bindingTraffic timeouts leaks who
        (leftActive.respond (app) actor leftResponse) =
      bindingTraffic timeouts leaks who
        (rightActive.respond (app) actor rightResponse) := by
  intro players leftActive rightActive
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) sameTraffic
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) sameTraffic
  have activated := bindingTraffic_activation timeouts leaks left right who actor
    sameTraffic sample
  have follows : players actor = turnPolicy timeouts leaks bound
      turns firstTurnTiming reference actor := Function.update_of_ne other _ _
  simp only [follows]
  have leftMoved : leftActive ∈ (left.environmentStep app (.activate actor)).support := by
    rw [ReactiveApplication.Execution.activation_samples, PMF.support_map]
    exact ⟨sample, sampled, rfl⟩
  have rightMoved : rightActive ∈ (right.environmentStep app (.activate actor)).support := by
    rw [ReactiveApplication.Execution.activation_samples, PMF.support_map]
    exact ⟨sample, by
      rw [← ReactiveApplication.Execution.observationContext_congr _ environments
        (observeEnvironment_eq_of_bindingTraffic who sameTraffic)]
      exact sampled, rfl⟩
  obtain ⟨leftActiveTrace⟩ := (app).raw_trace_environment (inputs.map State.initial)
    horizon
    scheduler leftRemaining left leftActive (.activate actor) leftTrace selected leftMoved
  obtain ⟨rightActiveTrace⟩ := (app).raw_trace_environment (inputs.map State.initial)
    horizon
    scheduler rightRemaining right rightActive (.activate actor) rightTrace (by
      rw [← environments, ← observeEnvironment_eq_of_bindingTraffic who sameTraffic]
      exact selected) rightMoved
  have leftFacts := legalFacts timeouts leaks inputs horizon scheduler _ leftActiveTrace
  have rightFacts := legalFacts timeouts leaks inputs horizon scheduler _ rightActiveTrace
  have silentTraffic : bindingTraffic timeouts leaks who
      (leftActive.respond app actor ⟨none⟩) =
      bindingTraffic timeouts leaks who (rightActive.respond app actor ⟨none⟩) :=
    bindingTraffic_respond_other other.symm activated _ _ (Or.inl ⟨rfl, rfl⟩)
  cases turnEq : left.application.publicView.ownTurn? actor with
  | none =>
      have rightTurn : right.application.publicView.ownTurn? actor = none := publics ▸ turnEq
      have leftSilent : turnPolicy timeouts leaks bound turns
          firstTurnTiming reference actor (leftActive.logs actor)
          (leftActive.observe app actor) = PMF.pure ⟨none⟩ := by
        unfold turnPolicy
        have noTurn : (leftActive.observe app actor).application.publicView.ownTurn? actor =
            none := turnEq
        rw [noTurn]
        rfl
      have rightSilent : turnPolicy timeouts leaks bound turns
          firstTurnTiming reference actor (rightActive.logs actor)
          (rightActive.observe app actor) = PMF.pure ⟨none⟩ := by
        unfold turnPolicy
        have noTurn : (rightActive.observe app actor).application.publicView.ownTurn? actor =
            none := rightTurn
        rw [noTurn]
        rfl
      exact ⟨⟨none⟩, ⟨none⟩, leftSilent, rightSilent, rfl, silentTraffic⟩
  | some event =>
      have rightTurn : right.application.publicView.ownTurn? actor = some event :=
        publics ▸ turnEq
      obtain ⟨readyView, owned⟩ := left.application.publicView.ownTurn?_spec actor event turnEq
      have ready := (left.application.publicView_eventReady event).mp readyView
      have cuts := cut_eq_of_publicView_eq publics
      have rightReady : right.application.config.cut.Ready event := by rw [← cuts]; exact ready
      have publication := publications event ready
      have leftActiveOwner : actor ∉ leftActive.application.config.defaulted :=
        leftActive.application.active_of_ready_owned leftFacts.quiescent ready owned
      have rightActiveOwner : actor ∉ rightActive.application.config.defaulted :=
        rightActive.application.active_of_ready_owned rightFacts.quiescent rightReady owned
      obtain ⟨sameFirst, sameRecorded⟩ := sameTurns event ready
      cases node : nodeView graph event with
      | bind owner payload outputEq codeEq =>
          have impossible := publication
          rw [outputEq] at impossible
          exact impossible.elim
      | sample payload law outputEq codeEq =>
          have impossible := publication
          rw [outputEq] at impossible
          exact impossible.elim
      | resolve owner payload binding checks outputEq codeEq =>
          have sameOwner : owner = actor :=
            Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
          subst owner
          obtain ⟨acceptedSame, storedOf⟩ :=
            agree event actor payload binding checks outputEq codeEq node other ready
          have leftKernel := decides left.application.config event actor payload binding checks
            outputEq codeEq node owned leftActiveOwner
          have rightKernel := decides right.application.config event actor payload binding checks
            outputEq codeEq node owned rightActiveOwner
          rw [referenceTurnPolicy_eq_decided_of_kernel bound turns reference actor event owned
              leftActive turnEq leftActiveOwner _ leftKernel,
            referenceTurnPolicy_eq_decided_of_kernel bound turns reference actor event owned
              rightActive rightTurn rightActiveOwner _ rightKernel, ← acceptedSame]
          cases acceptedEq : openingAccepted event left.application.config.store
          · exact ⟨⟨none⟩, ⟨none⟩, decidedTurnPolicy_withhold_silent bound leftActive node,
              decidedTurnPolicy_withhold_silent bound rightActive node, rfl, silentTraffic⟩
          have storedEq := storedOf acceptedEq
          let action := cast (congrArg EventField.Action outputEq.symm) true
          by_cases opened : ownerTurns actor event left = 0 ∧
              eventRecorded timeouts leaks (left.logs actor) event = false ∧
              left.application.publicView.InclusionFitsDeadline timeouts bound event
          · obtain ⟨first, unrecorded, fits⟩ := opened
            have rightFirst : ownerTurns actor event right = 0 := sameFirst.mp first
            have rightUnrecorded : eventRecorded timeouts leaks (right.logs actor) event =
              false :=
              (sameRecorded first) ▸ unrecorded
            have rightFits : right.application.publicView.InclusionFitsDeadline timeouts bound
                event := publics ▸ fits
            rw [decidedTurnPolicy_open action leftActive turnEq first,
              decidedTurnPolicy_open action rightActive rightTurn rightFirst]
            by_cases success : ∃ value, binding.get? left.application.config.store =
                some (.success value)
            · obtain ⟨value, leftStored⟩ := success
              have rightStored : binding.get? right.application.config.store =
                  some (.success value) := storedEq ▸ leftStored
              obtain ⟨candidate, leftAccepted, candidateOwner, leftFixed⟩ :=
                leftFacts.binding.success_provenance binding value leftStored
              have rightAccepted : rightActive.application.accepted binding.field =
                  some candidate := by
                change right.application.accepted binding.field = _
                exact (congrFun (congrArg PublicView.accepted publics) binding.field).symm.trans
                  leftAccepted
              obtain ⟨rightCandidate, acceptedOther, _, rightFixed⟩ :=
                rightFacts.binding.success_provenance binding value rightStored
              have candidateEq : rightCandidate = candidate :=
                Option.some.inj (acceptedOther.symm.trans rightAccepted)
              subst rightCandidate
              let leftMaterial :=
                (disclosureSubmission (.opening event candidate ⟨payload, value⟩)).normalizeReactive
                actor ((app).observePlayer leftActive.application actor)
                (leftActive.network.known actor)
              let rightMaterial :=
                (disclosureSubmission (.opening event candidate ⟨payload, value⟩)).normalizeReactive
                actor ((app).observePlayer rightActive.application actor)
                (rightActive.network.known actor)
              have leftDecision : canonicalServiceDecision timeouts leaks actor
                  (leftActive.logs actor) (leftActive.observe app actor) event action =
                    ⟨some leftMaterial⟩ :=
                canonical_opening_exact outputEq codeEq node leftActive leftFacts.inputs candidate
                  value leftAccepted candidateOwner leftFixed leftActiveOwner leftStored
              have rightDecision : canonicalServiceDecision timeouts leaks actor
                  (rightActive.logs actor) (rightActive.observe app actor) event action =
                    ⟨some rightMaterial⟩ :=
                canonical_opening_exact outputEq codeEq node rightActive rightFacts.inputs
                  candidate value rightAccepted candidateOwner rightFixed rightActiveOwner
                  rightStored
              refine ⟨⟨some leftMaterial⟩, ⟨some rightMaterial⟩,
                decidedOpportunity_transmits action leftActive unrecorded fits _ leftDecision,
                decidedOpportunity_transmits action rightActive rightUnrecorded rightFits _
                  rightDecision, rfl, ?_⟩
              apply bindingTraffic_respond_other other.symm activated
              refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
              rw [opening_normal_packet leftActive actor event candidate ⟨payload, value⟩
                candidateOwner leftFixed, opening_normal_packet rightActive actor event candidate
                ⟨payload, value⟩ candidateOwner rightFixed]
              have activePublics : leftActive.application.publicView =
                  rightActive.application.publicView := publics
              rw [activePublics]
            · push Not at success
              have unavailable (current : (app).Execution)
                  (failed : ∀ value, binding.get? current.application.config.store ≠
                    some (.success value)) :
                  canonicalServiceDecision timeouts leaks actor (current.logs actor)
                    (current.observe app actor) event action = ⟨none⟩ :=
                canonicalServiceDecision_resolution_unavailable timeouts leaks actor
                  (current.logs actor) (current.observe app actor) event actor payload binding
                  checks outputEq codeEq node (fun value _ observed _ _ => by
                    apply failed value
                    have visible : binding.get? (graph.playerStore actor
                        current.application.config.store) =
                        binding.get? current.application.config.store :=
                      binding.get?_playerStore actor _ rfl
                    rw [← visible]
                    exact observed)
              have silentAt (current : (app).Execution)
                  (failed : ∀ value, binding.get? current.application.config.store ≠
                    some (.success value)) :
                  fixedOpportunity timeouts leaks bound actor event action (current.logs actor)
                    (current.observe app actor) = PMF.pure ⟨none⟩ := by
                unfold fixedOpportunity
                rw [unavailable current failed]
                split_ifs <;> rfl
              refine ⟨⟨none⟩, ⟨none⟩, silentAt leftActive success,
                silentAt rightActive (fun value stored => success value (storedEq.trans stored)),
                rfl, silentTraffic⟩
          · have rightClosed : ¬ (ownerTurns actor event right = 0 ∧
                eventRecorded timeouts leaks (right.logs actor) event = false ∧
                right.application.publicView.InclusionFitsDeadline timeouts bound event) := by
              rintro ⟨rightFirst, rightUnrecorded, rightFits⟩
              have first := sameFirst.mpr rightFirst
              exact opened ⟨first, (sameRecorded first).trans rightUnrecorded, publics ▸ rightFits⟩
            exact ⟨⟨none⟩, ⟨none⟩, decidedTurnPolicy_closed action leftActive turnEq opened,
              decidedTurnPolicy_closed action rightActive rightTurn rightClosed, rfl,
              silentTraffic⟩

/-- A decided client either stays silent or sends its canonical decision. -/
theorem decidedTurnPolicy_support (bound : graph.EventId → Nat)
    (owner : Player) (event : graph.EventId)
    (action : graph.Action event)
    (past : List (app).PlayerEntry)
    (view : (app).PlayerView)
    (response : (app).Action)
    (chosen : response ∈
      (decidedTurnPolicy timeouts leaks bound owner event action past view).support) :
    response = ⟨none⟩ ∨
      response = canonicalServiceDecision timeouts leaks owner past
        view event action := by
  unfold decidedTurnPolicy ReactiveApplication.turnScheduledPolicy at chosen
  dsimp only at chosen
  split at chosen
  · unfold fixedOpportunity at chosen
    split_ifs at chosen <;>
      first
      | exact Or.inl ((PMF.mem_support_pure_iff _ _).mp chosen)
      | exact Or.inr ((PMF.mem_support_pure_iff _ _).mp chosen)
  · exact Or.inl ((PMF.mem_support_pure_iff _ _).mp chosen)

/-- **An honest client in a block submits only accepted reveals.** Among
concurrently ready reveals, a first-turn effective-opening client answers an
activation with a response that submits an event only when that event is its
own ready reveal and its opening is accepted. -/
theorem honest_block_submits_accepted (bound : graph.EventId → Nat)
    (turns : Nat) (reference : graph.BehavioralProfile)
    (decides : OpensAcceptedPublications reference)
    (execution : (app).Execution) (owner : Player)
    (quiescent : ∀ query, ¬ execution.application.AutomaticReady query)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (response : (app).Action)
    (chosen : response ∈ (turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner (execution.logs owner)
      (execution.observe (app) owner)).support)
    (event : graph.EventId)
    (submitted : submittedEvent? timeouts leaks response = some event) :
    execution.application.config.cut.Ready event ∧
      graph.actor? event = some owner ∧
      openingAccepted event execution.application.config.store = true := by
  cases turnEq : execution.application.publicView.ownTurn? owner with
  | none =>
      have silent : turnPolicy timeouts leaks bound turns
          firstTurnTiming reference owner (execution.logs owner)
          (execution.observe app owner) = PMF.pure ⟨none⟩ := by
        unfold turnPolicy
        have noTurn : (execution.observe app owner).application.publicView.ownTurn? owner =
            none := turnEq
        rw [noTurn]
        rfl
      rw [silent, PMF.mem_support_pure_iff] at chosen
      subst chosen
      cases submitted
  | some current =>
      obtain ⟨readyView, owned⟩ :=
        execution.application.publicView.ownTurn?_spec owner current turnEq
      have ready := (execution.application.publicView_eventReady current).mp readyView
      have active : owner ∉ execution.application.config.defaulted :=
        execution.application.active_of_ready_owned quiescent ready owned
      obtain ⟨actorName, payload, binding, checks, outputEq, codeEq, node⟩ :=
        exists_resolve_of_publication (publications current ready)
      have actorSame : actorName = owner :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst actorName
      have kernel := decides execution.application.config current owner payload binding checks
        outputEq codeEq node owned active
      rw [referenceTurnPolicy_eq_decided_of_kernel bound turns reference owner current owned
        execution turnEq active _ kernel] at chosen
      cases acceptedEq : openingAccepted current execution.application.config.store
      · rw [acceptedEq, decidedTurnPolicy_withhold_silent bound execution node,
          PMF.mem_support_pure_iff] at chosen
        subst chosen
        cases submitted
      · rw [acceptedEq] at chosen
        rcases decidedTurnPolicy_support bound owner current _ _ _ response chosen with
          silent | decided
        · subst silent
          cases submitted
        · rcases canonicalServiceDecision_submittedEvent timeouts leaks owner (execution.logs owner)
            (execution.observe app owner) current _ with
            none | named
          · rw [← decided, submitted] at none
            cases none
          · rw [← decided, submitted] at named
            cases named
            exact ⟨ready, owned, acceptedEq⟩

end Vegas
