module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.BindingSubmission
public import Vegas.Ledger.View.Round
public import Vegas.Ledger.Client.CanonicalSlots
public import Vegas.Ledger.Contract.HandleInvariant
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Menu.GuardedResponse
public import Vegas.Ledger.Response.SilentAction
public import Vegas.Ledger.Client.TurnActionDistribution

@[expose] public section

/-! # What an action shows on the network

A player that acts at an event sends nothing, sends a commitment, or opens a stored value.
Another player sees which of these it is, and the value if there is one, but nothing about the
value inside a commitment. `Vegas.shownAction` is this part of an action.

`Vegas.turnPolicy_traffic_congr` says that the shown part is all there is to see. If two
executions look the same to a player, and the owner of the current event shows the same with the
same probabilities in both, then the two executions still look the same after its response.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- What carrying out an action shows on the network: `none` if nothing is sent, `some none` for
a commitment, and `some (some raw)` for opening the stored value `raw`. -/
def shownAction (store : EventGraph.Store graph.layout) (event : graph.EventId)
    (action : graph.Action event) : Option (Option (Raw L)) :=
  match nodeView graph event with
  | .sample .. => none
  | .bind _ payload outputEq _ =>
      (cast (congrArg EventField.Action outputEq) action :
        Option (PublicationResult (L.Val payload))).map fun _ => none
  | .resolve _ payload binding _ outputEq _ =>
      if (cast (congrArg EventField.Action outputEq) action : Bool) then
        match binding.get? store with
        | some (.success value) => some (some ⟨payload, value⟩)
        | _ => none
      else none

section Shown

variable {event : graph.EventId} {owner : Player} {payload : L.Ty}

omit [DecidableEq Player] in
/-- A commitment shows only whether there is one. -/
theorem shownAction_bind {outputEq : graph.outputLayout event = .binding owner payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .bind owner payload}
    (node : nodeView graph event = .bind owner payload outputEq codeEq)
    (store : EventGraph.Store graph.layout) (choice : Option (PublicationResult (L.Val payload))) :
    shownAction store event (cast (congrArg EventField.Action outputEq.symm) choice) =
      choice.map fun _ => none := by
  simp only [shownAction, node, cast_cast, cast_eq]

variable {binding : FieldRef graph.layout (.binding owner payload)}
  {checks : List (GuardCheck graph.layout payload)}
  {outputEq : graph.outputLayout event = .publication payload}
  {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
    .resolve owner payload binding checks}

omit [DecidableEq Player] in
/-- Withholding shows nothing. -/
theorem shownAction_withhold
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (store : EventGraph.Store graph.layout) :
    shownAction store event (cast (congrArg EventField.Action outputEq.symm) false) = none := by
  simp only [shownAction, node, cast_cast, cast_eq, Bool.false_eq_true, ite_false]

omit [DecidableEq Player] in
/-- Opening a successful commitment shows its value. -/
theorem shownAction_open
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    {store : EventGraph.Store graph.layout} {value : L.Val payload}
    (stored : binding.get? store = some (.success value)) :
    shownAction store event (cast (congrArg EventField.Action outputEq.symm) true) =
      some (some ⟨payload, value⟩) := by
  simp only [shownAction, node, cast_cast, cast_eq, ite_true, stored]

omit [DecidableEq Player] in
/-- Without a successful commitment there is nothing to open. -/
theorem shownAction_open_failed
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    {store : EventGraph.Store graph.layout}
    (failed : ∀ value, binding.get? store ≠ some (.success value)) :
    shownAction store event (cast (congrArg EventField.Action outputEq.symm) true) = none := by
  simp only [shownAction, node, cast_cast, cast_eq, ite_true]

omit [DecidableEq Player] in
/-- Two stores that show the same when a reveal opens hold the same successful commitment. -/
theorem stored_of_shownAction
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    {left right : EventGraph.Store graph.layout}
    (same : ∀ action, shownAction left event action = shownAction right event action)
    {value : L.Val payload} (stored : binding.get? left = some (.success value)) :
    binding.get? right = some (.success value) := by
  have shown := (shownAction_open node stored).symm.trans (same _)
  by_cases success : ∃ other, binding.get? right = some (.success other)
  · obtain ⟨other, rightStored⟩ := success
    rw [shownAction_open node rightStored] at shown
    simp only [Option.some.injEq, Raw.mk.injEq, heq_eq_eq, true_and] at shown
    rw [rightStored, shown]
  · push Not at success
    rw [shownAction_open_failed node success] at shown
    cases shown

omit [DecidableEq Player] in
/-- Stores with the same commitment show the same. -/
theorem shownAction_congr_of_stored
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    {left right : EventGraph.Store graph.layout} (same : binding.get? left = binding.get? right)
    (action : graph.Action event) :
    shownAction left event action = shownAction right event action := by
  simp only [shownAction, node, same]

omit [DecidableEq Player] in
/-- What a commitment shows does not depend on the store. -/
theorem shownAction_congr_of_binding
    (outputEq : graph.outputLayout event = .binding owner payload)
    (left right : EventGraph.Store graph.layout) (action : graph.Action event) :
    shownAction left event action = shownAction right event action := by
  have node := nodeView_eq_bind outputEq (EventCode.cast_eq_bind (graph.nodes event) outputEq)
  simp only [shownAction, node]

end Shown

omit [DecidableEq Player] in
/-- Two stores in which some action opens the same value show the same for every action. -/
theorem shownAction_congr_of_shown {left right : EventGraph.Store graph.layout}
    {event : graph.EventId} {leftAction rightAction : graph.Action event}
    (same : shownAction left event leftAction = shownAction right event rightAction)
    (sends : shownAction left event leftAction ≠ none) (action : graph.Action event) :
    shownAction left event action = shownAction right event action := by
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq => simp only [shownAction, node]
  | bind owner payload outputEq codeEq => simp only [shownAction, node]
  | resolve owner payload binding checks outputEq codeEq =>
      have opened (store : EventGraph.Store graph.layout) (chosen : graph.Action event)
          (shows : shownAction store event chosen ≠ none) :
          ∃ value, binding.get? store = some (.success value) ∧
            shownAction store event chosen = some (some ⟨payload, value⟩) := by
        simp only [shownAction, node] at shows ⊢
        split at shows
        · rename_i disclosed
          rw [ite_eq_left disclosed]
          split at shows
          · rename_i value stored
            exact ⟨value, stored, rfl⟩
          · exact (shows rfl).elim
        · exact (shows rfl).elim
      obtain ⟨value, leftStored, leftShown⟩ := opened left leftAction sends
      obtain ⟨other, rightStored, rightShown⟩ := opened right rightAction (same ▸ sends)
      rw [leftShown, rightShown] at same
      simp only [Option.some.injEq, Raw.mk.injEq, heq_eq_eq, true_and] at same
      exact shownAction_congr_of_stored node (by rw [leftStored, rightStored, same]) action

/-- A player that never omits a commitment shows one. -/
theorem actionDistribution_map_shownAction_of_submits {reference : graph.BehavioralProfile}
    (submits : graph.SubmitsBindings reference) (config : graph.Config) {event : graph.EventId}
    {owner : Player} {payload : L.Ty}
    (outputEq : graph.outputLayout event = .binding owner payload)
    (active : owner ∉ config.disqualified) (store : EventGraph.Store graph.layout) :
    (actionDistribution reference config event).map (shownAction store event) =
      PMF.pure (some none) := by
  have codeEq := EventCode.cast_eq_bind (graph.nodes event) outputEq
  rw [actionDistribution_of_actor _ _ (nodeView_bind_actor outputEq codeEq),
    dite_eq_right active]
  refine (map_congr_on_support _ fun action chosen => ?_).trans (PMF.map_const _ (some none))
  obtain ⟨choice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
      action = cast (congrArg EventField.Action outputEq.symm) choice :=
    ⟨cast (congrArg EventField.Action outputEq) action, by simp⟩
  have sent := EventField.submitted_cast outputEq _ (submits owner event _ _ _ _ chosen)
  rw [cast_cast, cast_eq] at sent
  rw [shownAction_bind (nodeView_eq_bind outputEq codeEq)]
  obtain ⟨_, rfl⟩ := Option.isSome_iff_exists.mp sent
  rfl

variable {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Two responses of another player that both send nothing, or both send the same packet, keep
the traffic equal. -/
theorem bindingTraffic_respond_other {who actor : Player} (different : who ≠ actor)
    {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (leftResponse rightResponse : (app).Action)
    (packets : (leftResponse.transmission = none ∧ rightResponse.transmission = none) ∨
      ∃ leftMaterial rightMaterial, leftResponse = ⟨some leftMaterial⟩ ∧
        rightResponse = ⟨some rightMaterial⟩ ∧
        (app).packet ((app).submit left.application actor leftMaterial) actor
            (left.network.known actor) leftMaterial =
          (app).packet ((app).submit right.application actor rightMaterial) actor
            (right.network.known actor) rightMaterial) :
    bindingTraffic timeouts leaks who (left.respond (app) actor leftResponse) =
      bindingTraffic timeouts leaks who (right.respond (app) actor rightResponse) := by
  have networks : left.network = right.network := congrArg Prod.fst same
  have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have recalled : left.logs who = right.logs who := congrArg (fun value => value.2.2.2.1) same
  have views : left.application.playerView who = right.application.playerView who :=
    congrArg (fun value => value.2.2.2.2.1) same
  have kept (execution : (app).Execution) (response : (app).Action) :
      (execution.respond app actor response).application.playerView who =
        execution.application.playerView who := by
    rcases response with ⟨transmission⟩
    cases transmission with
    | none => rfl
    | some material =>
        exact (submitStep_playerView_other (material.call.register execution.application actor)
          actor who different material.call.packet).trans
            (material.call.register_other execution.application actor who different)
  have afterViews : (left.respond app actor leftResponse).application.playerView who =
      (right.respond app actor rightResponse).application.playerView who := by
    rw [kept, kept, views]
  have afterNetworks : (left.respond app actor leftResponse).network =
      (right.respond app actor rightResponse).network := by
    rcases packets with ⟨leftQuiet, rightQuiet⟩ | ⟨leftMaterial, rightMaterial, rfl, rfl, packet⟩
    · rcases leftResponse with ⟨leftTransmission⟩
      rcases rightResponse with ⟨rightTransmission⟩
      change leftTransmission = none at leftQuiet
      change rightTransmission = none at rightQuiet
      subst leftQuiet rightQuiet
      exact networks
    · simp only [ReactiveApplication.Execution.respond]
      rw [packet, networks]
  refine Prod.ext afterNetworks (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext afterViews (congrArg PlayerView.publicView afterViews)))))
  · exact receipts
  · exact environments
  · change (left.respond app actor leftResponse).logs who =
      (right.respond app actor rightResponse).logs who
    rw [(app).respond_recall_other left actor who different,
      (app).respond_recall_other right actor who different, recalled]

/-- The packet that opens a candidate names the event, the candidate and the value. -/
private theorem opening_packet (execution : (app).Execution) (owner : Player)
    (event : graph.EventId) (candidate : Handle graph) (raw : Raw L)
    (owned : candidate.1 = owner)
    (fixed : execution.application.candidates.lookup candidate = .openable raw) :
    let material := (disclosureSubmission (.opening event candidate raw)).normalizeReactive
      owner ((app).observePlayer execution.application owner) (execution.network.known owner)
    (app).packet ((app).submit execution.application owner material) owner
      (execution.network.known owner) material =
      ⟨.opening event candidate raw, some ⟨candidate, raw⟩,
        execution.application.publicView.tokenFor (.opening event candidate raw)⟩ := by
  intro material
  let original := disclosureSubmission (.opening event candidate raw)
  let normal := reactiveNormalization timeouts leaks
  change (app).packet ((app).submit execution.application owner
      (normal.normalize owner ((app).observePlayer execution.application owner)
        (execution.network.known owner) original)) owner (execution.network.known owner)
      (normal.normalize owner ((app).observePlayer execution.application owner)
        (execution.network.known owner) original) = _
  rw [normal.submit, normal.packet]
  change WitnessedPacket.mk _ _ _ = WitnessedPacket.mk _ _ _
  congr 1
  exact WitnessedSubmission.emit_owned original.call
    ((app).submit execution.application owner original) owner (execution.network.known owner)
    ⟨candidate, raw⟩ owned (by
      change execution.application.candidates.lookup candidate = .openable raw
      exact fixed)

/-- An action that shows nothing sends nothing. -/
theorem canonicalServiceDecision_of_shown_none (execution : (app).Execution) (owner : Player)
    (event : graph.EventId) (owned : graph.actor? event = some owner)
    (action : graph.Action event)
    (shown : shownAction execution.application.config.store event action = none) :
    canonicalServiceDecision timeouts leaks owner (execution.logs owner)
      (execution.observe (app) owner) event action = ⟨none⟩ := by
  have quiet (silent : SilentAction event action) :
      canonicalServiceDecision timeouts leaks owner (execution.logs owner)
        (execution.observe (app) owner) event action = ⟨none⟩ := by
    have sent := canonicalServiceDecision_silent owner (execution.logs owner)
      (execution.observe (app) owner) event action silent
    generalize canonicalServiceDecision timeouts leaks owner (execution.logs owner)
      (execution.observe (app) owner) event action = response at sent ⊢
    cases response
    cases sent
    rfl
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      cases (nodeView_sample_actor outputEq codeEq).symm.trans owned
  | bind actor payload outputEq codeEq =>
      apply quiet
      simpa only [shownAction, SilentAction, node, Option.map_eq_none_iff] using shown
  | resolve actor payload binding checks outputEq codeEq =>
      obtain rfl : actor = owner :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      cases disclosed : (cast (congrArg EventField.Action outputEq) action : Bool) with
      | false =>
          apply quiet
          simpa only [SilentAction, node] using disclosed
      | true =>
          obtain rfl : action = cast (congrArg EventField.Action outputEq.symm) true := by
            rw [← disclosed]
            simp
          apply canonicalServiceDecision_resolution_unavailable timeouts leaks actor _ _ event
            actor payload binding checks outputEq codeEq node
          intro value _ observed _ _
          have stored : binding.get? execution.application.config.store = some (.success value) :=
            (binding.get?_playerStore actor _ rfl).symm.trans observed
          rw [shownAction_open node stored] at shown
          cases shown

/-- Two actions of another player that show the same send the same. The slot counted for a
commitment has to be fresh, so that the commitment can be made. -/
theorem canonicalServiceDecision_traffic_congr {who actor : Player} (different : who ≠ actor)
    {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (leftFacts : LegalFacts timeouts leaks left) (rightFacts : LegalFacts timeouts leaks right)
    {event : graph.EventId} (owned : graph.actor? event = some actor)
    (leftReady : left.application.config.cut.Ready event)
    (rightReady : right.application.config.cut.Ready event)
    (leftFresh : left.application.candidates.lookup
      (actor, .prepared (left.application.publicView.bindingCount actor)) = .fresh)
    (rightFresh : right.application.candidates.lookup
      (actor, .prepared (right.application.publicView.bindingCount actor)) = .fresh)
    (leftAction rightAction : graph.Action event)
    (shown : shownAction left.application.config.store event leftAction =
      shownAction right.application.config.store event rightAction) :
    bindingTraffic timeouts leaks who (left.respond (app) actor
        (canonicalServiceDecision timeouts leaks actor (left.logs actor)
          (left.observe (app) actor) event leftAction)) =
      bindingTraffic timeouts leaks who (right.respond (app) actor
        (canonicalServiceDecision timeouts leaks actor (right.logs actor)
          (right.observe (app) actor) event rightAction)) := by
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  have leftActive : actor ∉ left.application.config.disqualified :=
    left.application.active_of_ready_owned leftFacts.quiescent leftReady owned
  have rightActive : actor ∉ right.application.config.disqualified :=
    right.application.active_of_ready_owned rightFacts.quiescent rightReady owned
  apply bindingTraffic_respond_other different same
  cases seen : shownAction left.application.config.store event leftAction with
  | none =>
      left
      rw [canonicalServiceDecision_of_shown_none left actor event owned leftAction seen,
        canonicalServiceDecision_of_shown_none right actor event owned rightAction
          (shown.symm.trans seen)]
      exact ⟨rfl, rfl⟩
  | some value =>
      right
      have rightSeen := shown.symm.trans seen
      cases node : nodeView graph event with
      | sample payload law outputEq codeEq =>
          cases (nodeView_sample_actor outputEq codeEq).symm.trans owned
      | bind owner payload outputEq codeEq =>
          obtain rfl : owner = actor :=
            Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
          have chosen (store : EventGraph.Store graph.layout) (action : graph.Action event)
              (some_ : shownAction store event action = some value) :
              ∃ result : PublicationResult (L.Val payload),
                action = cast (congrArg EventField.Action outputEq.symm) (some result) := by
            obtain ⟨choice, rfl⟩ : ∃ choice : Option (PublicationResult (L.Val payload)),
                action = cast (congrArg EventField.Action outputEq.symm) choice :=
              ⟨cast (congrArg EventField.Action outputEq) action, by simp⟩
            rw [shownAction_bind node] at some_
            obtain ⟨result, rfl, _⟩ := Option.map_eq_some_iff.mp some_
            exact ⟨result, rfl⟩
          obtain ⟨leftResult, rfl⟩ := chosen _ _ seen
          obtain ⟨rightResult, rfl⟩ := chosen _ _ rightSeen
          rw [canonicalServiceDecision_binding timeouts leaks owner _ (left.observe app owner) event
              payload outputEq codeEq node leftActive _
              (canonicalFreshSlot_canonical owner (left.observe app owner).application leftFresh)
              leftResult,
            canonicalServiceDecision_binding timeouts leaks owner _ (right.observe app owner) event
              payload outputEq codeEq node rightActive _
              (canonicalFreshSlot_canonical owner (right.observe app owner).application rightFresh)
              rightResult]
          refine ⟨_, _, rfl, rfl, ?_⟩
          rw [reactiveApplication_packet_none, reactiveApplication_packet_none]
          change WitnessedPacket.mk (Payload.commitment event
              (owner, .prepared (left.application.publicView.bindingCount owner))) none
              (left.application.publicView.tokenFor _) = _
          rw [publics]
          rfl
      | resolve owner payload binding checks outputEq codeEq =>
          obtain rfl : owner = actor :=
            Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
          have opened (store : EventGraph.Store graph.layout) (action : graph.Action event)
              (some_ : shownAction store event action = some value) :
              action = cast (congrArg EventField.Action outputEq.symm) true ∧
                ∃ result, binding.get? store = some (.success result) ∧
                  value = some ⟨payload, result⟩ := by
            obtain ⟨choice, rfl⟩ : ∃ choice : Bool,
                action = cast (congrArg EventField.Action outputEq.symm) choice :=
              ⟨cast (congrArg EventField.Action outputEq) action, by simp⟩
            cases choice with
            | false => cases (shownAction_withhold node store).symm.trans some_
            | true =>
                refine ⟨rfl, ?_⟩
                by_cases success : ∃ result, binding.get? store = some (.success result)
                · obtain ⟨result, stored⟩ := success
                  exact ⟨result, stored,
                    Option.some.inj (some_.symm.trans (shownAction_open node stored))⟩
                · push Not at success
                  cases (shownAction_open_failed node success).symm.trans some_
          obtain ⟨rfl, result, leftStored, rfl⟩ := opened _ _ seen
          obtain ⟨rfl, other, rightStored, equal⟩ := opened _ _ rightSeen
          obtain rfl : result = other := by
            simpa only [Option.some.injEq, Raw.mk.injEq, heq_eq_eq, true_and] using equal
          obtain ⟨candidate, leftAccepted, candidateOwner, leftFixed⟩ :=
            leftFacts.binding.success_provenance binding result leftStored
          have rightAccepted : right.application.accepted binding.field = some candidate :=
            (congrFun (congrArg PublicView.accepted publics) binding.field).symm.trans leftAccepted
          obtain ⟨rightCandidate, acceptedOther, _, rightFixed⟩ :=
            rightFacts.binding.success_provenance binding result rightStored
          obtain rfl : rightCandidate = candidate :=
            Option.some.inj (acceptedOther.symm.trans rightAccepted)
          have decision (current : (app).Execution) (facts : LegalFacts timeouts leaks current)
              (active : owner ∉ current.application.config.disqualified)
              (accepted : current.application.accepted binding.field = some rightCandidate)
              (fixed : current.application.candidates.lookup rightCandidate =
                .openable ⟨payload, result⟩)
              (stored : binding.get? current.application.config.store = some (.success result)) :=
            (canonicalServiceDecision_eq_of_not_bind timeouts leaks owner (current.logs owner)
              (current.observe app owner) event
              (cast (congrArg EventField.Action outputEq.symm) true)
              (fun _ _ _ _ bind => by rw [node] at bind; cases bind)).trans
              (serviceDecision_authentic_opening timeouts leaks current facts.inputs owner event
                payload binding checks outputEq codeEq node rightCandidate result accepted
                candidateOwner fixed active stored)
          refine ⟨_, _, decision left leftFacts leftActive leftAccepted leftFixed leftStored,
            decision right rightFacts rightActive rightAccepted rightFixed rightStored, ?_⟩
          rw [opening_packet left owner event rightCandidate ⟨payload, result⟩ candidateOwner
              leftFixed,
            opening_packet right owner event rightCandidate ⟨payload, result⟩ candidateOwner
              rightFixed, publics]

/-- **What is shown is all there is to see.** If two executions look the same to `who`, and the
owner of the current event shows the same with the same probabilities in both, then they still
look the same after its response. -/
theorem turnPolicy_traffic_congr {horizon leftRemaining rightRemaining : Nat}
    {scheduler : (app).Scheduler} (serial : graph.ActorSerial)
    (bound : graph.EventId → Nat) (turns : Nat) (leftReference rightReference :
      graph.BehavioralProfile)
    {who actor : Player} (different : who ≠ actor) {left right : (app).Execution}
    (leftTrace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨leftRemaining, some actor, left⟩))
    (rightTrace : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
      (some ⟨rightRemaining, some actor, right⟩))
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (leftAtTurn : OwnSubmissionsAtTurn timeouts leaks left actor)
    (rightAtTurn : OwnSubmissionsAtTurn timeouts leaks right actor)
    (leftSlots : CanonicalSlotsUsed timeouts leaks left actor)
    (rightSlots : CanonicalSlotsUsed timeouts leaks right actor)
    (sameTurn : ∀ event, turnIndex timeouts leaks actor event (left.logs actor)
        (left.observe (app) actor) =
      turnIndex timeouts leaks actor event (right.logs actor) (right.observe (app) actor))
    (sameRecord : ∀ event, eventRecorded timeouts leaks (left.logs actor) event =
      eventRecorded timeouts leaks (right.logs actor) event)
    (shown : ∀ event, graph.actor? event = some actor →
      left.application.config.cut.Ready event →
      (actionDistribution leftReference left.application.config event).map
          (shownAction left.application.config.store event) =
        (actionDistribution rightReference right.application.config event).map
          (shownAction right.application.config.store event)) :
    ((turnPolicy timeouts leaks bound turns firstTurnTiming leftReference actor
        (left.logs actor) (left.observe (app) actor)).map (left.respond (app) actor)).map
          (bindingTraffic timeouts leaks who) =
      ((turnPolicy timeouts leaks bound turns firstTurnTiming rightReference actor
        (right.logs actor) (right.observe (app) actor)).map (right.respond (app) actor)).map
          (bindingTraffic timeouts leaks who) := by
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  have silent {leftLaw rightLaw : PMF (app).Action} (leftQuiet : leftLaw = PMF.pure ⟨none⟩)
      (rightQuiet : rightLaw = PMF.pure ⟨none⟩) :
      (leftLaw.map (left.respond (app) actor)).map (bindingTraffic timeouts leaks who) =
        (rightLaw.map (right.respond (app) actor)).map (bindingTraffic timeouts leaks who) := by
    rw [leftQuiet, rightQuiet, PMF.pure_map, PMF.pure_map, PMF.pure_map, PMF.pure_map]
    exact congrArg PMF.pure
      (bindingTraffic_respond_other different same _ _ (Or.inl ⟨rfl, rfl⟩))
  cases serving : left.application.publicView.ownTurn? actor with
  | none =>
      have quiet (reference : graph.BehavioralProfile) (current : (app).Execution)
          (idle : current.application.publicView.ownTurn? actor = none) :
          turnPolicy timeouts leaks bound turns firstTurnTiming reference actor
            (current.logs actor) (current.observe (app) actor) = PMF.pure ⟨none⟩ := by
        have noTurn : (current.observe (app) actor).application.publicView.ownTurn? actor =
          none := idle
        simp only [turnPolicy, noTurn, ReactiveApplication.silentPolicy_apply]
      exact silent (quiet _ _ serving) (quiet _ _ (publics ▸ serving))
  | some event =>
      have rightServing : right.application.publicView.ownTurn? actor = some event :=
        publics ▸ serving
      obtain ⟨visible, owned⟩ := left.application.publicView.ownTurn?_spec actor event serving
      have leftReady := (left.application.publicView_eventReady event).mp visible
      have rightReady : right.application.config.cut.Ready event := by
        rw [← cut_eq_of_publicView_eq publics]
        exact leftReady
      by_cases first : turnIndex timeouts leaks actor event (left.logs actor)
          (left.observe (app) actor) = some 0
      swap
      · exact silent (turnPolicy_later owned serving first)
          (turnPolicy_later owned rightServing (sameTurn event ▸ first))
      have rightFirst := (sameTurn event).symm.trans first
      by_cases sends : eventRecorded timeouts leaks (left.logs actor) event = false ∧
          left.application.publicView.InclusionFitsDeadline timeouts bound event
      swap
      · have quiet (reference : graph.BehavioralProfile) (current : (app).Execution)
            (atFirst : turnIndex timeouts leaks actor event (current.logs actor)
              (current.observe (app) actor) = some 0)
            (closed : ¬ (eventRecorded timeouts leaks (current.logs actor) event = false ∧
              current.application.publicView.InclusionFitsDeadline timeouts bound event)) :
            turnPolicy timeouts leaks bound turns firstTurnTiming reference actor
              (current.logs actor) (current.observe (app) actor) = PMF.pure ⟨none⟩ := by
          rw [turnPolicy_first owned atFirst]
          unfold referenceOpportunity
          split_ifs with recorded fits
          · rfl
          · exact (closed ⟨Bool.eq_false_of_not_eq_true recorded, fits⟩).elim
          · rfl
        exact silent (quiet _ _ first sends)
          (quiet _ _ rightFirst (by rw [← sameRecord event, ← publics]; exact sends))
      obtain ⟨unrecorded, fits⟩ := sends
      have rightUnrecorded := (sameRecord event).symm.trans unrecorded
      rw [turnPolicy_first_actionDistribution timeouts leaks leftReference bound turns actor left
          event first owned unrecorded fits,
        turnPolicy_first_actionDistribution timeouts leaks rightReference bound turns actor right
          event rightFirst owned rightUnrecorded (publics ▸ fits)]
      have responses := bind_eq_of_map_eq _ _ _ _ (shown event owned leftReady)
        (fun action => PMF.pure (bindingTraffic timeouts leaks who (left.respond (app) actor
          (canonicalServiceDecision timeouts leaks actor (left.logs actor)
            (left.observe (app) actor) event action))))
        (fun action => PMF.pure (bindingTraffic timeouts leaks who (right.respond (app) actor
          (canonicalServiceDecision timeouts leaks actor (right.logs actor)
            (right.observe (app) actor) event action))))
        (fun leftAction _ rightAction _ equal => congrArg PMF.pure
          (canonicalServiceDecision_traffic_congr different same
            (legalFacts timeouts leaks inputs horizon scheduler _ leftTrace)
            (legalFacts timeouts leaks inputs horizon scheduler _ rightTrace) owned leftReady
            rightReady
            (canonicalSlot_fresh_of_used timeouts leaks leftTrace actor leftAtTurn leftSlots event
              (serial event) serving unrecorded)
            (canonicalSlot_fresh_of_used timeouts leaks rightTrace actor rightAtTurn rightSlots
              event (serial event) rightServing rightUnrecorded)
            leftAction rightAction equal))
      simp only [PMF.map_comp]
      exact (PMF.bind_pure_comp _ _).symm.trans (responses.trans (PMF.bind_pure_comp _ _))

end Vegas
