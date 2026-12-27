module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.AcceptedEventOwnership
public import Vegas.Pending.ReactiveOwnerWindow
public import Vegas.Pending.ReactiveSampleLikelihood
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.Pending.ReactiveOpeningLikelihood
public import Vegas.Pending.ActivationRecall
public import Vegas.Pending.TurnClient
public import Interaction.ReactiveMixtureRounds
public import Interaction.ReactiveRoundCongruence

@[expose] public section

/-! # What a player sees of one round

`Vegas.EventGraphRuntime.bindingTraffic` is what a player can see and remember of an execution,
together with the network and the scheduler's log. If two executions look the same to a player, then
the same scheduler command keeps them alike, except for two things: the answer of another player,
and the effect of a packet that is included. `Vegas.round_traffic_congr_of_answers` states this for
a whole round. The two exceptions are its hypotheses.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

omit [DecidableEq Player] in
/-- Equal public views have equal completed cuts. -/
theorem cut_eq_of_publicView_eq {left right : EventGraphRuntime.State graph}
    (same : left.publicView = right.publicView) : left.config.cut = right.config.cut := by
  apply EventGraph.cut_eq_of_completionOrder_eq
  exact congrArg (fun view : PublicView graph => view.observation.completionOrder) same

/-- Executions that look the same to `who` give `who` the same observation. -/
theorem observe_eq_of_bindingTraffic (who : Player) {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right) :
    left.observe app who = right.observe app who := by
  have networks : left.network = right.network := congrArg Prod.fst same
  have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
  have views : left.application.playerView who = right.application.playerView who :=
    congrArg (fun value => value.2.2.2.2.1) same
  change ReactiveApplication.PlayerView.mk _ _ _ = _
  rw [networks]
  exact congrArg₂ (fun view evidence =>
    (⟨right.network.observe who, view, evidence⟩ : (app).PlayerView)) views receipts

/-- Executions that look the same to a player give the scheduler the same observation. -/
theorem observeEnvironment_eq_of_bindingTraffic (who : Player) {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right) :
    left.observeEnvironment app = right.observeEnvironment app := by
  have networks : left.network = right.network := congrArg Prod.fst same
  have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
  have publics : left.application.publicView = right.application.publicView :=
    congrArg (fun value => value.2.2.2.2.2) same
  change ReactiveApplication.EnvironmentView.mk left.network.publicView
    left.application.publicView left.receipts = _
  rw [networks, publics, receipts]
  rfl

/-- Executions still look the same after the scheduler's log is replaced by the same list. -/
theorem bindingTraffic_with_environmentRecall (who : Player) {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (entries : List (app).EnvironmentEntry) :
    bindingTraffic timeouts leaks who { left with environmentRecall := entries } =
      bindingTraffic timeouts leaks who { right with environmentRecall := entries } := by
  dsimp only [EventGraphRuntime.bindingTraffic] at same ⊢
  exact congrArg (fun read => (read.1, read.2.1, entries, read.2.2.2)) same

/-- Executions still look the same after the same command is recorded. -/
theorem bindingTraffic_record (who : Player) {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (command : (app).Command) :
    bindingTraffic timeouts leaks who
        { left with environmentRecall := left.environmentRecall ++
          [⟨left.observeEnvironment app, command⟩] } =
      bindingTraffic timeouts leaks who
        { right with environmentRecall := right.environmentRecall ++
          [⟨right.observeEnvironment app, command⟩] } := by
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  rw [environments, observeEnvironment_eq_of_bindingTraffic who same]
  exact bindingTraffic_with_environmentRecall who same _

/-- If an application command has no effect of its own, then the ledger still completes the events
that are due and records the command. -/
private theorem environmentStep_application_of_pure (execution : (app).Execution)
    (command : EnvironmentCommand graph)
    (unchanged : environmentStep timeouts execution.application command =
      PMF.pure execution.application) :
    execution.environmentStep app (.application command) = PMF.pure
      { execution with
        application := execution.application.drain
        environmentRecall := execution.environmentRecall ++
          [⟨execution.observeEnvironment app, .application command⟩] } := by
  change (((environmentStep timeouts execution.application command).map
      State.drain).map fun state => { execution with application := state }).map _ = _
  rw [unchanged, PMF.pure_map, PMF.pure_map, PMF.pure_map]

/-- If the ledger handles a pending packet in the same way for `who` in two executions that look
the same to `who`, then they still look the same after the packet is included. -/
theorem include_bindingTraffic_of_handled {who : Player} {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (id : MessageId Player)
    (handled : ∀ message, left.network.lookup id = some message →
      (handle timeouts left.application ⟨message.id, message.payload.call⟩).map
          (fun state => state.playerView who) =
        (handle timeouts right.application ⟨message.id, message.payload.call⟩).map
          (fun state => state.playerView who)) :
    bindingTraffic timeouts leaks who (left.includePending app id) =
      bindingTraffic timeouts leaks who (right.includePending app id) := by
  have networks : left.network = right.network := congrArg Prod.fst same
  have views : left.application.playerView who = right.application.playerView who :=
    congrArg (fun value => value.2.2.2.2.1) same
  cases found : left.network.lookup id with
  | none =>
      have rightFound : right.network.lookup id = none := networks ▸ found
      have receipts : left.receipts = right.receipts := congrArg (fun value => value.2.1) same
      have environments : left.environmentRecall = right.environmentRecall :=
        congrArg (fun value => value.2.2.1) same
      have recalled : left.logs who = right.logs who :=
        congrArg (fun value => value.2.2.2.1) same
      have publics : left.application.publicView = right.application.publicView :=
        congrArg (fun value => value.2.2.2.2.2) same
      simp only [EventGraphRuntime.bindingTraffic, ReactiveApplication.Execution.includePending,
        MessageNetwork.includePending, found, rightFound]
      exact Prod.ext (by rw [networks]) (Prod.ext receipts
        (Prod.ext environments (Prod.ext recalled (Prod.ext views publics))))
  | some message =>
      apply bindingTraffic_include_of_handler timeouts leaks left right
          who same id message found
      simp only [reactiveApplication_handle]
      split
      · have beforeDrain := handled message found
        cases first : handle timeouts left.application
            ⟨message.id, message.payload.call⟩ with
        | none =>
            cases second : handle timeouts right.application
                ⟨message.id, message.payload.call⟩ with
            | none => rfl
            | some state => simp only [first, second, Option.map_none, Option.map_some,
                reduceCtorEq] at beforeDrain
        | some state =>
            cases second : handle timeouts right.application
                ⟨message.id, message.payload.call⟩ with
            | none => simp only [first, second, Option.map_none, Option.map_some,
                reduceCtorEq] at beforeDrain
            | some next =>
                have views : state.playerView who = next.playerView who := by
                  simpa only [first, second, Option.map_some, Option.some.injEq] using beforeDrain
                exact congrArg some (State.drain_playerView_congr state next who views)
      · rfl

/-- An application command shows `who` the same in two executions that look the same to `who`:
clocks and deadlines are public, and a random draw depends only on public data. -/
theorem application_environmentStep_traffic_congr {who : Player} {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (command : EnvironmentCommand graph) :
    (left.environmentStep app (.application command)).map (bindingTraffic timeouts leaks who) =
      (right.environmentStep app (.application command)).map
        (bindingTraffic timeouts leaks who) := by
  have pureCase : environmentStep timeouts left.application command =
      PMF.pure left.application →
      environmentStep timeouts right.application command =
        PMF.pure right.application →
      (left.environmentStep app (.application command)).map
          (bindingTraffic timeouts leaks who) =
        (right.environmentStep app (.application command)).map
          (bindingTraffic timeouts leaks who) := by
    intro leftPure rightPure
    rw [environmentStep_application_of_pure left command leftPure,
      environmentStep_application_of_pure right command rightPure, PMF.pure_map,
      PMF.pure_map]
    exact congrArg PMF.pure
      (bindingTraffic_drain timeouts leaks _ _ who
        (bindingTraffic_record (leaks := leaks) who same _))
  cases command with
  | advanceClock =>
      exact bindingTraffic_maintenance timeouts leaks left right who
          same .advanceClock (fun _ impossible => by cases impossible)
  | expire other =>
      exact bindingTraffic_maintenance timeouts leaks left right who
          same (.expire other) (fun _ impossible => by cases impossible)
  | executeSample other =>
      have publics : left.application.publicView = right.application.publicView :=
        congrArg (fun value => value.2.2.2.2.2) same
      have cuts := cut_eq_of_publicView_eq publics
      by_cases otherReady : left.application.config.cut.Ready other
      · have rightReady : right.application.config.cut.Ready other := by
          rw [← cuts]
          exact otherReady
        cases node : nodeView graph other with
        | sample payload law outputEq codeEq =>
            exact bindingTraffic_sample timeouts leaks left right who
              same other otherReady rightReady payload law outputEq codeEq node
        | bind owner payload outputEq codeEq =>
            apply pureCase
            · apply environmentStep_executeSample_of_nonsample _ _ _ otherReady
              intro payload law outputEq codeEq viewEq
              rw [node] at viewEq
              cases viewEq
            · apply environmentStep_executeSample_of_nonsample _ _ _ rightReady
              intro payload law outputEq codeEq viewEq
              rw [node] at viewEq
              cases viewEq
        | resolve owner payload binding checks outputEq codeEq =>
            apply pureCase
            · apply environmentStep_executeSample_of_nonsample _ _ _ otherReady
              intro payload law outputEq codeEq viewEq
              rw [node] at viewEq
              cases viewEq
            · apply environmentStep_executeSample_of_nonsample _ _ _ rightReady
              intro payload law outputEq codeEq viewEq
              rw [node] at viewEq
              cases viewEq
      · have rightNot : ¬ right.application.config.cut.Ready other := by
          rw [← cuts]
          exact otherReady
        exact pureCase (environmentStep_executeSample_of_not_ready _ _ _ otherReady)
          (environmentStep_executeSample_of_not_ready _ _ _ rightNot)

/-- **What a player sees of one round.** Two executions look the same to `who`, who plays the same
policy in both. If the answers of the other players look the same to `who`, and an included packet
has the same effect for `who`, then so does the round. -/
theorem round_traffic_congr_of_answers (scheduler : (app).Scheduler)
    (leftPlayers rightPlayers : Player → (app).Policy) (who : Player)
    (shared : leftPlayers who = rightPlayers who) {left right : (app).Execution}
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right)
    (answers : ∀ actor, actor ≠ who → (.activate actor : (app).Command) ∈
        (scheduler right.environmentRecall (right.observeEnvironment app)).support →
      ∀ sample ∈ ((app).observePending actor (right.observationContext _)).support,
        let leftActive := left.sampledActivation app actor sample
        let rightActive := right.sampledActivation app actor sample
        bindingTraffic timeouts leaks who leftActive =
            bindingTraffic timeouts leaks who rightActive →
          ((leftPlayers actor (leftActive.logs actor) (leftActive.observe app actor)).map
              (leftActive.respond app actor)).map (bindingTraffic timeouts leaks who) =
            ((rightPlayers actor (rightActive.logs actor) (rightActive.observe app actor)).map
              (rightActive.respond app actor)).map (bindingTraffic timeouts leaks who))
    (handled : ∀ id message, left.network.lookup id = some message →
      (handle timeouts left.application ⟨message.id, message.payload.call⟩).map
          (fun state => state.playerView who) =
        (handle timeouts right.application ⟨message.id, message.payload.call⟩).map
          (fun state => state.playerView who)) :
    ((app).round scheduler leftPlayers left).map (bindingTraffic timeouts leaks who) =
      ((app).round scheduler rightPlayers right).map (bindingTraffic timeouts leaks who) := by
  have environments : left.environmentRecall = right.environmentRecall :=
    congrArg (fun value => value.2.2.1) same
  have observed := observeEnvironment_eq_of_bindingTraffic who same
  refine (app).round_map_congr scheduler _ _ left right _ environments observed ?_ ?_
  · intro actor selected sample sampled
    let leftActive := left.sampledActivation app actor sample
    let rightActive := right.sampledActivation app actor sample
    have activated : bindingTraffic timeouts leaks who leftActive =
        bindingTraffic timeouts leaks who rightActive :=
      bindingTraffic_activation timeouts leaks left right who actor same sample
    by_cases isWho : actor = who
    · subst actor
      have recalled : leftActive.logs who = rightActive.logs who :=
        congrArg (fun value => value.2.2.2.1) activated
      change ((leftPlayers who (leftActive.logs who) (leftActive.observe app who)).map
          (leftActive.respond app who)).map _ =
        ((rightPlayers who (rightActive.logs who) (rightActive.observe app who)).map
          (rightActive.respond app who)).map _
      rw [shared, recalled, observe_eq_of_bindingTraffic who activated, PMF.map_comp, PMF.map_comp]
      exact map_congr_on_support _ fun response _ =>
        bindingTraffic_owner_response timeouts leaks leftActive rightActive who activated response
    · exact answers actor isWho selected sample sampled activated
  · intro command selected inactive
    cases command with
    | activate actor => cases inactive
    | «include» id =>
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
        rw [environments, observed]
        exact congrArg PMF.pure (bindingTraffic_with_environmentRecall who
          (include_bindingTraffic_of_handled same id (handled id)) _)
    | application command => exact application_environmentStep_traffic_congr same command
    | wait =>
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
        exact congrArg PMF.pure (bindingTraffic_record (leaks := leaks) who same .wait)

/-- The other players are silent, and none of their events is ready. Then what `who` sees of the
round depends only on what `who` has seen before. -/
theorem silentRound_traffic_congr (scheduler : (app).Scheduler) (players : Player → (app).Policy)
    (who : Player) (silent : ∀ actor, actor ≠ who → players actor = (app).silentPolicy)
    {left right : (app).Execution}
    (own : ∀ event, left.application.config.cut.Ready event →
      graph.actor? event = none ∨ graph.actor? event = some who)
    (same : bindingTraffic timeouts leaks who left = bindingTraffic timeouts leaks who right) :
    ((app).round scheduler players left).map (bindingTraffic timeouts leaks who) =
      ((app).round scheduler players right).map (bindingTraffic timeouts leaks who) := by
  have cuts : left.application.config.cut = right.application.config.cut :=
    cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) same)
  refine round_traffic_congr_of_answers scheduler players players who rfl same ?_ ?_
  · intro actor other _ sample _ leftActive rightActive activated
    simp only [silent actor other, ReactiveApplication.silentPolicy_apply, PMF.pure_map]
    exact congrArg PMF.pure
      (bindingTraffic_silent timeouts leaks _ _ who actor activated ⟨none⟩ rfl)
  · intro id message _
    by_cases sender : message.sender = who
    · exact handle_playerView_congr_of_sender timeouts left.application right.application who
        ⟨message.id, message.payload.call⟩ (congrArg (fun value => value.2.2.2.2.1) same) sender
    · rw [handle_foreign_sender_none left.application own
          ⟨message.id, message.payload.call⟩ sender,
        handle_foreign_sender_none right.application (cuts ▸ own)
          ⟨message.id, message.payload.call⟩ sender]

end Vegas
