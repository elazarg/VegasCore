module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Replay.Debts
public import Vegas.Game.SourcePrefixPublications

@[expose] public section

/-! # Histories without a debt have a replay

If nobody owes a failure at the decoded point of a native history, then every completed event was
an intended step, so the history has a replay (`Vegas.intendedHistory?_isSome_of_debtFree`). In
particular, a service boundary that decodes to an intended point stands for a history of the
intended game (`Vegas.intendedReached_of_reachedBoundary`).

At a forced decision with its own event ready, a player that owes nothing sees a decision of the
intended game (`Vegas.projectedDecision_of_debtFree`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Extension

/-- A source state decoded at a rank inside the program is not terminal. -/
theorem decodeSourcePrefix?_not_terminal {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (defaults : DefaultHistory Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history defaults =
      some state →
    count < eventCount program → ¬ ProtocolState.terminal program state
  | 0, _, _, program, refs, registry, revelations, outputs, store, history, defaults, state,
      decoded,
      inside => by
      cases program with
      | ret _ => simp [eventCount] at inside
      | sample _ _ _ next =>
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact id
      | commit _ _ _ _ next =>
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact id
      | reveal _ _ _ _ _ _ next =>
          obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact id
  | count + 1, _, _, program, refs, registry, revelations, outputs, store, history, defaults, state,
      decoded, inside => by
      cases program with
      | ret _ => cases decoded
      | sample _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact decodeSourcePrefix?_not_terminal count next _ _ _ _ store history defaults rest
            restDecoded (by simpa [eventCount] using inside)
      | commit _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact decodeSourcePrefix?_not_terminal count next _ _ _ _ store history defaults rest
            restDecoded (by simpa [eventCount] using inside)
      | reveal _ _ _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact decodeSourcePrefix?_not_terminal count next _ _ _ _ store history defaults rest
            restDecoded (by simpa [eventCount] using inside)

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}

/-- At a native configuration with a ready event, the decoded point is the
whole-program decoding at the rank of the ready event. -/
theorem decodedPoint_decode {config : setup.informationGraph.Config} {event :
  setup.informationGraph.EventId}
    (ready : config.cut.Ready event) {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point) :
    decodeSourcePrefix? setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) []
      (Revelations.initial setup.context) (outputRef setup.program) event.val config.store
      (decodeHistory setup.program config.history) config.defaults = some point := by
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    have atEvent : config.cut.IsPrefix event.val :=
      ⟨event.isLt.le, fun query =>
        setup.informationGraph.sequentialize_mem_completed_iff_lt_of_ready _ ready⟩
    have rank := atEvent.unique ordered.choose_spec
    rw [rank]
    exact decoded
  · cases decoded

/-- **A decoded point with a ready event is not terminal.** -/
theorem decodedPoint_not_terminal {config : setup.informationGraph.Config}
    {event : setup.informationGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    ¬ ProtocolState.terminal setup.program point :=
  decodeSourcePrefix?_not_terminal event.val setup.program _ _ _ _ _ _ _ point
    (decodedPoint_decode ready decoded) event.isLt

/-- **A completion is a legal intended step** when the decoded action is an
intended action of the event's actor. At a chance event the acting joint gives
nothing to anybody. -/
theorem intendedLegal_of_completion {history : setup.intendedProtocol.History}
    {config : setup.informationGraph.Config} {event : setup.informationGraph.EventId}
    (ready : config.cut.Ready event) {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point) (current : history.state = some point)
    {choice : Option (OwnAction Player L)}
    (intended : ∀ actor, setup.informationGraph.actor? event = some actor → ∃ action,
      choice = some action ∧ action ∈ ProtocolView.intendedAvailable actor setup.program
        (ProtocolState.observe actor setup.program point)) :
    setup.intendedProtocol.Legal history.state (actingJoint setup history.state choice) := by
  rw [current]
  refine setup.intendedProtocol.legal_of_legalOption
    (decodedPoint_not_terminal ready decoded) fun player => ?_
  change LegalOption setup.intendedProtocol (some point) player
    (if ProtocolView.actor player setup.program
      (ProtocolState.observe player setup.program point) = some player then choice else none)
  by_cases acts : ProtocolView.actor player setup.program
      (ProtocolState.observe player setup.program point) = some player
  · rw [ite_eq_left acts]
    have filtered := (decodedPoint_actor player ready decoded).symm.trans acts
    have owner := (Option.filter_eq_some_iff.mp filtered).1
    obtain ⟨action, rfl, offered⟩ := intended player owner
    exact ⟨acts, offered⟩
  · rw [ite_eq_right acts]
    exact acts

variable [Fintype Player]
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

omit [Fintype Player] in
theorem extendIntended?_isSome {history : setup.intendedProtocol.History}
    {choice : Option (OwnAction Player L)} {target : setup.ProtocolState}
    (legal : setup.intendedProtocol.Legal history.state (actingJoint setup history.state choice))
    (reached : target ∈ (setup.intendedProtocol.step history.state
      ⟨actingJoint setup history.state choice, legal⟩).support) :
    ∃ next, extendIntended? setup history choice target = some next := by
  unfold extendIntended?
  split
  · exact ⟨_, rfl⟩
  · contradiction

omit [Fintype Player] in
/-- The native initial draw admits the same step in the source replay. -/
theorem advanceIntended?_initial_isSome
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (control : (application setup timeouts leaks).Control)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (realized : some control ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup) horizon scheduler none joint).support) :
    ∃ history, advanceIntended? setup timeouts leaks setup.intendedProtocol.initHistory
      none (some control) = some history := by
  change some control ∈ ((initialDistribution setup).map fun state => some
    (⟨horizon, none, ReactiveApplication.Execution.initial (application setup timeouts leaks)
      state⟩ : (application setup timeouts leaks).Control)).support at realized
  obtain ⟨state, supported, same⟩ := PMF.support_map .. ▸ realized
  cases Option.some.inj same
  obtain ⟨initial, initialSupported, rfl⟩ := PMF.support_map .. ▸ supported
  have legal : setup.intendedProtocol.Legal setup.intendedProtocol.initHistory.state
      (actingJoint setup setup.intendedProtocol.initHistory.state none) :=
    setup.intendedProtocol.legal_of_legalOption (fun impossible => impossible)
      fun _ impossible => impossible
  have reached : decodedPoint setup (EventGraphRuntime.State.initial
      (graph := setup.informationGraph) (setup.eventInputs initial)).config ∈
      (setup.intendedProtocol.step setup.intendedProtocol.initHistory.state
        ⟨_, legal⟩).support := by
    rw [decodedPoint_initial]
    change _ ∈ (setup.initialDistribution.map fun value =>
      some (ProtocolState.entry setup.program (Config.initial value))).support
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨initial, initialSupported, rfl⟩
  exact extendIntended?_isSome legal reached

/-- A clear native transition extends the intended replay if each completed
action is available at its decoded source point. -/
theorem advanceIntended?_isSome_of_legalCompletion
    {before after : (application setup timeouts leaks).Control}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some before))
    (joint : Player → Option (application setup timeouts leaks).Action)
    (realized : some after ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup) horizon scheduler (some before) joint).support)
    (clear : after.execution.application.config.defaulted = ∅)
    (history : setup.intendedProtocol.History)
    (current : history.state = decodedPoint setup before.execution.application.config)
    (available : before.actor = none →
      ∀ (event : setup.informationGraph.EventId)
        (ready : before.execution.application.config.cut.Ready event)
        (action : setup.informationGraph.Action event),
        after.execution.application.config ∈
          (before.execution.application.config.step event ready action).support →
        ∀ point next, decodedPoint setup before.execution.application.config = some point →
          decodedPoint setup after.execution.application.config = some next →
          next ∈ (ProtocolState.step setup.program point
            (fun _ => decodeEventAction setup.program event action)).support →
          ∀ actor, setup.informationGraph.actor? event = some actor →
            ∃ own, decodeEventAction setup.program event action = some own ∧
              own ∈ ProtocolView.intendedAvailable actor setup.program
                (ProtocolState.observe actor setup.program point)) :
    ∃ next, advanceIntended? setup timeouts leaks history (some before) (some after) =
      some next := by
  have stutters (same : after.execution.application.config = before.execution.application.config) :
      advanceIntended? setup timeouts leaks history (some before) (some after) = some history := by
    simp only [advanceIntended?, same, List.drop_length]
  cases acting : before.actor with
  | some actor =>
      rw [transition_respond (timeouts := timeouts) before acting joint, PMF.mem_support_pure_iff]
        at realized
      cases Option.some.inj realized
      exact ⟨history, stutters (((reactive_respond_application timeouts) leaks before.execution
        actor ((joint actor).getD ⟨none⟩)).1)⟩
  | none =>
      rcases (reactive_protocol_config_eq_or_step_of_clear timeouts) leaks
          (initialDistribution setup) horizon scheduler before after joint realized clear with
        same | ⟨event, ready, action, member⟩
      · exact ⟨history, stutters same⟩
      · obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts)
          (failureProfile setup.program) (bounds.onePacketMenu timeouts leaks) horizon scheduler
          prior before rfl
        obtain ⟨point, next, decoded, decodedNext, reached⟩ :=
          decodedPoint_step residual event ready action _ member
        obtain ⟨value, _, recorded⟩ :=
          before.execution.application.config.step_completion event ready action _ member
        have decodedChoice :
            (before.execution.application.config.actualDecision event action).bind
                (decodeEventAction setup.program event) =
              decodeEventAction setup.program event action := by
          cases owned : setup.informationGraph.actor? event with
          | none =>
              have noChoice := decodeEventAction_owner setup.program event action
              rw [eventOwner?_eq_actor] at noChoice
              change (decodeEventAction setup.program event action).map sourceActionOwner =
                setup.informationGraph.actor? event at noChoice
              rw [owned] at noChoice
              have silent := Option.map_eq_none_iff.mp noChoice
              change (setup.informationGraph.nodes event).actor = none at owned
              simp only [EventGraph.Config.actualDecision, EventGraph.EventCode.actualDecision,
                owned, Option.bind_none, silent]
          | some actor =>
              have active : actor ∉ before.execution.application.config.defaulted := by
                intro excluded
                have later := (reactive_protocol_defaulted_mono timeouts) leaks
                  (initialDistribution setup) horizon scheduler before after joint realized excluded
                rw [clear] at later
                exact Finset.notMem_empty actor later
              rw [before.execution.application.config.actualDecision_of_active event actor
                owned active action, Option.bind_some]
        have currentPoint := current.trans decoded
        have legal := intendedLegal_of_completion ready decoded currentPoint
          (available acting event ready action member point next decoded decodedNext reached)
        have supported : decodedPoint setup after.execution.application.config ∈
            (setup.intendedProtocol.step history.state ⟨_, legal⟩).support := by
          change _ ∈ (setup.protocolStep history.state (actingJoint setup history.state
            (decodeEventAction setup.program event action))).support
          rw [currentPoint, protocolStep_actingJoint, decodedNext]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩
        simp only [advanceIntended?, recorded, List.drop_left]
        change ∃ next, extendIntended? setup history
          ((before.execution.application.config.actualDecision event action).bind
            (decodeEventAction setup.program event))
          (decodedPoint setup after.execution.application.config) = some next
        rw [decodedChoice]
        exact extendIntended?_isSome legal supported

end Extension

section Start

variable [Fintype Player] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

variable {setup timeouts leaks bounds horizon scheduler}

/-- A history of the one-packet game never returns to the state before
initialization. -/
theorem trace_eq_start_of_none :
    ∀ (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace none),
      trace = .start
  | .start => rfl
  | .extend (source := before) _ joint _ realized => by
      exfalso
      change none ∈ ((application setup timeouts leaks).transition
        (initialDistribution setup) horizon
        scheduler
        before joint).support at realized
      cases before with
      | none =>
          obtain ⟨_, _, impossible⟩ := PMF.support_map .. ▸ realized
          cases impossible
      | some control =>
          cases acting : control.actor with
          | none =>
              obtain ⟨_, impossible, _⟩ := transition_environment (timeouts := timeouts) control
                acting joint realized
              cases impossible
          | some actor =>
              rw [transition_respond (timeouts := timeouts) control acting joint,
                PMF.mem_support_pure_iff] at realized
              cases realized

end Start

end Vegas

namespace Vegas.SourceProgram.ProtocolState

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- **A debt-free completion is intended.** At a point of the intended game
decoded after `count` events, stepping with the decoded action of the event of
index `count`, owned by `actor`, to a point at which `actor` owes no failure
means the decoded action is an intended action of `actor`. -/
theorem intendedAvailable_of_decode_not_owes {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} {Γ : SourceCtx Player L}
    {openNames : Finset VarId} (program : SourceProgram Player L Γ openNames) :
    ∀ (count : Nat) (refs : ContextRefs layout Γ)
      (registry : Registry Γ) (revelations : Revelations Γ)
      (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
      (store : EventGraph.Store layout) (history : History Player L)
      (defaults : DefaultHistory Player) (state : ProtocolState program)
      (bound : count < eventCount program) (actor : Player)
      (action : EventGraph.EventField.Action (outputLayout program ⟨count, bound⟩))
      (target : ProtocolState program),
      decodeSourcePrefix? program refs registry revelations outputs count store history defaults =
          some state →
      Intended program state →
      eventOwner? program ⟨count, bound⟩ = some actor →
      target ∈ (step program state
        (fun _ => decodeEventAction program ⟨count, bound⟩ action)).support →
      ¬ OwesFailure actor program target →
      ∃ act, decodeEventAction program ⟨count, bound⟩ action = some act ∧
        act ∈ ProtocolView.intendedAvailable actor program (observe actor program state) := by
  intro count refs registry revelations outputs store history defaults state bound actor action
    target decoded intended owned reached notOwes
  have before := intendedFor_of_intended actor program state intended
  have after := (intendedFor_step actor program state _ target before reached).resolve_right notOwes
  exact intendedAvailable_of_decode_intendedFor program count refs registry revelations outputs
    store history defaults state bound actor action target decoded before owned reached after

end Vegas.SourceProgram.ProtocolState

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Filter
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section DebtFree

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **Debt-freedom reaches back along native transitions.** If nobody owes a
failure at the decoded point after a native transition of the one-packet game,
nobody owes one at the decoded point before it. -/
theorem debtFree_of_transition {before after : (application setup timeouts leaks).Control}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some before))
    (joint : Player → Option (application setup timeouts leaks).Action)
    (realized : some after ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup)
      horizon
      scheduler (some before) joint).support)
    (free : ∀ point, decodedPoint setup after.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point) :
    ∀ point, decodedPoint setup before.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point := by
  intro point decoded player
  exact notOwes_of_transition prior joint realized (fun found read => free found read player)
    point decoded

/-- **The intended replay exists along debt-free histories.** For a
well-formed setup, along a native history of the one-packet game whose decoded
point leaves nobody owing a failure, the intended replay exists. -/
theorem intendedHistory?_isSome_of_debtFree (wellFormed : setup.WellFormed) : ∀ {state}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state)
    (control : (application setup timeouts leaks).Control), state = some control →
    (∀ point, decodedPoint setup control.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point) →
      ∃ history, intendedHistory? setup timeouts leaks bounds horizon scheduler trace = some history
  | _, .start, _, current, _ => by cases current
  | _, .extend (source := before) (target := after) prior joint legal realized, control,
      current, free => by
      have recursive := fun next same freeNext =>
        intendedHistory?_isSome_of_debtFree wellFormed prior next same freeNext
      subst current
      have realizedRaw : some control ∈ ((application setup timeouts leaks).transition
        (initialDistribution
        setup)
          horizon scheduler before joint).support := realized
      cases before with
      | none =>
          obtain rfl := trace_eq_start_of_none (timeouts := timeouts) prior
          exact advanceIntended?_initial_isSome horizon scheduler control joint realizedRaw
      | some current =>
          have freeCurrent := debtFree_of_transition (timeouts := timeouts) prior joint realizedRaw
            free
          obtain ⟨afterRank, ⟨afterResidual⟩, afterHolds⟩ :=
            decodedState_intended_or_owes (timeouts := timeouts) wellFormed
              (failureProfile setup.program) (bounds.onePacketMenu timeouts leaks)
              horizon scheduler (prior.extend joint legal realized) control rfl
          have intendedAfter : ProtocolState.Intended setup.program
              (afterResidual.lift (ProtocolState.entry afterResidual.program
                afterResidual.source)) := by
            rcases afterHolds _ afterResidual.decode with intended | ⟨player, owed⟩
            · exact intended
            · exact (free _ (decodedPoint_eq afterResidual) player owed).elim
          have clear := defaulted_eq_empty_of_decodedIntended
            (decodedPoint_eq afterResidual) intendedAfter
          obtain ⟨previous, previousReplay⟩ :=
            recursive current rfl freeCurrent
          change ∃ history, (intendedHistory? setup timeouts leaks bounds horizon scheduler
            prior).bind
            (fun history => advanceIntended? setup timeouts leaks history (some current) (some
              control)) =
              some history
          rw [previousReplay, Option.bind_some]
          have previousState := intendedHistory?_state (timeouts := timeouts) prior previousReplay
          apply advanceIntended?_isSome_of_legalCompletion prior joint realizedRaw clear previous
            previousState
          intro _acting event ready action _member point target decodedCurrent decodedNext
            reachedPoint actor acts
          obtain ⟨_, ⟨residual⟩, holds⟩ := decodedState_intended_or_owes
            (timeouts := timeouts) wellFormed (failureProfile setup.program)
            (bounds.onePacketMenu timeouts leaks) horizon scheduler prior current rfl
          have intendedPoint : ProtocolState.Intended setup.program point := by
            have samePoint := Option.some.inj ((decodedPoint_eq residual).symm.trans decodedCurrent)
            subst samePoint
            rcases holds _ residual.decode with intended | ⟨player, owes⟩
            · exact intended
            · exact (freeCurrent _ (decodedPoint_eq residual) player owes).elim
          exact ProtocolState.intendedAvailable_of_decode_not_owes setup.program
            event.val _ _ _ _ _ _ _ point event.isLt actor action target
            (decodedPoint_decode ready decodedCurrent) intendedPoint
            ((eventOwner?_eq_actor setup.program event).trans acts) reachedPoint
            (free target decodedNext actor)

/-- **The projected view of a debt-free forced history is an intended
decision.** For a well-formed setup, at a decision input of `who` whose view
shows `who`'s own ready event, a history in a forced state of `who` at whose
decoded point `who` owes no failure makes the projected view a decision site
of the intended game. -/
theorem projectedDecision_of_debtFree (wellFormed : setup.WellFormed) {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (native : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      (some (past, view)))
    {event : setup.informationGraph.EventId} (turn : view.application.publicView.ownTurn? who =
      some event)
    (forced : ForcedState setup timeouts leaks who native.1.state)
    (notOwed : ∀ point, nativeDecodedState setup timeouts leaks native.1.state = some point →
      ¬ ProtocolState.OwesFailure who setup.program point) :
    setup.intendedModel.IsDecisionInfo who (projectView setup timeouts leaks who (some (past,
      view))) := by
  obtain ⟨control, stateEq, viewEq⟩ := control_of_infoOf (timeouts := timeouts) native.1 native.2
  rw [stateEq] at forced notOwed
  obtain ⟨point, decoded, forcedPoint⟩ := (forcedState_iff_decodedPoint (timeouts := timeouts)
    control).mp forced
  have free : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point := by
    intro found found_decoded player
    rw [decoded, Option.some.injEq] at found_decoded
    subst found_decoded
    by_cases same : player = who
    · subst same
      exact notOwed point decoded
    · exact (forcedPoint.2 player same).2
  obtain ⟨history, replayed⟩ := intendedHistory?_isSome_of_debtFree (timeouts := timeouts)
    wellFormed native.1.trace
    control stateEq free
  have historyState : history.state = some point :=
    (intendedHistory?_state (timeouts := timeouts) native.1.trace replayed).trans (by
      rw [stateEq]
      exact decoded)
  have seen := intendedHistory?_infoOf (timeouts := timeouts) native.1 native.2 replayed
  subst viewEq
  obtain ⟨publicReady, owned⟩ := PublicView.ownTurn?_spec _ who event turn
  have ready : control.execution.application.config.cut.Ready event :=
    (State.publicView_eventReady _ event).mp publicReady
  have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
    horizon scheduler native.1.trace
  have atControl : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) := stateEq ▸ rawTrace
  have facts := legalFacts setup leaks horizon scheduler control atControl
  have active := control.execution.application.active_of_ready_owned facts.quiescent ready owned
  have acting : ProtocolView.actor who setup.program
      (ProtocolState.observe who setup.program point) = some who := by
    rw [decodedPoint_actor who ready decoded, owned]
    simp [active]
  obtain ⟨joint, offered⟩ := ProtocolState.intendedProgress setup.program point
  have own := offered who
  cases chosen : joint who with
  | none =>
      rw [chosen] at own
      exact (own acting).elim
  | some action =>
      rw [chosen] at own
      refine ⟨⟨history, seen⟩, ?_, action, ?_⟩
      · change ¬ Option.elim history.state False (ProtocolState.terminal setup.program)
        rw [historyState]
        exact decodedPoint_not_terminal ready decoded
      · rw [← seen]
        change some action ∈ setup.intendedMenu who
          (setup.intendedModel.infoOf who history.trace)
        rw [setup.intended_info, historyState]
        exact own

end DebtFree

section Boundary

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler
local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu timeouts leaks) (initialDistribution setup) horizon scheduler

/-- An actually reached intended native boundary has an actual intended source history. -/
theorem intendedReached_of_reachedBoundary
    (wellFormed : setup.WellFormed)
    (rank : Nat) (start : (E).History)
    (anchor : (application setup timeouts leaks).Execution)
    (state : start.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (intended : ProtocolState.Intended setup.program point) :
    IntendedReached setup point := by
  have actual : decodedPoint setup anchor.application.config = some point :=
    (decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded
  obtain ⟨history, replayed⟩ := intendedHistory?_isSome_of_debtFree (timeouts := timeouts)
    wellFormed start.trace _ state (by
      intro found foundDecoded player
      rw [actual, Option.some.injEq] at foundDecoded
      subst foundDecoded
      exact ProtocolState.Intended.not_owesFailure player setup.program point intended)
  refine ⟨history, ?_⟩
  have last := intendedHistory?_state (timeouts := timeouts) start.trace replayed
  rw [state] at last
  exact last.trans actual

end Boundary

end Vegas
