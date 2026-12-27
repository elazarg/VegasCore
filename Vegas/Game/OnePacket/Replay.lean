module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Debts
public import Vegas.Game.Replay.Choice

@[expose] public section

/-! # Histories without a debt have a replay

If nobody owes a failure at the decoded point of a ledger history, then every completed event was
a step of the abstract game, so the history has a replay
(`Vegas.exists_abstractHistory_of_debtFree`). In particular, a ledger boundary that decodes to a
regular point stands for a history of the abstract game
(`Vegas.abstractReached_of_reachedBoundary`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Extension

/-- A source state decoded at a rank inside the program is not terminal. -/
theorem decodeSourcePrefix?_not_terminal {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} : ∀ (count : Nat)
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (refs : ContextRefs layout Γ) (registry : Registry Γ) (revelations : Revelations Γ)
    (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
    (store : EventGraph.Store layout) (history : History Player L)
    (disqualifications : Disqualifications Player) (state : ProtocolState program),
    decodeSourcePrefix? program refs registry revelations outputs count store history
      disqualifications =
      some state →
    count < eventCount program → ¬ ProtocolState.terminal program state
  | 0, _, _, program, refs, registry, revelations, outputs, store, history, disqualifications,
    state,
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
  | count + 1, _, _, program, refs, registry, revelations, outputs, store, history,
    disqualifications, state,
      decoded, inside => by
      cases program with
      | ret _ => cases decoded
      | sample _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact decodeSourcePrefix?_not_terminal count next _ _ _ _ store history disqualifications
            rest
            restDecoded (by simpa [eventCount] using inside)
      | commit _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact decodeSourcePrefix?_not_terminal count next _ _ _ _ store history disqualifications
            rest
            restDecoded (by simpa [eventCount] using inside)
      | reveal _ _ _ _ _ _ next =>
          obtain ⟨rest, restDecoded, rfl⟩ := Option.map_eq_some_iff.mp decoded
          exact decodeSourcePrefix?_not_terminal count next _ _ _ _ store history disqualifications
            rest
            restDecoded (by simpa [eventCount] using inside)

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}

/-- At a ledger configuration with a ready event, the decoded point is the
whole-program decoding at the rank of the ready event. -/
theorem decodedPoint_decode {config : setup.programOrderGraph.Config} {event :
  setup.programOrderGraph.EventId}
    (ready : config.cut.Ready event) {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point) :
    decodeSourcePrefix? setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) []
      (Revelations.initial setup.context) (outputRef setup.program) event.val config.store
      (decodeHistory setup.program config.history) config.disqualifications = some point := by
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    have atEvent : config.cut.IsPrefix event.val :=
      ⟨event.isLt.le, fun query =>
        setup.programOrderGraph.sequentialize_mem_completed_iff_lt_of_ready _ ready⟩
    have rank := atEvent.unique ordered.choose_spec
    rw [rank]
    exact decoded
  · cases decoded

/-- **A decoded point with a ready event is not terminal.** -/
theorem decodedPoint_not_terminal {config : setup.programOrderGraph.Config}
    {event : setup.programOrderGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    ¬ ProtocolState.terminal setup.program point :=
  decodeSourcePrefix?_not_terminal event.val setup.program _ _ _ _ _ _ _ point
    (decodedPoint_decode ready decoded) event.isLt

/-- **A completion is a legal step of the abstract game** when the decoded action is one
that the abstract game offers the actor of the event. At a chance event the acting joint gives
nothing to anybody. -/
theorem abstractLegal_of_completion {history : setup.abstractProtocol.History}
    {config : setup.programOrderGraph.Config} {event : setup.programOrderGraph.EventId}
    (ready : config.cut.Ready event) {point : ProtocolState setup.program}
    (decoded : decodedPoint setup config = some point) (current : history.state = some point)
    {choice : Option (OwnAction Player L)}
    (abstract : ∀ actor, setup.programOrderGraph.actor? event = some actor → ∃ action,
      choice = some action ∧ action ∈ ProtocolView.offered false actor setup.program
        (ProtocolState.observe actor setup.program point)) :
    setup.abstractProtocol.Legal history.state (actingJoint setup history.state choice) := by
  rw [current]
  refine setup.abstractProtocol.legal_of_legalOption
    (decodedPoint_not_terminal ready decoded) fun player => ?_
  change LegalOption setup.abstractProtocol (some point) player
    (if ProtocolView.actor player setup.program
      (ProtocolState.observe player setup.program point) = some player then choice else none)
  by_cases acts : ProtocolView.actor player setup.program
      (ProtocolState.observe player setup.program point) = some player
  · rw [ite_eq_left acts]
    have filtered := (decodedPoint_actor player ready decoded).symm.trans acts
    have owner := (Option.filter_eq_some_iff.mp filtered).1
    obtain ⟨action, rfl, offered⟩ := abstract player owner
    exact ⟨acts, offered⟩
  · rw [ite_eq_right acts]
    exact acts

variable [Fintype Player]
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

omit [Fintype Player] in
/-- A legal step of the abstract game leads to a history that ends in the state reached. -/
theorem exists_history_of_step {history : setup.abstractProtocol.History}
    {joint : Player → Option (OwnAction Player L)}
    (legal : setup.abstractProtocol.Legal history.state joint) {target : setup.ProtocolState}
    (reached : target ∈ (setup.abstractProtocol.step history.state ⟨joint, legal⟩).support) :
    ∃ next : setup.abstractProtocol.History, next.state = target :=
  ⟨history.extend legal reached, rfl⟩

omit [Fintype Player] in
/-- The ledger initial draw admits the same step in the source replay. -/
theorem exists_history_initial
    (horizon : Nat) (builder : (application setup deadlines leaks).Builder)
    (control : (application setup deadlines leaks).Control)
    (joint : Player → Option (application setup deadlines leaks).Action)
    (realized : some control ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup) horizon builder none joint).support) :
    ∃ history : setup.abstractProtocol.History,
      history.state = decodedPoint setup control.execution.application.config := by
  change some control ∈ ((initialDistribution setup).map fun state => some
    (⟨horizon, none, ReactiveApplication.Execution.initial (application setup deadlines leaks)
      state⟩ : (application setup deadlines leaks).Control)).support at realized
  obtain ⟨state, supported, same⟩ := PMF.support_map .. ▸ realized
  cases Option.some.inj same
  obtain ⟨initial, initialSupported, rfl⟩ := mem_ledgerInitialDistribution.mp supported
  refine exists_history_of_step (history := setup.abstractProtocol.initHistory)
    (setup.abstractProtocol.noop_isLegal (fun impossible => impossible)
      fun _ impossible => impossible) ?_
  change decodedPoint setup (Ledger.State.initial
    (graph := setup.programOrderGraph) (setup.eventInputs initial)).config ∈ _
  rw [decodedPoint_initial]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨initial, initialSupported, rfl⟩

/-- A clear ledger transition extends the replay if each completed
action is available at its decoded source point. -/
theorem exists_history_of_legalCompletion
    {before after : (application setup deadlines leaks).Control}
    (prior : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some before))
    (joint : Player → Option (application setup deadlines leaks).Action)
    (realized : some after ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup) horizon builder (some before) joint).support)
    (clear : after.execution.application.config.disqualified = ∅)
    (history : setup.abstractProtocol.History)
    (current : history.state = decodedPoint setup before.execution.application.config)
    (available : before.actor = none →
      ∀ (event : setup.programOrderGraph.EventId)
        (ready : before.execution.application.config.cut.Ready event)
        (action : setup.programOrderGraph.Action event),
        after.execution.application.config ∈
          (before.execution.application.config.step event ready action).support →
        ∀ point next, decodedPoint setup before.execution.application.config = some point →
          decodedPoint setup after.execution.application.config = some next →
          next ∈ (ProtocolState.step setup.program point
            (fun _ => decodeEventAction setup.program event action)).support →
          ∀ actor, setup.programOrderGraph.actor? event = some actor →
            ∃ own, decodeEventAction setup.program event action = some own ∧
              own ∈ ProtocolView.offered false actor setup.program
                (ProtocolState.observe actor setup.program point)) :
    ∃ next : setup.abstractProtocol.History,
      next.state = decodedPoint setup after.execution.application.config := by
  cases acting : before.actor with
  | some actor =>
      rw [transition_respond (deadlines := deadlines) before acting joint, PMF.mem_support_pure_iff]
        at realized
      cases Option.some.inj realized
      exact ⟨history, current.trans (congrArg (decodedPoint setup)
        ((reactive_respond_application deadlines leaks before.execution
          actor ((joint actor).getD ⟨none⟩)).1).symm)⟩
  | none =>
      rcases reactive_protocol_config_eq_or_step_of_clear deadlines leaks
          (initialDistribution setup) horizon builder before after joint realized clear with
        same | ⟨event, ready, action, member⟩
      · exact ⟨history, current.trans (congrArg (decodedPoint setup) same.symm)⟩
      · obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (deadlines := deadlines)
          (failureProfile setup.program) (bounds.onePacketMenu deadlines leaks) horizon builder
          prior before rfl
        obtain ⟨point, next, decoded, decodedNext, reached⟩ :=
          decodedPoint_step residual event ready action _ member
        have currentPoint := current.trans decoded
        have legal := abstractLegal_of_completion ready decoded currentPoint
          (available acting event ready action member point next decoded decodedNext reached)
        have supported : decodedPoint setup after.execution.application.config ∈
            (setup.abstractProtocol.step history.state ⟨_, legal⟩).support := by
          change _ ∈ (setup.protocolStep history.state (actingJoint setup history.state
            (decodeEventAction setup.program event action))).support
          rw [currentPoint, protocolStep_actingJoint, decodedNext]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩
        exact exists_history_of_step legal supported

end Extension

section Start

variable [Fintype Player] (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
  (bounds : MessageBounds setup.programOrderGraph) (horizon : Nat)
  (builder : (application setup deadlines leaks).Builder)

variable {setup deadlines leaks bounds horizon builder}

/-- A history of the one-packet game never returns to the state before
initialization. -/
theorem trace_eq_start_of_none :
    ∀ (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace none),
      trace = .start
  | .start => rfl
  | .extend (source := before) _ joint _ realized => by
      exfalso
      change none ∈ ((application setup deadlines leaks).transition
        (initialDistribution setup) horizon
        builder
        before joint).support at realized
      cases before with
      | none =>
          obtain ⟨_, _, impossible⟩ := PMF.support_map .. ▸ realized
          cases impossible
      | some control =>
          cases acting : control.actor with
          | none =>
              obtain ⟨_, impossible, _⟩ := transition_environment (deadlines := deadlines) control
                acting joint realized
              cases impossible
          | some actor =>
              rw [transition_respond (deadlines := deadlines) control acting joint,
                PMF.mem_support_pure_iff] at realized
              cases realized

end Start

end Vegas

namespace Vegas.SourceProgram.ProtocolState

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- **A debt-free completion is a step of the abstract game.** At a point of the abstract game
decoded after `count` events, stepping with the decoded action of the event of
index `count`, owned by `actor`, to a point at which `actor` owes no failure
means the decoded action is one that the abstract game offers `actor`. -/
theorem offered_of_decode_not_owes {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} {Γ : SourceCtx Player L}
    {openNames : Finset VarId} (program : SourceProgram Player L Γ openNames) :
    ∀ (count : Nat) (refs : ContextRefs layout Γ)
      (registry : Registry Γ) (revelations : Revelations Γ)
      (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
      (store : EventGraph.Store layout) (history : History Player L)
      (disqualifications : Disqualifications Player) (state : ProtocolState program)
      (bound : count < eventCount program) (actor : Player)
      (action : EventGraph.EventField.Action (outputLayout program ⟨count, bound⟩))
      (target : ProtocolState program),
      decodeSourcePrefix? program refs registry revelations outputs count store history
        disqualifications =
          some state →
      Regular program state →
      eventOwner? program ⟨count, bound⟩ = some actor →
      target ∈ (step program state
        (fun _ => decodeEventAction program ⟨count, bound⟩ action)).support →
      ¬ OwesFailure actor program target →
      ∃ act, decodeEventAction program ⟨count, bound⟩ action = some act ∧
        act ∈ ProtocolView.offered false actor program (observe actor program state) := by
  intro count refs registry revelations outputs store history disqualifications state bound actor
    action
    target decoded abstract owned reached notOwes
  have before := regularFor_of_regular actor program state abstract
  have after := (regularFor_step actor program state _ target before reached).resolve_right notOwes
  exact offered_of_decode_regularFor program count refs registry revelations outputs store history
    disqualifications state bound actor action target decoded before owned reached after

end Vegas.SourceProgram.ProtocolState

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Filter
  Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section DebtFree

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

variable [Fintype Player] {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **Debt-freedom reaches back along ledger transitions.** If nobody owes a
failure at the decoded point after a ledger transition of the one-packet game,
nobody owes one at the decoded point before it. -/
theorem debtFree_of_transition {before after : (application setup deadlines leaks).Control}
    (prior : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some before))
    (joint : Player → Option (application setup deadlines leaks).Action)
    (realized : some after ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup)
      horizon
      builder (some before) joint).support)
    (free : ∀ point, decodedPoint setup after.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point) :
    ∀ point, decodedPoint setup before.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point := by
  intro point decoded player
  exact notOwes_of_transition prior joint realized (fun found read => free found read player)
    point decoded

/-- **The replay in the abstract game exists along debt-free histories.** For a
well-formed setup, along a ledger history of the one-packet game whose decoded
point leaves nobody owing a failure, the replay exists. -/
theorem exists_abstractHistory_of_debtFree (wellFormed : setup.WellFormed) : ∀ {state}
    (_ : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace state)
    (control : (application setup deadlines leaks).Control), state = some control →
    (∀ point, decodedPoint setup control.execution.application.config = some point →
      ∀ player, ¬ ProtocolState.OwesFailure player setup.program point) →
      ∃ history : setup.abstractProtocol.History,
        history.state = ledgerDecodedState setup deadlines leaks state
  | _, .start, _, current, _ => by cases current
  | _, .extend (source := before) (target := after) prior joint legal realized, control,
      current, free => by
      have recursive := fun next same freeNext =>
        exists_abstractHistory_of_debtFree wellFormed prior next same freeNext
      subst current
      have realizedRaw : some control ∈ ((application setup deadlines leaks).transition
        (initialDistribution
        setup)
          horizon builder before joint).support := realized
      cases before with
      | none =>
          obtain rfl := trace_eq_start_of_none (deadlines := deadlines) prior
          exact exists_history_initial horizon builder control joint realizedRaw
      | some current =>
          have freeCurrent := debtFree_of_transition (deadlines := deadlines) prior joint
            realizedRaw free
          obtain ⟨afterRank, ⟨afterResidual⟩, afterHolds⟩ :=
            decodedState_regular_or_owes (deadlines := deadlines) wellFormed
              (failureProfile setup.program) (bounds.onePacketMenu deadlines leaks)
              horizon builder (prior.extend joint legal realized) control rfl
          have regularAfter : ProtocolState.Regular setup.program
              (afterResidual.point.lift (ProtocolState.entry afterResidual.program
                afterResidual.source)) := by
            rcases afterHolds _ afterResidual.decode with regular | ⟨player, owed⟩
            · exact regular
            · exact (free _ (decodedPoint_eq afterResidual) player owed).elim
          have clear := disqualified_eq_empty_of_decodedRegular
            (decodedPoint_eq afterResidual) regularAfter
          obtain ⟨previous, previousState⟩ := recursive current rfl freeCurrent
          apply exists_history_of_legalCompletion prior joint realizedRaw clear previous
            previousState
          intro _acting event ready action _member point target decodedCurrent decodedNext
            reachedPoint actor acts
          obtain ⟨_, ⟨residual⟩, holds⟩ := decodedState_regular_or_owes
            (deadlines := deadlines) wellFormed (failureProfile setup.program)
            (bounds.onePacketMenu deadlines leaks) horizon builder prior current rfl
          have regularPoint : ProtocolState.Regular setup.program point := by
            have samePoint := Option.some.inj ((decodedPoint_eq residual).symm.trans decodedCurrent)
            subst samePoint
            rcases holds _ residual.decode with regular | ⟨player, owes⟩
            · exact regular
            · exact (freeCurrent _ (decodedPoint_eq residual) player owes).elim
          exact ProtocolState.offered_of_decode_not_owes setup.program
            event.val _ _ _ _ _ _ _ point event.isLt actor action target
            (decodedPoint_decode ready decodedCurrent) regularPoint
            ((eventOwner?_eq_actor setup.program event).trans acts) reachedPoint
            (free target decodedNext actor)

end DebtFree

section Boundary

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "N" => onePacketModel setup deadlines leaks bounds
    (initialDistribution setup) horizon
  builder
local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu deadlines leaks) (initialDistribution setup) horizon builder

/-- An actually reached regular ledger boundary has an actual history of the abstract game. -/
theorem abstractReached_of_reachedBoundary
    (wellFormed : setup.WellFormed)
    (rank : Nat) (start : (E).History)
    (anchor : (application setup deadlines leaks).Execution)
    (state : start.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (regular : ProtocolState.Regular setup.program point) :
    AbstractReached setup point := by
  have actual : decodedPoint setup anchor.application.config = some point :=
    (decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded
  obtain ⟨history, replayed⟩ := exists_abstractHistory_of_debtFree (deadlines := deadlines)
    wellFormed start.trace _ state (by
      intro found foundDecoded player
      rw [actual, Option.some.injEq] at foundDecoded
      subst foundDecoded
      exact ProtocolState.Regular.not_owesFailure player setup.program point regular)
  rw [state] at replayed
  exact ⟨history, replayed.trans actual⟩

end Boundary

end Vegas
