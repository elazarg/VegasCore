module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.OwnSubmissions
public import Vegas.Game.SourceServiceFacts
public import Vegas.Game.OnePacket.Choice.FirstActivation
public import Vegas.Game.OnePacket.Choice.PrescribedSupport
public import Vegas.Game.SourceServiceCompletion
public import Vegas.Game.RevealServiceCalendarState
public import Vegas.Pending.ReactiveOwnerActivationRecall
public import GameTheoryExtensions.Analysis.Protocol.StoppedHistoryInvariant

@[expose] public section

/-! # Waiting for the first owner callback under counted native service -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable [Fintype Player]
  {bounds : MessageBounds setup.informationGraph}
  {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
  {delay bound : setup.informationGraph.EventId → Nat}
  (opportunity : ∀ control : (application setup timeouts leaks).Control,
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
    control.execution.application.config.defaulted = ∅ →
    OpportunityAt timeouts leaks control.execution delay)
  (timely : (AsyncTimely timeouts) delay bound)

local notation "Menu" => bounds.onePacketMenu timeouts leaks

include opportunity timely in
/-- Before the owner's first ready callback, a scheduler command cannot complete
its event. A pending authentic packet would record an earlier ready callback;
a due expiry would require one under pointwise opportunity.
The application therefore keeps both its source configuration and public clarity. -/
theorem counted_waiting_environment
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (trace : ((Menu).protocol (initialDistribution setup) horizon scheduler).Trace
      (some ⟨remaining + 1, none, execution⟩))
    (clear : execution.application.config.defaulted = ∅)
    {rank : Nat} (ordered : execution.application.config.cut.IsPrefix rank)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup rank execution.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (owner : Player) (event : setup.informationGraph.EventId)
    (owned : setup.informationGraph.actor? event = some owner)
    (ready : execution.application.config.cut.Ready event)
    (never : ∀ entry ∈ execution.logs owner, ¬ ActivatedAt setup timeouts leaks owner event entry)
    (command : (application setup timeouts leaks).Command) (next : (application setup timeouts
      leaks).Execution)
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support) :
    next.application.config = execution.application.config ∧
      next.application.config.defaulted = ∅ := by
  have rawTrace := (Menu).toRawTrace (initialDistribution setup) horizon scheduler trace
  have facts := legalFacts setup leaks horizon scheduler _ rawTrace
  have safe : ∀ message ∈ execution.network.pending, message.sender = owner →
      message.payload.call.event? setup.informationGraph ≠ some event := by
    intro message pending sender named
    have recorded := eventRecorded_of_pending setup leaks rawTrace owner event message
      pending sender named
    obtain ⟨entry, remembered, submitted⟩ :=
      ((eventRecorded_iff timeouts) leaks (execution.logs owner) event).mp recorded
    have submissions := onePacket_ownSubmissionsAtTurn (timeouts := timeouts) bounds trace ordered
      point decoded intendedPoint owner
    exact never entry remembered (submissions entry remembered event submitted)
  have rawInputs : ((application setup timeouts leaks).protocol
      ((setup.initialDistribution.map setup.eventInputs).map State.initial) horizon scheduler).Trace
        (some ⟨remaining + 1, none, execution⟩) := by
    have initialEq : initialDistribution setup =
        (setup.initialDistribution.map setup.eventInputs).map (State.initial (graph :=
          setup.informationGraph)) :=
      serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
    rw [← initialEq]
    exact rawTrace
  obtain ⟨inputs, _supported, invariant⟩ := (reactive_history_invariant timeouts) leaks
    (setup.initialDistribution.map setup.eventInputs) horizon scheduler rawInputs
  obtain ⟨entered, activated⟩ := invariant.activatedAt_eq_some_of_ready_actor event ready
    (by simp only [owned, Option.isSome_some])
  change execution.application.activatedAt event = some entered at activated
  have within : execution.application.WithinDeadline timeouts event := by
    simp only [EventGraphRuntime.State.WithinDeadline, activated]
    apply Nat.lt_of_not_ge
    intro due
    obtain ⟨entry, remembered, activatedAt⟩ := due_owner_recalled_turn_of_opportunity
      timeouts leaks timely _ rawTrace rfl (opportunity _ trace clear) event
      (setup.informationGraph.sequentialize_solitary event).ownerSolitary
      owner owned ready entered activated due
    exact never entry remembered activatedAt
  have same := environment_waiting_config timeouts leaks execution next command event owner ready
    owned within facts.quiescent safe reached
  exact ⟨same, by simpa only [same] using clear⟩

include opportunity timely in
private theorem counted_waiting_transition
    {control : (application setup timeouts leaks).Control}
    (trace : ((Menu).protocol (initialDistribution setup) horizon scheduler).Trace (some control))
    (clear : control.execution.application.config.defaulted = ∅)
    {rank : Nat} (ordered : control.execution.application.config.cut.IsPrefix rank)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup rank control.execution.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (owner : Player) (event : setup.informationGraph.EventId)
    (owned : setup.informationGraph.actor? event = some owner)
    (ready : control.execution.application.config.cut.Ready event)
    (never : ∀ entry ∈ control.execution.logs owner,
      ¬ ActivatedAt setup timeouts leaks owner event entry)
    (going : control.actor ≠ some owner)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (target : (application setup timeouts leaks).ProtocolState)
    (realized : target ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup) horizon
      scheduler (some control) joint).support) :
    ∃ next, target = some next ∧
      next.execution.application.config = control.execution.application.config ∧
      next.execution.application.config.defaulted = ∅ ∧
      next.execution.logs owner = control.execution.logs owner := by
  let app := application setup timeouts leaks
  rcases control with ⟨remaining, active, execution⟩
  cases active with
  | some responder =>
      have different : owner ≠ responder := by
        intro same
        exact going (congrArg some same.symm)
      change target ∈ (PMF.pure
        (some (⟨remaining, none, execution.respond app responder ((joint responder).getD ⟨none⟩)⟩ :
          app.Control))).support at realized
      cases (PMF.mem_support_pure_iff _ _).mp realized
      refine ⟨_, rfl, ((reactive_respond_application timeouts) leaks execution responder _).1,
        ?_, app.respond_recall_other execution responder owner different _⟩
      change (execution.respond (application setup timeouts leaks) responder
        ((joint responder).getD ⟨none⟩)).application.config.defaulted = ∅
      rw [((reactive_respond_application timeouts) leaks execution responder _).1]
      exact clear
  | none =>
      cases remaining with
      | zero =>
          cases (PMF.mem_support_pure_iff _ _).mp realized
          exact ⟨_, rfl, rfl, clear, rfl⟩
      | succ remaining =>
          obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ realized)
          obtain ⟨next, reached, nextEq⟩ := PMF.support_map .. ▸ moved
          cases nextEq
          obtain ⟨same, nextClear⟩ := counted_waiting_environment (timeouts := timeouts) opportunity
            timely trace clear ordered decoded intendedPoint owner event owned ready never command
            next reached
          exact ⟨_, rfl, same, nextClear,
            congrFun (app.environmentStep_recall execution next command reached) owner⟩

include opportunity timely in
/-- From an actual clear scheduler boundary with an untouched owned event,
the stopped behavioral run reaches its owner's first callback. Configuration,
source point, public clarity and the owner's complete recall are unchanged
through the waiting phase. All players' continuation policies are arbitrary. -/
theorem counted_waiting_until_firstActivation
    (completes : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    (certificate : ((Menu).protocol (initialDistribution setup) horizon
      scheduler).WellFoundedHistories)
    (players : ∀ player, ((Menu).information (initialDistribution setup) horizon
      scheduler).BehavioralPolicy player)
    (start : ((Menu).protocol (initialDistribution setup) horizon scheduler).History)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : start.state = some ⟨remaining, none, execution⟩)
    (clear : execution.application.config.defaulted = ∅)
    {rank : Nat} (ordered : execution.application.config.cut.IsPrefix rank)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup rank execution.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (owner : Player) (event : setup.informationGraph.EventId)
    (owned : setup.informationGraph.actor? event = some owner)
    (ready : execution.application.config.cut.Ready event)
    (never : ∀ entry ∈ execution.logs owner, ¬ ActivatedAt setup timeouts leaks owner event
      entry) :
    ∀ stopped ∈ (((Menu).information (initialDistribution setup) horizon
      scheduler).runBehavioralUntil certificate players
        (fun history => (application setup timeouts leaks).actor history.state = some owner)
          start).support,
      ∃ control, stopped.state = some control ∧ control.actor = some owner ∧
        control.execution.application.config = execution.application.config ∧
        control.execution.application.config.defaulted = ∅ ∧
        control.execution.logs owner = execution.logs owner := by
  classical
  let model := (Menu).information (initialDistribution setup) horizon scheduler
  let protocol := (Menu).protocol (initialDistribution setup) horizon scheduler
  let stopped := fun history : protocol.History =>
    (application setup timeouts leaks).actor history.state = some owner
  let property := fun history : protocol.History =>
    ∃ control, history.state = some control ∧
      control.execution.application.config = execution.application.config ∧
      control.execution.application.config.defaulted = ∅ ∧
      control.execution.logs owner = execution.logs owner
  have initialProperty : property start := ⟨_, current, rfl, clear, rfl⟩
  have preserved : ∀ history, ¬ stopped history → ¬ protocol.terminal history.state →
      property history → ∀ next ∈ (model.runBehavioralFrom players 1 history).support,
        property next := by
    intro history going running valid next supported
    obtain ⟨control, state, same, controlClear, recalledEq⟩ := valid
    obtain ⟨⟨joint, _legal, realized⟩, _⟩ :=
      model.mem_support_runBehavioralFrom_one players running supported
    have controlGoing : control.actor ≠ some owner := by
      intro active
      apply going
      change (application setup timeouts leaks).actor history.state = some owner
      rw [state]
      exact active
    have trace : protocol.Trace (some control) := state ▸ history.trace
    have nextStep : next.state ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup)
      horizon
        scheduler (some control) joint).support := by
      rw [← state]
      exact realized
    obtain ⟨target, targetState, configEq, targetClear, targetRecall⟩ :=
      counted_waiting_transition (timeouts := timeouts) opportunity timely trace controlClear
        (same ▸ ordered) (same ▸ decoded) intendedPoint owner event owned (same ▸ ready)
        (by rw [recalledEq]; exact never) controlGoing joint next.state nextStep
    exact ⟨target, targetState, configEq.trans same, targetClear, targetRecall.trans recalledEq⟩
  intro final supported
  obtain ⟨control, state, same, finalClear, recalledEq⟩ :=
    model.runBehavioralUntil_support_history_closed certificate players stopped property
      preserved start initialProperty final supported
  have active : control.actor = some owner := by
    rcases model.mem_support_runBehavioralUntil certificate players stopped start final supported
        with
      activated | terminal
    · change (application setup timeouts leaks).actor final.state = some owner at activated
      rw [state] at activated
      exact activated
    · have complete := completes control (state ▸ final.trace) finalClear (state ▸ terminal)
      have completed : event ∈ control.execution.application.config.cut.completed := by
        rw [complete]
        exact Finset.mem_univ _
      rw [same] at completed
      exact (ready.1 completed).elim
  exact ⟨control, state, active, same, finalClear, recalledEq⟩


include opportunity timely in
/-- A genuine source boundary reaches a pending first owner callback under
arbitrary play. Its source configuration is unchanged and its complete owner
recall still equals the boundary recall. -/
theorem counted_boundary_firstActivation
    (completes : ∀ control : (application setup timeouts leaks).Control,
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    (certificate : ((Menu).protocol (initialDistribution setup) horizon
      scheduler).WellFoundedHistories)
    (players : ∀ player, ((Menu).information (initialDistribution setup) horizon
      scheduler).BehavioralPolicy player)
    (start : ((Menu).protocol (initialDistribution setup) horizon scheduler).History)
    {rank : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : start.state =
      some ⟨horizon - execution.environmentRecall.length, none, execution⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank execution)
    (clear : execution.application.config.defaulted = ∅)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup rank execution.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (owner : Player) (event : setup.informationGraph.EventId) (atRank : event.val = rank)
    (owned : setup.informationGraph.actor? event = some owner) :
    ∀ stopped ∈ (((Menu).information (initialDistribution setup) horizon
      scheduler).runBehavioralUntil certificate players
        (fun history => (application setup timeouts leaks).actor history.state = some owner)
          start).support,
      ∃ (remaining : Nat) (anchor : (application setup timeouts leaks).Execution),
        stopped.state = some ⟨remaining, some owner, anchor⟩ ∧
        anchor.application.config = execution.application.config ∧
        anchor.application.config.defaulted = ∅ ∧
        anchor.logs owner = execution.logs owner ∧
        pendingEvent setup timeouts leaks owner
          (some (anchor.logs owner,
            anchor.observe (application setup timeouts leaks) owner)) = some event ∧
        ∀ entry ∈ anchor.logs owner, ¬ ActivatedAt setup timeouts leaks owner event entry := by
  have ready := (ready_iff_rank setup _ rank boundary.ordered event).mpr atRank
  have never : ∀ entry ∈ execution.logs owner, ¬ ActivatedAt setup timeouts leaks owner event
    entry := by
    intro entry remembered activated
    exact boundary.untouched event (by omega) owner entry remembered
      (PublicView.ownTurn?_spec _ owner event activated).1
  intro stopped supported
  obtain ⟨control, state, active, same, finalClear, recalledEq⟩ :=
    counted_waiting_until_firstActivation (timeouts := timeouts) opportunity timely completes
      certificate players start current clear boundary.ordered decoded intendedPoint owner event
      owned ready never stopped supported
  rcases control with ⟨remaining, actor, anchor⟩
  dsimp only at active
  subst actor
  have trace : ((Menu).protocol (initialDistribution setup) horizon scheduler).Trace
      (some ⟨remaining, some owner, anchor⟩) := state ▸ stopped.trace
  have turn : anchor.application.publicView.ownTurn? owner = some event :=
    ownTurn?_of_ready setup anchor.application (same ▸ ready) owned
  have finalNever : ∀ entry ∈ anchor.logs owner,
      ¬ ActivatedAt setup timeouts leaks owner event entry := by
    rw [recalledEq]
    exact never
  have unrecorded : (eventRecorded timeouts) leaks (anchor.logs owner) event = false := by
    cases recorded : (eventRecorded timeouts) leaks (anchor.logs owner) event with
    | false => rfl
    | true =>
        obtain ⟨entry, remembered, submitted⟩ :=
          ((eventRecorded_iff timeouts) leaks (anchor.logs owner) event).mp recorded
        have submissions := onePacket_ownSubmissionsAtTurn (timeouts := timeouts) bounds trace (same
          ▸ boundary.ordered)
          point (same ▸ decoded) intendedPoint owner
        exact (finalNever entry remembered (submissions entry remembered event submitted)).elim
  exact ⟨remaining, anchor, state, same, finalClear, recalledEq,
    pendingEvent_of_spec (timeouts := timeouts) turn unrecorded, finalNever⟩


end Vegas
