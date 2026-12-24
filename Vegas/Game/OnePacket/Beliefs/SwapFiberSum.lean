module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapExchange
public import Vegas.Game.OnePacket.Beliefs.SwapBounds
public import Vegas.Game.OnePacket.Beliefs.SwapInfo
public import Vegas.Game.OnePacket.Beliefs.OwnIntended

@[expose] public section

/-! # Exchanging the histories of two sites

Take two sites at which a player `who` is to move, is forced and owes no failure
(`Vegas.OwnTurnSite`), with one late-delivery key, such that the owner swap
between the two views carries the first information state to the second. Each
site projects to a site of the intended game, and each regular history of the
site replays an intended history there.

For an intended history `x` at the first site and `y` at the second, the site
swap between their end points maps the regular histories replaying `x` to those
replaying `y` (`Vegas.siteMap`), and the swap in the other order maps them back
(`Vegas.siteMap_siteMap`): it moves every hidden value of the first history to
the value the second one holds, so the initial draw of the image is the draw of
`y`. Neither the operational record nor the key reads a hidden value, so every
function of the record has one sum over the regular histories replaying any `x`
and over those replaying any `y` (`Vegas.fiber_sum_eq_between`).

The two sites may be one site. Then the owner swap moves nothing, and every
function of the record has one sum over the regular histories replaying any two
intended histories of the site (`Vegas.OwnTurnSite.fiber_sum_eq`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph} [Fintype Player]
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **Swapping back undoes a swap**: the images of a history under two equal
swaps, one after the other, give back the history. -/
theorem mapHistory_mapHistory_of_swap_eq {first second : HiddenSwap setup.informationGraph}
    (same : second = first)
    (firstClosed : ∀ state ∈ (initialDistribution setup).support,
      state.config.inputs ∈ swapAllowed first → state.swap first ∈
        (initialDistribution setup).support)
    (firstBounded : ∀ handle raw, raw ∈ bounds.values → first.raw handle raw ∈ bounds.values)
    (firstFailures : ∀ event, first.values.ExpiryFixed event)
    (secondClosed : ∀ state ∈ (initialDistribution setup).support,
      state.config.inputs ∈ swapAllowed second → state.swap second ∈
        (initialDistribution setup).support)
    (secondBounded : ∀ handle raw, raw ∈ bounds.values → second.raw handle raw ∈ bounds.values)
    (secondFailures : ∀ event, second.values.ExpiryFixed event)
    (history : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (firstGuard : SwapGuardState setup timeouts first (swapAllowed first) history.state)
    (secondGuard : SwapGuardState setup timeouts second (swapAllowed second)
      ((onePacketSwapSymmetry (timeouts := timeouts) bounds
        (initialDistribution setup) horizon scheduler
        first firstClosed
        firstBounded firstFailures).mapHistory history firstGuard).state) :
    (onePacketSwapSymmetry (timeouts := timeouts) bounds (initialDistribution setup) horizon
      scheduler second
      secondClosed
        secondBounded secondFailures).mapHistory
      ((onePacketSwapSymmetry (timeouts := timeouts) bounds
        (initialDistribution setup) horizon scheduler
        first firstClosed
        firstBounded firstFailures).mapHistory history firstGuard) secondGuard = history := by
  subst same
  exact StateSymmetry.mapHistory_mapHistory
    (onePacketSwapSymmetry_involutive (timeouts := timeouts) bounds
      (initialDistribution setup) horizon
      scheduler second
      secondClosed secondBounded secondFailures (swapAllowed_closed second)) history firstGuard

variable (setup timeouts leaks bounds horizon scheduler) in
/-- **A forced turn without debt.** A forced decision site of `who` on its own
turn, at whose histories `who` owes no failure, with the intended site its view
projects to. -/
structure OwnTurnSite {who : Player}
    (site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite
      who)
    (sourceSite : setup.intendedModel.InformationSite who)
    (past : List (application setup timeouts leaks).PlayerEntry)
    (view : (application setup timeouts leaks).PlayerView) : Prop where
  decision : site.1 = some (past, view)
  forced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
    (initialDistribution setup) horizon scheduler who site.1
  projected : sourceSite.1 = projectView setup timeouts leaks who site.1
  debtFree : ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1, ∀ point,
    nativeDecodedState setup timeouts leaks history.1.state = some point →
      ¬ ProtocolState.OwesFailure who setup.program point
  turn : ∃ event, view.application.publicView.ownTurn? who = some event

section Replay

variable {who : Player}
  {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite who}
  {sourceSite : setup.intendedModel.InformationSite who}
  {past : List (application setup timeouts leaks).PlayerEntry}
  {view : (application setup timeouts leaks).PlayerView}
  {assessment : setup.intendedModel.BehavioralAssessment}

/-- **A regular history of the site replays an intended history with an end
point.** -/
theorem OwnTurnSite.replay
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (wellFormed : setup.WellFormed)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1)
    (regular : RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
      history.1.trace) :
    ∃ (control : (application setup timeouts leaks).Control) (replay :
      setup.intendedProtocol.History)
      (point : ProtocolState setup.program), history.1.state = some control ∧
      control.execution.observe (application setup timeouts leaks) who = view ∧
      ForcedState setup timeouts leaks who (some control) ∧
      intendedHistory? setup timeouts leaks bounds horizon scheduler history.1.trace = some replay ∧
      replay.state = some point ∧
      (replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
        atTurn.decision atTurn.projected history).1 = replay := by
  have ownIntended := ownCompletionsIntended_of_siteNotOwes (timeouts := timeouts) wellFormed
    atTurn.debtFree history
  have forcedState := forcedState_of_regular (timeouts := timeouts) wellFormed assessment
    atTurn.decision atTurn.forced history regular ownIntended
  obtain ⟨control, stateEq, viewEq⟩ := state_of_decision (timeouts := timeouts) history
    atTurn.decision
  rw [stateEq] at forcedState
  obtain ⟨replay, replayed⟩ := intendedHistory?_isSome (timeouts := timeouts) assessment who
    history.1.trace control stateEq forcedState regular ownIntended
  have forcedControl := forcedState
  obtain ⟨rank, point, ordered, decoded, _⟩ := forcedState
  refine ⟨control, replay, point, stateEq, viewEq, forcedControl, replayed, ?_,
    replayProjection_eq (timeouts := timeouts) atTurn.decision atTurn.projected history replayed⟩
  rw [intendedHistory?_state (timeouts := timeouts) history.1.trace replayed, stateEq, ← decoded]
  exact decodedPoint_eq_of_isPrefix ordered

variable (setup timeouts leaks bounds horizon scheduler) in
/-- The class of regular histories of a site whose replay projection is a given
intended history. -/
abbrev ReplayClass (assessment : setup.intendedModel.BehavioralAssessment)
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (point : setup.intendedModel.InformationHistory who sourceSite.1) :=
  {history : (onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationHistory who site.1 //
    RegularTrace setup timeouts leaks bounds horizon scheduler assessment who history.1.trace ∧
      replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site
        atTurn.decision atTurn.projected history = point}

/-- A member of a replay class replays its intended history. -/
theorem OwnTurnSite.replay_of_class
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view)
    (wellFormed : setup.WellFormed)
    {x : setup.intendedModel.InformationHistory who sourceSite.1}
    (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment atTurn x) :
    ∃ (control : (application setup timeouts leaks).Control) (point : ProtocolState setup.program),
      history.1.1.state = some control ∧
      control.execution.observe (application setup timeouts leaks) who = view ∧
      intendedHistory? setup timeouts leaks bounds horizon scheduler history.1.1.trace = some x.1 ∧
      x.1.state = some point := by
  obtain ⟨control, replay, point, stateEq, viewEq, -, replayed, pointEq, same⟩ :=
    atTurn.replay wellFormed history.1 history.2.1
  rw [history.2.2] at same
  subst same
  exact ⟨control, point, stateEq, viewEq, replayed, pointEq⟩

variable [DecidableEq (CellTy Player L)]

/-- **What `who` sees at the site is what it sees at an intended history of the
projected site**: some native history of the site shows `who` the view, and
every intended history of the projected site ends at a point whose cells `who`
finds in that history's store, with as many remaining instructions as the
decoded point of that history. -/
theorem OwnTurnSite.seen
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view) :
    ∃ control : (application setup timeouts leaks).Control,
      Nonempty ((onePacketProtocol setup timeouts leaks bounds horizon
        scheduler).Trace (some control)) ∧
      control.execution.logs who = past ∧
      control.execution.observe (application setup timeouts leaks) who = view ∧
      (∀ point, nativeDecodedState setup timeouts leaks (some control) = some point →
        ¬ ProtocolState.OwesFailure who setup.program point) ∧
      ∃ decoded, decodedPoint setup control.execution.application.config = some decoded ∧
      ∀ y : setup.intendedModel.InformationHistory who sourceSite.1, ∃ q, y.1.state = some q ∧
        ProtocolState.remaining setup.program q = ProtocolState.remaining setup.program decoded ∧
        ∀ field, setup.informationGraph.fieldVisibleTo who field →
          control.execution.application.config.store field = pointStore setup q field := by
  obtain ⟨⟨⟨state, trace⟩, member⟩, -⟩ := site.2
  have info := member
  rw [onePacket_infoOf, atTurn.decision] at info
  cases state with
  | none => cases info
  | some control =>
      simp only [ReactiveApplication.observe] at info
      split at info
      swap
      · cases info
      obtain ⟨recallEq, viewEq⟩ := Prod.mk.inj (Option.some.inj info)
      obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts)
        (failureProfile setup.program) (bounds.onePacketMenu timeouts leaks) horizon scheduler
        trace control rfl
      have decoded := decodedPoint_eq residual
      refine ⟨control, ⟨trace⟩, recallEq, viewEq, fun point found =>
        atTurn.debtFree ⟨⟨some control, trace⟩, member⟩ point found, _, decoded, fun y => ?_⟩
      have projection := projectView_observe setup timeouts leaks who control.execution rank
        residual.checkpoint.ordered _ residual.decode (control.execution.logs who)
      rw [recallEq, viewEq, ← atTurn.decision, ← atTurn.projected, ← y.2,
        setup.intended_info who y.1.trace] at projection
      cases endState : y.1.state with
      | none => rw [endState] at projection; cases projection
      | some q =>
          rw [endState] at projection
          have sameView : ProtocolState.observe who setup.program q =
              ProtocolState.observe who setup.program _ := Option.some.inj projection
          refine ⟨q, rfl, ProtocolState.remaining_eq_of_observe who setup.program sameView,
            fun field visible => (decodedPoint_store decoded field).trans
              (pointStore_eq_of_cell?_eq (visibleCellsAgree_of_observe sameView _ ?_).symm)⟩
          exact (layout_fieldCell setup field) ▸ visible

end Replay

section Exchange

variable [DecidableEq (CellTy Player L)] {who : Player}
  {site₁ site₂ : (onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationSite who}
  {sourceSite₁ sourceSite₂ : setup.intendedModel.InformationSite who}
  {past₁ past₂ : List (application setup timeouts leaks).PlayerEntry}
  {view₁ view₂ : (application setup timeouts leaks).PlayerView}
  {assessment : setup.intendedModel.BehavioralAssessment}
  (first : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₁ sourceSite₁ past₁ view₁)
  (second : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₂ sourceSite₂ past₂
    view₂)
  (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
  (carried : (ownerSwap who view₁.application view₂.application).info site₁.1 = site₂.1)
  (wellFormed : setup.WellFormed) (mixed : assessment.IsFullyMixed)
  (covered : BindingFieldsCovered bounds)

include first second sameKey wellFormed in
/-- **The two ends of the exchange.** A regular history of the first site
replaying `x` and any history of the second site are the two ends of a site swap
between the end points of `x` and of any intended history `y` of the second
site, and `x` and `y` have one length. -/
theorem swapEnds_of_class {x : setup.intendedModel.InformationHistory who sourceSite₁.1}
    (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first x)
    (y : setup.intendedModel.InformationHistory who sourceSite₂.1) :
    ∃ (control₁ control₂ : (application setup timeouts leaks).Control)
      (p q : ProtocolState setup.program),
      history.1.1.state = some control₁ ∧
      control₁.execution.observe (application setup timeouts leaks) who = view₁ ∧
      control₂.execution.observe (application setup timeouts leaks) who = view₂ ∧
      intendedHistory? setup timeouts leaks bounds horizon scheduler history.1.1.trace = some x.1 ∧
      x.1.state = some p ∧ y.1.state = some q ∧
      x.1.trace.length = y.1.trace.length ∧
      SwapEnds setup timeouts leaks bounds horizon scheduler who control₁ control₂ p q := by
  obtain ⟨control₁, p, stateEq, viewEq₁, replayed, pState⟩ :=
    first.replay_of_class wellFormed history
  obtain ⟨control₂, trace₂, recallEq₂, viewEq₂, debtFree₂, decoded₂, decodedEq₂, seen⟩ :=
    second.seen
  obtain ⟨q, qState, remainingEq, secondStore⟩ := seen y
  have decodedEq₁ : nativeDecodedState setup timeouts leaks (some control₁) = some p := by
    rw [← pState, intendedHistory?_state (timeouts := timeouts) _ replayed, stateEq]
  have infoEq := history.1.2
  rw [onePacket_infoOf, stateEq, first.decision] at infoEq
  simp only [ReactiveApplication.observe] at infoEq
  split at infoEq
  swap
  · cases infoEq
  obtain ⟨recallEq₁, -⟩ := Prod.mk.inj (Option.some.inj infoEq)
  have ends : SwapEnds setup timeouts leaks bounds horizon scheduler who control₁ control₂ p q :=
    { firstTrace := ⟨stateEq ▸ history.1.1.trace⟩
      secondTrace := trace₂
      firstDebtFree := fun point found => first.debtFree history.1 point (by
        rw [stateEq]
        exact found)
      secondDebtFree := debtFree₂
      sameKey := by
        rw [recallEq₁, viewEq₁, recallEq₂, viewEq₂, ← first.decision, ← second.decision]
        exact sameKey
      firstStore := decodedPoint_store decodedEq₁
      secondStore := secondStore }
  refine ⟨control₁, control₂, p, q, stateEq, viewEq₁, viewEq₂, replayed, pState, qState, ?_, ends⟩
  refine setup.intendedProtocol_length_eq_of_remaining pState qState (remainingEq ▸ ?_)
  refine decodedPoint_remaining_eq decodedEq₁ decodedEq₂ ?_
  have orders := congrArg (fun view : PublicView setup.informationGraph =>
    view.observation.completionOrder) ends.publicView_eq
  change control₁.execution.application.config.history.map EventCompletion.event =
    control₂.execution.application.config.history.map EventCompletion.event at orders
  have completedEq : control₁.execution.application.config.cut.completed =
      control₂.execution.application.config.cut.completed := by
    ext event
    rw [← control₁.execution.application.config.history_exact,
      ← control₂.execution.application.config.history_exact, orders]
  generalize control₁.execution.application.config.cut = cut₁ at completedEq
  generalize control₂.execution.application.config.cut = cut₂ at completedEq
  cases cut₁
  cases cut₂
  cases completedEq
  rfl

variable {x : setup.intendedModel.InformationHistory who sourceSite₁.1}
  {y : setup.intendedModel.InformationHistory who sourceSite₂.1}
  {p q : ProtocolState setup.program} (pState : x.1.state = some p) (qState : y.1.state = some q)
  (publicAgree : PublicCellsAgree setup p q)

variable (view₁ view₂) in
/-- The site swap between the end points of two intended histories. -/
abbrev endSwap : HiddenSwap setup.informationGraph :=
  siteSwap who view₁.application view₂.application publicAgree
    (commitmentCellsSucceed_of_intended wellFormed pState qState)

include first second covered in
theorem endSwap_bounded : ∀ handle raw, raw ∈ bounds.values →
    (endSwap view₁ view₂ wellFormed pState qState publicAgree).raw handle raw ∈ bounds.values := by
  obtain ⟨control₁, ⟨trace₁⟩, -, rfl, -⟩ := first.seen
  obtain ⟨control₂, ⟨trace₂⟩, -, rfl, -⟩ := second.seen
  exact siteSwap_bounded (timeouts := timeouts) covered who trace₁ trace₂ _ _

/-- The symmetry of the one-packet game given by the site swap between two end
points. -/
abbrev endSymmetry :=
  onePacketSwapSymmetry (timeouts := timeouts) bounds (initialDistribution setup) horizon scheduler
    (endSwap view₁ view₂ wellFormed pState qState publicAgree)
    (initialClosed_swapAllowed (endSwap view₁ view₂ wellFormed pState qState publicAgree))
    (endSwap_bounded first second wellFormed covered pState qState publicAgree)
    (EventGraph.ValueSwap.ofPairs_expiryFixed _)

include second sameKey in
/-- **Histories replaying `x` are guarded** by the site swap toward `y`. -/
theorem endGuard
    (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first x) :
    SwapGuardState setup timeouts (endSwap view₁ view₂ wellFormed pState qState publicAgree)
      (swapAllowed (endSwap view₁ view₂ wellFormed pState qState publicAgree))
      history.1.1.state := by
  obtain ⟨control₁, control₂, p', q', stateEq, viewEq₁, viewEq₂, replayed, pState', qState',
    sameLength, ends⟩ := swapEnds_of_class first second sameKey wellFormed history y
  cases Option.some.inj (pState.symm.trans pState')
  cases Option.some.inj (qState.symm.trans qState')
  obtain ⟨event, turn⟩ := first.turn
  obtain ⟨⟨⟨state, trace⟩, info⟩, member⟩ := history
  change state = some control₁ at stateEq
  subst stateEq viewEq₁ viewEq₂
  exact ends.guard wellFormed pState qState sameLength _ trace replayed
    (readyOwn_of_ownTurn _ turn)

include carried in
/-- **The image of a history replaying `x` is at the second site.** -/
theorem endImage_info
    (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first x) :
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
      ((endSymmetry first second wellFormed covered pState qState publicAgree).mapHistory
        history.1.1 (endGuard first second sameKey wellFormed pState qState publicAgree
          history)).trace = site₂.1 := by
  have guarded := endGuard first second sameKey wellFormed pState qState publicAgree history
  obtain ⟨control₁, control₂, p', q', stateEq, viewEq₁, viewEq₂, replayed, pState', qState',
    sameLength, ends⟩ := swapEnds_of_class first second sameKey wellFormed history y
  cases Option.some.inj (pState.symm.trans pState')
  cases Option.some.inj (qState.symm.trans qState')
  refine (infoOf_mapTrace (timeouts := timeouts) _ _ _
    (EventGraph.ValueSwap.ofPairs_expiryFixed _) who history.1.1.trace guarded).trans ?_
  have agree := ends.agreesOn (commitmentCellsSucceed_of_intended wellFormed pState qState)
  refine (info_congr (timeouts := timeouts) (first := endSwap view₁ view₂ wellFormed pState qState
    publicAgree) (second := ownerSwap who view₁.application view₂.application) ?_
      history.1.1).trans ?_
  · subst viewEq₁ viewEq₂
    exact agree
  · exact (congrArg _ history.1.2).trans carried

include mixed in
/-- **The image of a history replaying `x` is regular and replays `y`.** -/
theorem endImage_class
    (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first x) :
    RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        ((endSymmetry first second wellFormed covered pState qState publicAgree).mapHistory
          history.1.1 (endGuard first second sameKey wellFormed pState qState publicAgree
            history)).trace ∧
      replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₂ site₂
        second.decision second.projected
        ⟨_, endImage_info first second sameKey carried wellFormed covered pState qState publicAgree
          history⟩ = y := by
  have guarded := endGuard first second sameKey wellFormed pState qState publicAgree history
  have info := endImage_info first second sameKey carried wellFormed covered pState qState
    publicAgree history
  obtain ⟨control₁, control₂, p', q', stateEq, viewEq₁, viewEq₂, replayed, pState', qState',
    sameLength, ends⟩ := swapEnds_of_class first second sameKey wellFormed history y
  obtain ⟨event, turn⟩ := first.turn
  obtain ⟨⟨⟨state, trace⟩, member⟩, _⟩ := history
  change state = some control₁ at stateEq
  subst stateEq
  have ownTurn : (control₁.execution.observe (application setup timeouts leaks)
      who).application.publicView.ownTurn? who = some event := by
    rw [viewEq₁]
    exact turn
  refine ⟨regularTrace_mapTrace (timeouts := timeouts) wellFormed pState qState sameLength _
    (initialClosed_swapAllowed (endSwap view₁ view₂ wellFormed pState qState publicAgree))
    (endSwap_bounded first second wellFormed covered pState qState publicAgree) mixed who trace
    guarded replayed ownTurn, ?_⟩
  apply Subtype.ext
  exact replayProjection_eq (timeouts := timeouts) second.decision second.projected _
    (intendedHistory?_mapTrace_full (timeouts := timeouts) wellFormed pState qState sameLength _
      (initialClosed_swapAllowed (endSwap view₁ view₂ wellFormed pState qState publicAgree))
      (endSwap_bounded first second wellFormed covered pState qState publicAgree) trace guarded
      replayed)

/-- **The map of the histories replaying `x` to those replaying `y`.** -/
def siteMap (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first
    x) : ReplayClass setup timeouts leaks bounds horizon scheduler assessment second y :=
  ⟨⟨_, endImage_info first second sameKey carried wellFormed covered pState qState publicAgree
      history⟩,
    endImage_class first second sameKey carried wellFormed mixed covered pState qState publicAgree
      history⟩

omit [DecidableEq (CellTy Player L)] in
/-- The owner swap in the other order carries the second information state back. -/
private theorem carried_symm
    (carried : (ownerSwap who view₁.application view₂.application).info site₁.1 = site₂.1) :
    (ownerSwap who view₂.application view₁.application).info site₂.1 = site₁.1 := by
  rw [ownerSwap_comm, ← carried]
  exact HiddenSwap.info_involutive _ _

/-- **The site swap in the other order maps the histories back.** -/
theorem siteMap_siteMap
    (carriedBack : (ownerSwap who view₂.application view₁.application).info site₂.1 = site₁.1)
    (publicAgree' : PublicCellsAgree setup q p)
    (history : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first x) :
    siteMap second first sameKey.symm carriedBack wellFormed mixed covered qState pState
      publicAgree' (siteMap first second sameKey carried wellFormed mixed covered pState qState
        publicAgree history) = history := by
  have accepted : view₁.application.publicView.accepted =
      view₂.application.publicView.accepted := by
    have key := sameKey
    rw [first.decision, second.decision] at key
    simp only [lateKey, Option.some.injEq, LateKey.mk.injEq] at key
    obtain ⟨-, currentEq, -, -⟩ := key
    simp only [operationalView, Prod.mk.injEq] at currentEq
    exact congrArg PublicView.accepted currentEq.1
  apply Subtype.ext
  apply Subtype.ext
  exact mapHistory_mapHistory_of_swap_eq (timeouts := timeouts) (siteSwap_comm who accepted) _ _
    (EventGraph.ValueSwap.ofPairs_expiryFixed _) _ _
    (EventGraph.ValueSwap.ofPairs_expiryFixed _) history.1.1 _ _

end Exchange

section Sums

variable {who : Player}
  {site₁ site₂ : (onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationSite who}
  {sourceSite₁ sourceSite₂ : setup.intendedModel.InformationSite who}
  {past₁ past₂ : List (application setup timeouts leaks).PlayerEntry}
  {view₁ view₂ : (application setup timeouts leaks).PlayerView}
  {assessment : setup.intendedModel.BehavioralAssessment}

open Classical in
private theorem fiber_sum_eq_of_member
    (first : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₁ sourceSite₁ past₁
      view₁)
    (second : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₂ sourceSite₂ past₂
      view₂)
    (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
    (carried : (ownerSwap who view₁.application view₂.application).info site₁.1 = site₂.1)
    (wellFormed : setup.WellFormed) (mixed : assessment.IsFullyMixed)
    (covered : BindingFieldsCovered bounds)
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site₁.1)]
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site₂.1)]
    (weight : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (x : setup.intendedModel.InformationHistory who sourceSite₁.1)
    (y : setup.intendedModel.InformationHistory who sourceSite₂.1)
    (member : ReplayClass setup timeouts leaks bounds horizon scheduler assessment first x) :
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₁ site₁
          first.decision first.projected history = x,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₂ site₂
          second.decision second.projected history = y,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace) := by
  obtain ⟨_, _, p, q, -, -, -, -, pState, qState, -, ends⟩ :=
    swapEnds_of_class first second sameKey wellFormed member y
  have carriedBack := carried_symm carried
  have back : PublicCellsAgree setup q p := fun field isPublic left right leftFound rightFound =>
    (ends.publicAgree field isPublic right left rightFound leftFound).symm
  rw [← Finset.sum_subtype_eq_sum_filter, ← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ, Finset.subtype_univ]
  exact Fintype.sum_equiv
    { toFun := siteMap first second sameKey carried wellFormed mixed covered pState qState
        ends.publicAgree
      invFun := siteMap second first sameKey.symm carriedBack wellFormed mixed covered qState
        pState back
      left_inv := siteMap_siteMap first second sameKey carried wellFormed mixed covered pState
        qState ends.publicAgree carriedBack back
      right_inv := siteMap_siteMap second first sameKey.symm carriedBack wellFormed mixed covered
        qState pState back carried ends.publicAgree } _ _
    (fun history => congrArg weight
      (operationalRecord_mapTrace (timeouts := timeouts) _ _ _
        (EventGraph.ValueSwap.ofPairs_expiryFixed _) history.1.1.trace _).symm)

open Classical in
/-- **Record functions have common fibers across two sites.** At two debt-free
forced turns with one late-delivery key, the first carried to the second by the
owner swap, every function of the operational record has the same sum over the
regular histories replaying any intended history of the first projected site and
over those replaying any intended history of the second. -/
theorem fiber_sum_eq_between
    (first : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₁ sourceSite₁ past₁
      view₁)
    (second : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₂ sourceSite₂ past₂
      view₂)
    (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
    (carried : (ownerSwap who view₁.application view₂.application).info site₁.1 = site₂.1)
    (wellFormed : setup.WellFormed) (mixed : assessment.IsFullyMixed)
    (covered : BindingFieldsCovered bounds)
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site₁.1)]
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site₂.1)]
    (weight : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (x : setup.intendedModel.InformationHistory who sourceSite₁.1)
    (y : setup.intendedModel.InformationHistory who sourceSite₂.1) :
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₁ site₁
          first.decision first.projected history = x,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₂ site₂
          second.decision second.projected history = y,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace) := by
  by_cases firstMember : Nonempty (ReplayClass setup timeouts leaks bounds horizon scheduler
      assessment first x)
  · exact fiber_sum_eq_of_member first second sameKey carried wellFormed mixed covered weight x y
      firstMember.some
  by_cases secondMember : Nonempty (ReplayClass setup timeouts leaks bounds horizon scheduler
      assessment second y)
  · exact (fiber_sum_eq_of_member second first sameKey.symm
      (carried_symm carried) wellFormed mixed covered weight
      y x secondMember.some).symm
  rw [Finset.sum_eq_zero fun history member =>
      absurd ⟨⟨history, (Finset.mem_filter.mp member).2⟩⟩ firstMember,
    Finset.sum_eq_zero fun history member =>
      absurd ⟨⟨history, (Finset.mem_filter.mp member).2⟩⟩ secondMember]

omit [Fintype Player] in
/-- The owner swap between one view and itself moves nothing. -/
theorem ownerSwap_info_self (view : PlayerView setup.informationGraph)
    (info : (application setup timeouts leaks).Info) :
    (ownerSwap who view view).info info = info := by
  have pairNone : ∀ field, (ownerPairs who view view).pair field = none := by
    intro field
    change ownerValuePair who view view field = none
    unfold ownerValuePair
    split_ifs
    · cases view.observation.store field with
      | none => rfl
      | some value => simp
    · rfl
  apply HiddenSwap.info_eq_self
  · intro field
    change EventGraph.pairSwap ((ownerPairs who view view).pair field) = id
    rw [pairNone]
    rfl
  · intro event
    change (ownerPairs who view view).action event = id
    unfold EventGraph.SwapPairs.action
    cases nodeView setup.informationGraph event with
    | resolve | sample => rfl
    | bind =>
        rw [pairNone]
        funext original
        simp [EventGraph.pairSwap]
  · rintro ⟨owner, slot⟩
    change EventGraph.pairSwap (ownerHandlePairs who view view (owner, slot)) = id
    by_cases owned : owner = who
    · subst owned
      rw [ownerHandlePairs_of_candidates_eq _ _ _ rfl]
      rfl
    · unfold ownerHandlePairs
      simp only [owned, ↓reduceIte]
      rfl

open Classical in
/-- **Record functions have common fibers at one site.** At a debt-free forced
turn, every function of the operational record has the same sum over the regular
histories replaying any two intended histories of the projected site. -/
theorem OwnTurnSite.fiber_sum_eq
    (atTurn : OwnTurnSite setup timeouts leaks bounds horizon scheduler site₁ sourceSite₁ past₁
      view₁) (wellFormed : setup.WellFormed) (mixed : assessment.IsFullyMixed)
    (covered : BindingFieldsCovered bounds)
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site₁.1)]
    [DecidableEq (setup.intendedModel.InformationHistory who sourceSite₁.1)]
    (weight : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (x y : setup.intendedModel.InformationHistory who sourceSite₁.1) :
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₁ site₁
          atTurn.decision atTurn.projected history = x,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite₁ site₁
          atTurn.decision atTurn.projected history = y,
      weight (operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace) := by
  convert fiber_sum_eq_between atTurn atTurn rfl (ownerSwap_info_self _ _) wellFormed mixed covered
    weight x y

end Sums

end Vegas
