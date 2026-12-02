module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapExchange
public import Vegas.Game.OnePacket.Beliefs.AcceptedOwner

@[expose] public section

/-! # Common fibers at an own turn from the swap between two points

At an own-turn forced decision site of `who`, take two intended histories `x`
and `y` of the intended site the native site projects to. The swap between their
end points, at the table of handles accepted at the site, maps each regular
native history of the site replaying `x` to a regular native history of the site
replaying `y`, and back. It keeps the operational record, so the regular
histories replaying `x` and those replaying `y` have the same total operational
weight (`Vegas.fiber_sum_eq_between`): every intended history of the site carries
a common fiber mass.

The swap moves raw values within the message bounds when the bounds contain
every value of every binding field (`Vegas.BindingFieldsCovered`), which follows
from covering every output value and every initial binding input
(`Vegas.bindingFieldsCovered_of_covers`).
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
  [DecidableEq (CellTy Player L)]

/-- Every value of the payload type of every binding field is within the message
bounds. -/
def BindingFieldsCovered (bounds : MessageBounds setup.informationGraph) : Prop :=
  ∀ field owner payload, setup.informationGraph.layout field = .binding owner payload →
    ∀ value : L.Val payload, (⟨payload, value⟩ : Raw L) ∈ bounds.values

/-- The message bounds cover every value of every initial binding input. -/
def EventGraphRuntime.MessageBounds.CoversInputValues (bounds : MessageBounds
  setup.informationGraph) :
    Prop :=
  ∀ input owner payload, setup.informationGraph.inputLayout input = .binding owner payload →
    ∀ value : L.Val payload, (⟨payload, value⟩ : Raw L) ∈ bounds.values

omit [Fintype Player] [DecidableEq (CellTy Player L)] in
/-- **Binding fields are covered** when the bounds cover every output value and
every value of an initial binding input. -/
theorem bindingFieldsCovered_of_covers (covers : bounds.CoversOutputValues)
    (inputs : bounds.CoversInputValues) : BindingFieldsCovered bounds := by
  intro field owner payload layoutEq
  cases field with
  | inl input => exact inputs input owner payload layoutEq
  | inr event =>
      have covered := covers event
      change setup.informationGraph.outputLayout event = .binding owner payload at layoutEq
      rw [layoutEq] at covered
      exact covered

omit [Fintype Player] in
/-- **The swap between two points keeps the message bounds** when the bounds
cover every binding field. -/
theorem bounded_betweenHandlePairs {p q : ProtocolState setup.program}
    (pairs : setup.informationGraph.SwapPairs) (table : AcceptedHandles setup.informationGraph)
    (covered : BindingFieldsCovered bounds) :
    ∀ handle raw, raw ∈ bounds.values →
      (HiddenSwap.ofPairs pairs (betweenHandlePairs setup p q table)).raw handle raw ∈
        bounds.values := by
  intro handle raw member
  change EventGraph.pairSwap (betweenHandlePairs setup p q table handle) raw ∈ _
  unfold betweenHandlePairs
  split_ifs with found
  · have layoutEq := layout_fieldCell setup found.choose
    generalize fieldCell setup found.choose = cell at layoutEq ⊢
    rcases cell with ⟨name, kind⟩
    cases kind with
    | publicData | privateInput | publication => exact member
    | commitment owner payload =>
        have all := covered _ owner payload layoutEq
        cases foundFirst : ProtocolState.cell? setup.program p name (.commitment owner payload)
          with
        | none => simp only [commitmentRawPair, foundFirst]; exact member
        | some firstValue =>
            cases foundSecond : ProtocolState.cell? setup.program q name
                (.commitment owner payload) with
            | none => simp only [commitmentRawPair, foundFirst, foundSecond]; exact member
            | some secondValue =>
                cases firstValue with
                | failure =>
                    simp only [commitmentRawPair, foundFirst, foundSecond]; exact member
                | success left =>
                    cases secondValue with
                    | failure =>
                        simp only [commitmentRawPair, foundFirst, foundSecond]; exact member
                    | success right =>
                        simp only [commitmentRawPair, foundFirst, foundSecond]
                        split_ifs
                        · exact member
                        · simp only [EventGraph.pairSwap]
                          by_cases isLeft : raw = ⟨payload, left⟩
                          · subst isLeft
                            rw [@Equiv.swap_apply_left _
                              (fun a b => Classical.propDecidable (a = b))]
                            exact all right
                          · by_cases isRight : raw = ⟨payload, right⟩
                            · subst isRight
                              rw [@Equiv.swap_apply_right _
                                (fun a b => Classical.propDecidable (a = b))]
                              exact all left
                            · rw [@Equiv.swap_apply_of_ne_of_ne _
                                (fun a b => Classical.propDecidable (a = b)) _ _ _
                                isLeft isRight]
                              exact member
  · exact member

omit [DecidableEq (CellTy Player L)] in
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


section Site

variable {who : Player}
  {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite who}
  {sourceSite : setup.intendedModel.InformationSite who}
  {past : List (application setup timeouts leaks).PlayerEntry} {view : (application setup timeouts
    leaks).PlayerView}

omit [Fintype Player] [DecidableEq (CellTy Player L)] in
/-- Two intended histories of one intended site end at points their player
observes alike. -/
theorem sameView_of_site {x y : setup.intendedModel.InformationHistory who sourceSite.1}
    {p q : ProtocolState setup.program} (xState : x.1.state = some p)
    (yState : y.1.state = some q) :
    ProtocolState.observe who setup.program p = ProtocolState.observe who setup.program q := by
  have seen := ((setup.intended_info who x.1.trace).symm.trans x.2).trans
    ((setup.intended_info who y.1.trace).symm.trans y.2).symm
  rw [xState, yState] at seen
  exact Option.some.inj seen

variable (wellFormed : setup.WellFormed)
  {sequence : ℕ → setup.intendedModel.BehavioralAssessment} {n : ℕ}
  (forced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
    (initialDistribution
    setup) horizon
    scheduler who site.1)
  (decision : site.1 = some (past, view))
  (projected : sourceSite.1 = projectView setup timeouts leaks who site.1)
  (ownIntended : ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who site.1,
    RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who history.1.trace →
    OwnCompletionsIntended (timeouts := timeouts) (bounds := bounds) (horizon := horizon) (scheduler
      := scheduler)
      who history.1.trace)
  (mixed : (sequence n).IsFullyMixed)

omit [DecidableEq (CellTy Player L)] in
include wellFormed forced decision ownIntended in
/-- **A regular history of the site replays an intended history with an end
point.** -/
theorem replay_of_regular
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory
      who site.1)
    (regular : RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
      history.1.trace) :
    ∃ (control : (application setup timeouts leaks).Control) (replay :
      setup.intendedProtocol.History)
      (point : ProtocolState setup.program), history.1.state = some control ∧
      control.execution.observe (application setup timeouts leaks) who = view ∧
      intendedHistory? setup timeouts leaks bounds horizon scheduler history.1.trace = some replay ∧
      replay.state = some point := by
  have forcedState := forcedState_of_regular (timeouts := timeouts) wellFormed (sequence n) decision
    forced history
    regular (ownIntended history regular)
  obtain ⟨control, stateEq, viewEq⟩ := state_of_decision (timeouts := timeouts) history decision
  rw [stateEq] at forcedState
  obtain ⟨replay, replayed⟩ := intendedHistory?_isSome (timeouts := timeouts) (sequence n) who
    history.1.trace control
    stateEq forcedState regular (ownIntended history regular)
  obtain ⟨rank, point, ordered, decoded, _⟩ := forcedState
  refine ⟨control, replay, point, stateEq, viewEq, replayed, ?_⟩
  rw [intendedHistory?_state (timeouts := timeouts) history.1.trace replayed, stateEq, ← decoded]
  have exists_ordered : ∃ rank, control.execution.application.config.cut.IsPrefix rank :=
    ⟨rank, ordered⟩
  change decodedPoint setup _ = _
  unfold decodedPoint
  rw [dite_eq_left_of_eq_true (eq_true exists_ordered), show exists_ordered.choose = rank from
    EventOrder.Cut.IsPrefix.unique exists_ordered.choose_spec ordered]

/-- The class of regular histories of the site whose replay projection is a
given intended history. -/
abbrev ReplayClass (point : setup.intendedModel.InformationHistory who sourceSite.1) :=
  {history : (onePacketInformation setup timeouts leaks bounds horizon
    scheduler).InformationHistory who
      site.1 //
    RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who history.1.trace ∧
      replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
        projected
        history = point}

omit [DecidableEq (CellTy Player L)] in
include wellFormed forced ownIntended in
/-- A member of a replay class replays its intended history. -/
theorem replay_of_class {x : setup.intendedModel.InformationHistory who sourceSite.1}
    (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision projected
      x) :
    ∃ (control : (application setup timeouts leaks).Control) (point : ProtocolState setup.program),
      history.1.1.state = some control ∧
      control.execution.observe (application setup timeouts leaks) who = view ∧
      intendedHistory? setup timeouts leaks bounds horizon scheduler history.1.1.trace = some x.1 ∧
      x.1.state = some point := by
  obtain ⟨control, replay, point, stateEq, viewEq, replayed, pointEq⟩ :=
    replay_of_regular (timeouts := timeouts) wellFormed forced decision ownIntended history.1
      history.2.1
  have same := replayProjection_eq (timeouts := timeouts) decision projected history.1 replayed
  rw [history.2.2] at same
  subst same
  exact ⟨control, point, stateEq, viewEq, replayed, pointEq⟩

section Points

variable {x y : setup.intendedModel.InformationHistory who sourceSite.1}
  {p q : ProtocolState setup.program} (xState : x.1.state = some p)
  (yState : y.1.state = some q)

variable (view) in
/-- **The swap between the end points of two intended histories of a site**, at
the table of handles accepted at the native site. -/
def siteSwap : HiddenSwap setup.informationGraph :=
  HiddenSwap.ofPairs (betweenPairs (publicCellsAgree_of_observe (sameView_of_site xState yState))
      (commitmentCellsSucceed_of_intended wellFormed xState yState))
    (betweenHandlePairs setup p q view.application.publicView.accepted)

variable (covered : BindingFieldsCovered bounds)

variable (view) in
/-- The symmetry of the one-packet game given by the swap between two end points. -/
abbrev siteSymmetry :=
  onePacketSwapSymmetry (timeouts := timeouts) bounds (initialDistribution setup) horizon scheduler
    (siteSwap view wellFormed xState yState)
    (initialClosed_swapAllowed (siteSwap view wellFormed xState yState))
    (bounded_betweenHandlePairs _ _ covered)
    (EventGraph.ValueSwap.ofPairs_expiryFixed _)

variable {event : setup.informationGraph.EventId}
  (turn : view.application.publicView.ownTurn? who = some event)

include forced ownIntended turn in
/-- **Histories replaying `x` are guarded** by the swap toward `y`. -/
theorem siteGuard (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n)
  decision projected x) :
    SwapGuardState setup timeouts (siteSwap view wellFormed xState yState)
      (swapAllowed (siteSwap view wellFormed xState yState)) history.1.1.state := by
  obtain ⟨control, point, stateEq, viewEq, replayed, pointEq⟩ :=
    replay_of_class (timeouts := timeouts) wellFormed forced decision projected ownIntended history
  rw [xState] at pointEq
  cases pointEq
  obtain ⟨⟨⟨state, trace⟩, info⟩, member⟩ := history
  change state = some control at stateEq
  subst stateEq
  refine swapGuardState_of_replay (timeouts := timeouts) wellFormed xState yState who
    (sameView_of_site xState yState)
    trace replayed ?_ (table := view.application.publicView.accepted)
    (by rw [← viewEq]; rfl)
  have ownTurn : control.execution.application.publicView.ownTurn? who = some event := by
    rw [← viewEq] at turn
    exact turn
  exact readyOwn_of_ownTurn _ ownTurn

/-- **The image of a history replaying `x` is at the site.** -/
theorem siteImage_info
    (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision projected
      x) :
    (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
      ((siteSymmetry (timeouts := timeouts) view wellFormed xState yState covered).mapHistory
        history.1.1
        (siteGuard (timeouts := timeouts) wellFormed forced decision projected ownIntended xState
          yState turn
          history)).trace = site.1 := by
  have guarded := siteGuard (timeouts := timeouts) wellFormed forced decision projected ownIntended
    xState yState turn
    history
  obtain ⟨control, point, stateEq, viewEq, replayed, pointEq⟩ :=
    replay_of_class (timeouts := timeouts) wellFormed forced decision projected ownIntended history
  rw [xState] at pointEq
  cases pointEq
  obtain ⟨⟨⟨state, trace⟩, info⟩, member⟩ := history
  change state = some control at stateEq
  subst stateEq
  have owned : ∀ field handle, view.application.publicView.accepted field = some handle →
      ∃ payload, setup.informationGraph.layout field = .binding handle.1 payload := by
    intro field handle accepted
    rw [← viewEq] at accepted
    exact accepted_owner_of_trace (timeouts := timeouts) trace accepted
  have fixes := fixes_between_of_visible (publicAgree := publicCellsAgree_of_observe
    (sameView_of_site xState yState))
    (succeed := commitmentCellsSucceed_of_intended wellFormed xState yState)
    (visibleCellsAgree_of_observe (sameView_of_site xState yState)) owned
  exact (infoOf_mapTrace_of_fixes (timeouts := timeouts) _ _ _
    (EventGraph.ValueSwap.ofPairs_expiryFixed _) fixes ⟨some control, trace⟩ guarded
    (info.trans decision)).trans decision.symm

include mixed in
/-- **The image of a history replaying `x` is regular and replays `y`.** -/
theorem siteImage_class
    (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision projected
      x) :
    RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        ((siteSymmetry (timeouts := timeouts) view wellFormed xState yState covered).mapHistory
          history.1.1
          (siteGuard (timeouts := timeouts) wellFormed forced decision projected ownIntended xState
            yState turn
            history)).trace ∧
      replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
        projected
        ⟨_, siteImage_info (timeouts := timeouts) wellFormed forced decision projected ownIntended
          xState yState
          covered turn history⟩ = y := by
  have guarded := siteGuard (timeouts := timeouts) wellFormed forced decision projected ownIntended
    xState yState turn
    history
  have info := siteImage_info (timeouts := timeouts) wellFormed forced decision projected
    ownIntended xState yState
    covered turn history
  obtain ⟨control, point, stateEq, viewEq, replayed, pointEq⟩ :=
    replay_of_class (timeouts := timeouts) wellFormed forced decision projected ownIntended history
  rw [xState] at pointEq
  cases pointEq
  have sameView := sameView_of_site xState yState
  have sameLength := setup.intendedProtocol_length_eq_of_observe xState yState who sameView
  obtain ⟨⟨⟨state, trace⟩, member⟩, _⟩ := history
  change state = some control at stateEq
  subst stateEq
  have ownTurn : (control.execution.observe (application setup timeouts leaks)
      who).application.publicView.ownTurn? who = some event := by
    rw [viewEq]
    exact turn
  refine ⟨regularTrace_mapTrace (timeouts := timeouts) wellFormed xState yState sameLength _
    (initialClosed_swapAllowed (siteSwap view wellFormed xState yState))
    (bounded_betweenHandlePairs _ _ covered) mixed who trace guarded replayed ownTurn, ?_⟩
  apply Subtype.ext
  exact replayProjection_eq (timeouts := timeouts) decision projected _
    (intendedHistory?_mapTrace_full (timeouts := timeouts) wellFormed xState yState sameLength _
      (initialClosed_swapAllowed (siteSwap view wellFormed xState yState))
      (bounded_betweenHandlePairs _ _ covered) trace guarded replayed)

include mixed in
/-- **The map of the histories replaying `x` to those replaying `y`.** -/
def siteMap (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision
  projected x) :
    ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision projected y :=
  ⟨⟨_, siteImage_info (timeouts := timeouts) wellFormed forced decision projected ownIntended xState
    yState covered
      turn history⟩,
    siteImage_class (timeouts := timeouts) wellFormed forced decision projected ownIntended mixed
        xState yState covered
      turn history⟩


include forced ownIntended mixed turn in
/-- **The swap between two end points exchanges their replay classes.** -/
theorem siteMap_siteMap
    (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision projected
      x) :
    siteMap (timeouts := timeouts) wellFormed forced decision projected ownIntended mixed yState
      xState covered turn
      (siteMap (timeouts := timeouts) wellFormed forced decision projected ownIntended mixed xState
        yState covered turn
        history) = history := by
  apply Subtype.ext
  apply Subtype.ext
  exact mapHistory_mapHistory_of_swap_eq (timeouts := timeouts)
    (hiddenSwap_between_comm view.application.publicView.accepted) _ _
    (EventGraph.ValueSwap.ofPairs_expiryFixed _) _ _
    (EventGraph.ValueSwap.ofPairs_expiryFixed _) history.1.1 _ _


open Classical in
omit [DecidableEq (CellTy Player L)] in
include wellFormed forced ownIntended mixed xState yState covered turn in
/-- **Two end points have the same fiber.** The regular histories of the site
replaying `x` and those replaying `y` have the same total operational weight. -/
theorem fiber_sum_eq_of_points
    {profiles : ℕ → ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
    {steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence profiles who}
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1)]
    [DecidableEq (setup.intendedModel.InformationHistory who sourceSite.1)] :
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
          projected
          history = x,
      operationalWeight setup timeouts leaks who (steps.mass n)
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
          projected
          history = y,
      operationalWeight setup timeouts leaks who (steps.mass n)
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) := by
  classical
  exact fiber_sum_eq_of_swap (timeouts := timeouts) (steps := steps) _ x y
    { toFun := siteMap (timeouts := timeouts) wellFormed forced decision projected ownIntended mixed
        xState yState
        covered turn
      invFun := siteMap (timeouts := timeouts) wellFormed forced decision projected ownIntended
        mixed yState xState
        covered turn
      left_inv := siteMap_siteMap (timeouts := timeouts) wellFormed forced decision projected
        ownIntended mixed xState
        yState covered turn
      right_inv := siteMap_siteMap (timeouts := timeouts) wellFormed forced decision projected
        ownIntended mixed yState
        xState covered turn }
    (fun history => operationalRecord_mapTrace (timeouts := timeouts) _ _ _
      (EventGraph.ValueSwap.ofPairs_expiryFixed _) history.1.1.trace _)

end Points

omit [DecidableEq (CellTy Player L)] in
include wellFormed forced ownIntended in
/-- Once some regular history of the site replays an intended history, every
intended history of the intended site has an end point. -/
theorem pointed_of_class {x : setup.intendedModel.InformationHistory who sourceSite.1}
    (history : ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision projected
      x)
    (other : setup.intendedModel.InformationHistory who sourceSite.1) :
    ∃ point, other.1.state = some point := by
  obtain ⟨_, point, _, _, _, pointEq⟩ :=
    replay_of_class (timeouts := timeouts) wellFormed forced decision projected ownIntended history
  have seen := ((setup.intended_info who x.1.trace).symm.trans x.2).trans
    ((setup.intended_info who other.1.trace).symm.trans other.2).symm
  rw [pointEq] at seen
  cases otherState : other.1.state with
  | none =>
      rw [otherState] at seen
      cases seen
  | some found => exact ⟨found, rfl⟩

variable {event : setup.informationGraph.EventId}
  (turn : view.application.publicView.ownTurn? who = some event)

open Classical in
omit [DecidableEq (CellTy Player L)] in
include wellFormed forced ownIntended mixed turn in
/-- **Common fibers from the swap between two points.** At an own-turn forced
decision site whose regular histories replay intended histories, if the message
bounds cover every binding field, then the regular histories replaying any two
intended histories of the site have the same total operational weight. -/
theorem fiber_sum_eq_between
    {profiles : ℕ → ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player}
    {steps : OperationalSteps setup timeouts leaks bounds horizon scheduler sequence profiles who}
    [Fintype ((onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1)]
    [DecidableEq (setup.intendedModel.InformationHistory who sourceSite.1)]
    (covered : BindingFieldsCovered bounds)
    (x y : setup.intendedModel.InformationHistory who sourceSite.1) :
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
          projected
          history = x,
      operationalWeight setup timeouts leaks who (steps.mass n)
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
          projected
          history = y,
      operationalWeight setup timeouts leaks who (steps.mass n)
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) := by
  have between : ∀ (first second : setup.intendedModel.InformationHistory who sourceSite.1),
      Nonempty (ReplayClass (timeouts := timeouts) (sequence := sequence) (n := n) decision
        projected first) →
      ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
          history.1.trace ∧
          replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
            projected history = first,
        operationalWeight setup timeouts leaks who (steps.mass n)
          (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) =
      ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
          history.1.trace ∧
          replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site decision
            projected history = second,
        operationalWeight setup timeouts leaks who (steps.mass n)
          (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace) := by
    classical
    rintro first second ⟨member⟩
    obtain ⟨p, firstState⟩ :=
      pointed_of_class (timeouts := timeouts) wellFormed forced decision projected ownIntended
        member first
    obtain ⟨q, secondState⟩ :=
      pointed_of_class (timeouts := timeouts) wellFormed forced decision projected ownIntended
        member second
    exact fiber_sum_eq_of_points (timeouts := timeouts) wellFormed forced decision projected
      ownIntended mixed
      firstState secondState covered turn
  by_cases firstMember : Nonempty (ReplayClass (timeouts := timeouts) (sequence := sequence) (n :=
    n) decision
      projected x)
  · exact between x y firstMember
  by_cases secondMember : Nonempty (ReplayClass (timeouts := timeouts) (sequence := sequence) (n :=
    n) decision
      projected y)
  · exact (between y x secondMember).symm
  rw [Finset.sum_eq_zero fun history member =>
      absurd ⟨⟨history, (Finset.mem_filter.mp member).2⟩⟩ firstMember,
    Finset.sum_eq_zero fun history member =>
      absurd ⟨⟨history, (Finset.mem_filter.mp member).2⟩⟩ secondMember]

end Site


end Vegas
