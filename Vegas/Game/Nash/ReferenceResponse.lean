module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.FixedExit
public import Vegas.Game.OnePacket.AssessmentFidelity
public import Vegas.Game.OnePacket.History.OwnSubmissions
public import Vegas.Game.OnePacket.Raw.InputValues
public import Vegas.Game.OnePacket.Delivery.Fidelity
public import Vegas.Ledger.Client.TurnActionDistribution

@[expose] public section

/-! # The reference response at a timely first activation -/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- A first activation at a pending event has turn index zero in the
first-turn reference. -/
theorem FirstActivation.turnIndex_eq_zero {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (first : FirstActivation setup timeouts leaks who (some (past, view)))
    {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who (some (past, view)) = some event) :
    turnIndex timeouts leaks who event past view = some 0 := by
  obtain ⟨firstPast, firstView, firstEvent, inputEq, firstPending, noPrior⟩ := first
  cases Option.some.inj inputEq
  rw [pending] at firstPending
  cases Option.some.inj firstPending
  have turn := (pendingEvent_spec pending).1
  unfold turnIndex
  rw [ite_eq_left turn]
  congr 1
  rw [List.countP_eq_zero]
  intro entry member selected
  have earlier : entry.beforeView.application.publicView.ownTurn? who = some event :=
    of_decide_eq_true selected
  exact noPrior entry member earlier

/-- The compiled graph law at a ready owner event decodes to the owner's
source response law at the actual source prefix. -/
theorem actionDistribution_map_decode_of_prefix
    (profile : BehavioralProfile setup.program) {rank : Nat}
    {config : setup.informationGraph.Config} (ordered : config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank config = some point)
    (event : setup.informationGraph.EventId) (ready : config.cut.Ready event)
    (who : Player) (owned : setup.informationGraph.actor? event = some who)
    (active : who ∉ config.disqualified) :
    (EventGraph.actionDistribution (compileEventProfile setup.program profile) config event).map
        (decodeEventAction setup.program event) =
      (profile who).protocolAction setup.program
        (ProtocolState.observe who setup.program point) := by
  have readyPrefix : config.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => config.cut.mem_completed_iff_lt_of_ready ready⟩
  have atRank : event.val = rank := readyPrefix.unique ordered
  change decodeSourcePrefix? setup.program _ _ _ _ rank config.store
    (decodeHistory setup.program config.history) config.disqualifications = some point at decoded
  have read := decodeViewPrefix?_eq_observe who rank setup.program _ _ _ _
    config.store (decodeHistory setup.program config.history) config.disqualifications point decoded
  rw [← decodeViewPrefix?_playerStore (graph := setup.informationGraph)] at read
  have law := compilePolicyTable_map_decodeEventAction who setup.program _ _ (profile who)
    event (setup.informationGraph.playerStore who config.store) config.disqualifications
    (decodeHistory setup.program config.history who) _
    ((eventOwner?_eq_actor setup.program event).trans owned) active (atRank.symm ▸ read)
  rw [EventGraph.actionDistribution_of_actor _ _ owned, dite_eq_right active]
  exact law

/-- **At a first turn the first-turn policy sends the canonical packet** for the choice of the
source policy at the player's view of the program. -/
theorem compiledTurnPolicy_of_first (profile : BehavioralProfile setup.program)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (current : (application setup timeouts leaks).Execution) {who : Player}
    {event : setup.informationGraph.EventId} {point : ProtocolState setup.program}
    (decoded : decodedPoint setup current.application.config = some point)
    (active : who ∉ current.application.config.disqualified)
    (first : turnIndex timeouts leaks who event (current.logs who)
      (current.observe (application setup timeouts leaks) who) = some 0)
    (fresh : eventRecorded timeouts leaks (current.logs who) event = false)
    (fits : current.application.publicView.InclusionFitsDeadline timeouts bound event) :
    compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming profile who (current.logs who)
          (current.observe (application setup timeouts leaks) who) =
      ((profile who).protocolAction setup.program
        (ProtocolState.observe who setup.program point)).map
          (choiceResponse setup timeouts leaks who (current.logs who)
            (current.observe (application setup timeouts leaks) who) event) := by
  obtain ⟨rank, ordered, read⟩ := decodedPoint_isPrefix decoded
  obtain ⟨ready, owned⟩ := PublicView.ownTurn?_spec _ who event (turnIndex_eq_zero_iff.mp first).1
  rw [← actionDistribution_map_decode_of_prefix profile ordered point read event
    ((current.application.publicView_eventReady event).mp ready) who owned active, PMF.map_comp]
  refine (turnPolicy_first_actionDistribution timeouts leaks
    (compileEventProfile setup.program profile) bound turns who current event first owned fresh
      fits).trans (map_congr_on_support _ fun action _ => ?_)
  cases read : decodeEventAction setup.program event action with
  | none =>
      have owner := decodeEventAction_owner setup.program event action
      rw [read, Option.map_none, eventOwner?_eq_actor, owned] at owner
      cases owner
  | some sourceAction =>
      simp only [Function.comp_def, choiceResponse, read, Option.bind_some,
        encodeEventAction?_decodeEventAction_eq_some setup.program event action sourceAction read]

/-- The same response law is used by the first-turn client and the
assessment's canonical prescription at a timely, fresh intended activation.
The client is recovered against its own past responses. -/
theorem firstTurn_client_eq_honestResponse
    (intended : setup.intendedModel.BehavioralAssessment)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (current : (application setup timeouts leaks).Execution) (who : Player)
    (event : setup.informationGraph.EventId) (rank : Nat)
    (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (first : FirstActivation setup timeouts leaks who
      (some (current.logs who, current.observe (application setup timeouts leaks) who)))
    (pending : pendingEvent setup timeouts leaks who
      (some (current.logs who, current.observe (application setup timeouts leaks) who)) =
        some event)
    (fits : current.application.publicView.InclusionFitsDeadline timeouts bound event) :
    let admission := CommitmentInterface.values setup.program
    let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
      (setup.intendedSourceProfile admission intended.strategy))
    let timing := firstTurnTiming
    (compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who).Consistent (current.logs who) →
    compiledClient setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who (current.logs who)
        (current.observe (application setup timeouts leaks) who) =
      honestResponse setup timeouts leaks intended who (current.logs who)
        (current.observe (application setup timeouts leaks) who) := by
  intro admission source timing consistent
  have ⟨turn, _, _, fresh⟩ := pendingEvent_spec pending
  have here := (decodedPoint_eq_of_isPrefix ordered).trans decoded
  have active : who ∉ current.application.config.disqualified := by
    rw [disqualified_eq_empty_of_decodedIntended here intendedPoint]
    exact Finset.notMem_empty who
  have sourceLaw :
      (source who).protocolAction setup.program (ProtocolState.observe who setup.program point) =
        asIfHonestProfile setup timeouts leaks intended who (some (current.logs who,
          current.observe (application setup timeouts leaks) who)) := by
    rw [asIfHonestProfile_observe setup timeouts leaks intended who current rank ordered point
      decoded]
    refine (setup.protocolAction_normalizeDisclosureProfile admission _
      (decodedPoint_staticAt here)
      (ProtocolState.intendedFor_of_intended who _ _ intendedPoint)).trans ?_
    simp only [Setup.intendedSourceProfile, PMF.map_comp]
    rfl
  unfold compiledTurnPolicy at consistent
  rw [compiledClient, Ledger.clientPolicy, ReactiveApplication.Policy.recover_eq _ _ _ _ consistent]
  refine (compiledTurnPolicy_of_first source bound turns current here active
    (first.turnIndex_eq_zero pending) fresh fits).trans ?_
  rw [honestResponse_of_turn turn, sourceLaw]

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {builder : (application setup timeouts leaks).Builder}

local notation "initial" => initialDistribution setup
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "model" => onePacketModel setup timeouts leaks bounds (initialDistribution setup)
  horizon builder

private theorem firstTurnOnePacketProfile_eq_honestChoice_at_first
    (intended : setup.intendedModel.BehavioralAssessment)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    {who : Player}
    {remaining : Nat} (current : (application setup timeouts leaks).Execution)
    (trace : ((menu).protocol initial horizon builder).Trace
      (some ⟨remaining, some who, current⟩))
    (event : setup.informationGraph.EventId) (rank : Nat)
    (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (first : FirstActivation setup timeouts leaks who
      (some (current.logs who, current.observe (application setup timeouts leaks) who)))
    (pending : pendingEvent setup timeouts leaks who
      (some (current.logs who, current.observe (application setup timeouts leaks) who)) =
      some event)
    (fits : current.application.publicView.InclusionFitsDeadline timeouts bound event) :
    let admission := CommitmentInterface.values setup.program
    let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
      (setup.intendedSourceProfile admission intended.strategy))
    let timing := firstTurnTiming
    (compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who).Consistent (current.logs who) →
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (builder := builder)
      bound turns intended.strategy who
        (some (current.logs who, current.observe (application setup timeouts leaks) who)) =
      honestChoice setup timeouts leaks bounds initial horizon builder intended who
        (some (current.logs who, current.observe (application setup timeouts leaks) who)) := by
  intro admission source timing consistent
  let past := current.logs who
  let view := current.observe (application setup timeouts leaks) who
  let client := compiledClient setup setup.informationDependencies timeouts.duration leaks
    bound turns timing source who
  have response := firstTurn_client_eq_honestResponse intended bound turns current who event rank
    ordered point decoded intendedPoint first pending fits
    consistent
  have allowed := onePacketMenu_admits_client (bounds := bounds) (bound := bound) covered
    (candidateValues_initial (setup := setup) coversInputs) capacity timing source who
      ⟨remaining, some who, current⟩ trace rfl
  change (menu).restrictPolicy initial horizon builder who client (some (past, view)) =
    honestChoice setup timeouts leaks bounds initial horizon builder intended who
      (some (past, view))
  apply pmf_map_injective Subtype.val_injective
  rw [(menu).restrictPolicy_map_val initial horizon builder who client past view allowed]
  change (client past view).map some = _
  rw [show client past view = honestResponse setup timeouts leaks intended who past view from
    response]
  simp only [honestChoice, PMF.map_comp]
  apply map_congr_on_support
  intro action supported
  have offered := allowed action (response.symm ▸ supported)
  change action ∈ bounds.onePacketActions timeouts leaks who past view at offered
  simp only [Function.comp_def, responseChoice, dite_eq_left offered]

/-- A timely intended activation uses the canonical law whenever its owner followed the client. -/
theorem firstTurnOnePacket_eq_honestChoice_of_consistent_recall
    (intended : setup.intendedModel.BehavioralAssessment)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon builder delay)
    (meets : MeetsDeadlines timeouts delay bound) (turns : Nat)
    (history : ((menu).protocol initial horizon builder).History)
    (who : Player)
    {remaining : Nat} {current : (application setup timeouts leaks).Execution}
    (state : history.state = some ⟨remaining, some who, current⟩)
    (rank : Nat) (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (nonlate : ¬ LateDelivery setup timeouts leaks who ((model).infoOf who history.trace)) :
    let admission := CommitmentInterface.values setup.program
    let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
      (setup.intendedSourceProfile admission intended.strategy))
    (compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      firstTurnTiming source who).Consistent (current.logs who) →
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (builder := builder)
      bound turns intended.strategy who ((model).infoOf who history.trace) =
      honestChoice setup timeouts leaks bounds initial horizon builder intended who
        ((model).infoOf who history.trace) := by
  intro admission source consistent
  let app := application setup timeouts leaks
  let control : app.Control := ⟨remaining, some who, current⟩
  let info := some (current.logs who, current.observe app who)
  have trace : ((menu).protocol initial horizon builder).Trace (some control) :=
    state ▸ history.trace
  have observed : (model).infoOf who history.trace = info := by
    rw [onePacket_infoOf, state]
    simp [ReactiveApplication.observe, info, app]
  have decodedHere := (decodedPoint_eq_of_isPrefix ordered).trans decoded
  by_cases pending : pendingEvent setup timeouts leaks who info = none
  · let _ := onePacket_choice_subsingleton_of_no_pending trace
      (by
        rw [disqualified_eq_empty_of_decodedIntended decodedHere intendedPoint]
        exact Finset.notMem_empty who) pending
    rw [observed]
    let choice := silenceChoice setup timeouts leaks bounds initial horizon builder who info
    exact (eq_pure_of_subsingleton _ choice).trans (eq_pure_of_subsingleton _ choice).symm
  have ⟨event, hasPending⟩ := Option.ne_none_iff_exists'.mp pending
  have noLate : ¬ LateDelivery setup timeouts leaks who info := observed ▸ nonlate
  have first := (firstActivation_or_lateDelivery hasPending).resolve_right noLate
  have atTurn := (pendingEvent_spec hasPending).1
  have never : ∀ entry ∈ current.logs who, ¬ ActivatedAt setup timeouts leaks who event entry :=
    (turnIndex_eq_zero_iff.mp (first.turnIndex_eq_zero hasPending)).2
  have fits := firstActivation_inclusionFits setup timeouts leaks bounds horizon builder delay
    bound opportunity meets trace rfl event atTurn never
  rw [observed]
  exact firstTurnOnePacketProfile_eq_honestChoice_at_first intended covered coversInputs capacity
    bound turns current trace event rank ordered point decoded intendedPoint first hasPending fits
    consistent

/-- Fidelity determines the entire active response law at a nonlate intended history. -/
theorem OnePacketAssessmentFidelity.honestChoice_eq_of_intended
    {intended : setup.intendedModel.BehavioralAssessment} {onLedger : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon builder
      intended onLedger)
    (history : ((menu).protocol initial horizon builder).History)
    (running : ¬ ((menu).protocol initial horizon builder).terminal history.state)
    (who : Player)
    {remaining : Nat} {current : (application setup timeouts leaks).Execution}
    (state : history.state = some ⟨remaining, some who, current⟩)
    (point : ProtocolState setup.program)
    (decodedHere : decodedPoint setup current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (nonlate : ¬ LateDelivery setup timeouts leaks who ((model).infoOf who history.trace)) :
    honestChoice setup timeouts leaks bounds initial horizon builder intended who
        ((model).infoOf who history.trace) =
      onLedger.strategy who ((model).infoOf who history.trace) := by
  let app := application setup timeouts leaks
  let control : app.Control := ⟨remaining, some who, current⟩
  let info := some (current.logs who, current.observe app who)
  have trace : ((menu).protocol initial horizon builder).Trace (some control) :=
    state ▸ history.trace
  have observed : (model).infoOf who history.trace = info := by
    rw [onePacket_infoOf, state]
    simp [ReactiveApplication.observe, info, app]
  by_cases pending : pendingEvent setup timeouts leaks who info = none
  · let _ := onePacket_choice_subsingleton_of_no_pending trace
      (by
        rw [disqualified_eq_empty_of_decodedIntended decodedHere intendedPoint]
        exact Finset.notMem_empty who) pending
    rw [observed]
    let choice := silenceChoice setup timeouts leaks bounds initial horizon builder who info
    exact (eq_pure_of_subsingleton _ choice).trans (eq_pure_of_subsingleton _ choice).symm
  have ⟨event, hasPending⟩ := Option.ne_none_iff_exists'.mp pending
  have noLate : ¬ LateDelivery setup timeouts leaks who info := observed ▸ nonlate
  have first := (firstActivation_or_lateDelivery hasPending).resolve_right noLate
  obtain ⟨_, turn⟩ := Ends.exists_atTurn (.whole fidelity.wellFormed) ⟨state⟩ decodedHere
    intendedPoint (observed ▸ hasPending)
  obtain ⟨source, _, programTurn⟩ := turn.exists_programTurn
  obtain ⟨site, siteAt⟩ := (model).exists_informationSite_of_active who history running
    (by rw [state]; rfl)
  rw [← siteAt] at programTurn ⊢
  exact (fidelity.strategy source site programTurn ((siteAt.trans observed).symm ▸ first)).symm

end Vegas
