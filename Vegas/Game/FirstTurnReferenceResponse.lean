module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.TurnClientActionDistribution
public import Vegas.Game.OnePacket.Choice.PrescribedSupport
public import Vegas.Game.IntendedAuthenticOpening
public import Vegas.Game.SourceDebtObservation
public import Vegas.Game.FixedExitNash
public import Vegas.Game.OnePacket.Incentives.AssessmentFidelity
public import Vegas.Game.OnePacket.Incentives.MainActivationRegularity
public import Vegas.Game.OnePacket.Beliefs.ProjectedDecision
public import Interaction.ReactivePrefixInvariant

@[expose] public section

/-! # The reference response at a timely first activation -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- At a fresh first turn, a recovered client implements the canonical action
law if the inclusion bound fits the deadline and its own recall follows the
client. -/
theorem firstTurn_client_actionDistribution (reference : graph.BehavioralProfile)
    (bound : graph.EventId → Nat) (turns : Nat) (owner : Player)
    (current : (app).Execution) (event : graph.EventId)
    (first : turnIndex timeouts leaks owner event (current.logs owner)
      (current.observe (app) owner) = some 0)
    (owned : graph.actor? event = some owner)
    (fresh : eventRecorded timeouts leaks (current.logs owner) event = false)
    (fits : current.application.publicView.InclusionFitsDeadline timeouts bound event)
    (consistent : (turnPolicy timeouts leaks bound turns (EventGraphRuntime.firstTurnTiming
      graph turns)
      reference owner).Consistent (current.logs owner)) :
    clientPolicy timeouts leaks bound turns (EventGraphRuntime.firstTurnTiming graph turns)
        reference owner
        (current.logs owner) (current.observe (app) owner) =
      (EventGraph.actionDistribution reference current.application.config event).map
        (canonicalServiceDecision timeouts leaks owner (current.logs owner)
          (current.observe (app) owner) event) := by
  rw [clientPolicy, ReactiveApplication.Policy.recover_eq _ _ _ _ consistent,
    turnPolicy_first owned first]
  have opportunity : referenceOpportunity timeouts leaks bound reference owner event
      (current.logs owner) (current.observe (app) owner) =
    referencePolicy timeouts leaks reference owner (current.logs owner)
        (current.observe (app) owner) := by
    change (if eventRecorded timeouts leaks (current.logs owner) event then
        (app).silentPolicy (current.logs owner) (current.observe (app) owner)
      else if current.application.publicView.InclusionFitsDeadline timeouts bound event then _
      else (app).silentPolicy (current.logs owner) (current.observe (app) owner)) = _
    simp only [fresh, Bool.false_eq_true, ite_false, ite_eq_left fits]
    conv_rhs => rw [← PMF.bind_pure (referencePolicy timeouts leaks reference owner
      (current.logs owner) (current.observe (app) owner))]
    apply bind_congr_on_support
    intro response _
    by_cases silent : response.transmission = none
    · cases response
      cases silent
      rfl
    · exact ite_eq_right silent
  rw [opportunity, referencePolicy_actionDistribution timeouts leaks reference owner current event
    (turnIndex_eq_zero_iff.mp first).1 owned]

end Vegas.EventGraphRuntime

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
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
    (decoded : sourceServicePrefix? setup rank config = some point)
    (event : setup.informationGraph.EventId) (ready : config.cut.Ready event)
    (who : Player) (owned : setup.informationGraph.actor? event = some who)
    (active : who ∉ config.defaulted) :
    (EventGraph.actionDistribution (compileEventProfile setup.program profile) config event).map
        (decodeEventAction setup.program event) =
      (profile who).protocolAction setup.program
        (ProtocolState.observe who setup.program point) := by
  have readyPrefix : config.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => config.cut.mem_completed_iff_lt_of_ready ready⟩
  have atRank : event.val = rank := readyPrefix.unique ordered
  change decodeSourcePrefix? setup.program _ _ _ _ rank config.store
    (decodeHistory setup.program config.history) config.defaults = some point at decoded
  have read := decodeViewPrefix?_eq_observe who rank setup.program _ _ _ _
    config.store (decodeHistory setup.program config.history) config.defaults point decoded
  rw [← decodeViewPrefix?_playerStore (graph := setup.informationGraph)] at read
  have law := compilePolicyTable_map_decodeEventAction who setup.program _ _ (profile who)
    event (setup.informationGraph.playerStore who config.store) config.defaults
    (decodeHistory setup.program config.history who) _
    ((eventOwner?_eq_actor setup.program event).trans owned) active (atRank.symm ▸ read)
  rw [EventGraph.actionDistribution_of_actor _ _ owned, dite_eq_right active]
  exact law

/-- The same response law is used by the first-turn client and the
assessment's canonical prescription at a timely, fresh intended callback.
The client is recovered against its own past responses. -/
theorem firstTurn_client_eq_honestResponse
    (intended : setup.intendedModel.BehavioralAssessment)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (current : (application setup timeouts leaks).Execution) (who : Player)
    (event : setup.informationGraph.EventId) (rank : Nat)
    (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank current.application.config = some point)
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
    let timing := firstTurnTiming setup turns
    (serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who).Consistent (current.logs who) →
    serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who (current.logs who)
        (current.observe (application setup timeouts leaks) who) =
      honestResponse setup timeouts leaks intended who (current.logs who)
        (current.observe (application setup timeouts leaks) who) := by
  intro admission source timing consistent
  let view := current.observe (application setup timeouts leaks) who
  have ⟨turn, ready, owned, fresh⟩ := pendingEvent_spec pending
  have normalized : source = setup.intendedOpeningProfile intended.strategy := by
    funext player
    dsimp only [source, Setup.intendedOpeningProfile, BehavioralPolicy.authenticOpening,
      normalizeDisclosureProfile, normalizeDisclosureProfileFrom,
      BehavioralPolicy.normalizeDisclosures]
    rw [BehavioralPolicy.forceDisclose_eq_of_disclosing _ _
      (setup.intendedSourceProfile_disclosing admission intended.strategy player)]
  have active : who ∉ current.application.config.defaulted := by
    rw [defaulted_eq_empty_of_decodedIntended
      ((decodedPoint_eq_of_isPrefix ordered).trans decoded) intendedPoint]
    exact Finset.notMem_empty who
  have sourceLaw :
      (source who).protocolAction setup.program (ProtocolState.observe who setup.program point) =
        asIfHonestProfile setup timeouts leaks intended who (some (current.logs who, view)) := by
    rw [normalized, asIfHonestProfile_observe setup timeouts leaks intended who current rank
      ordered point decoded]
    unfold Setup.intendedOpeningProfile
    rw [BehavioralPolicy.protocolAction_authenticOpening _ _
      (setup.intendedSourceProfile_disclosing admission intended.strategy who) point
      (decodedPoint_staticAt ((decodedPoint_eq_of_isPrefix ordered).trans decoded)) intendedPoint]
    change BehavioralPolicy.protocolAction setup.program
      (BehavioralPolicy.fromProtocol setup.program admission
        (fun v => setup.intendedSourceProfile admission intended.strategy who (some v)))
      (ProtocolState.observe who setup.program point) = _
    rw [BehavioralPolicy.protocolAction_fromProtocol]
    simp only [Setup.intendedSourceProfile, PMF.map_comp]
    rfl
  let graphLaw := EventGraph.actionDistribution (compileEventProfile setup.program source)
    current.application.config event
  let realize := canonicalServiceDecision timeouts leaks who (current.logs who) view event
  have graphDecode : graphLaw.map (decodeEventAction setup.program event) =
      asIfHonestProfile setup timeouts leaks intended who (some (current.logs who, view)) :=
    (actionDistribution_map_decode_of_prefix source ordered point decoded event
      ((current.application.publicView_eventReady event).mp ready) who owned active).trans sourceLaw
  have referenceLaw := firstTurn_client_actionDistribution
    (compileEventProfile setup.program source) bound turns who current event
    (first.turnIndex_eq_zero pending) owned fresh fits consistent
  trans graphLaw.map realize
  · exact referenceLaw
  unfold honestResponse
  rw [turn, ← graphDecode]
  simp only [PMF.map_comp]
  apply map_congr_on_support
  intro action _
  cases read : decodeEventAction setup.program event action with
  | none =>
    have owner := decodeEventAction_owner setup.program event action
    rw [read, Option.map_none, eventOwner?_eq_actor, owned] at owner
    cases owner
  | some sourceAction =>
    simp only [Function.comp_def, read, Option.bind_some,
      encodeEventAction?_decodeEventAction_eq_some setup.program event action sourceAction read,
      realize, view]

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "initial" => initialDistribution setup
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "model" => onePacketModel setup timeouts leaks bounds (initialDistribution setup)
  horizon scheduler

private theorem firstTurnOnePacketProfile_eq_honestChoice_at_first
    (intended : setup.intendedModel.BehavioralAssessment)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    {who : Player}
    {remaining : Nat} (current : (application setup timeouts leaks).Execution)
    (trace : ((menu).protocol initial horizon scheduler).Trace
      (some ⟨remaining, some who, current⟩))
    (event : setup.informationGraph.EventId) (rank : Nat)
    (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank current.application.config = some point)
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
    let timing := firstTurnTiming setup turns
    (serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who).Consistent (current.logs who) →
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (scheduler := scheduler)
      bound turns intended.strategy who
        (some (current.logs who, current.observe (application setup timeouts leaks) who)) =
      honestChoice setup timeouts leaks bounds initial horizon scheduler intended who
        (some (current.logs who, current.observe (application setup timeouts leaks) who)) := by
  intro admission source timing consistent
  let past := current.logs who
  let view := current.observe (application setup timeouts leaks) who
  let client := serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks
    bound turns timing source who
  have response := firstTurn_client_eq_honestResponse intended bound turns current who event rank
    ordered point decoded intendedPoint first pending fits
    consistent
  have allowed := onePacketMenu_admits_client (bounds := bounds) (bound := bound) covered
    (candidateValues_initial (setup := setup) coversInputs) capacity timing source who
      ⟨remaining, some who, current⟩ trace rfl
  change (menu).restrictPolicy initial horizon scheduler who client (some (past, view)) =
    honestChoice setup timeouts leaks bounds initial horizon scheduler intended who
      (some (past, view))
  apply pmf_map_injective Subtype.val_injective
  rw [(menu).restrictPolicy_map_val initial horizon scheduler who client past view allowed]
  change (client past view).map some = _
  rw [show client past view = honestResponse setup timeouts leaks intended who past view from
    response]
  simp only [honestChoice, PMF.map_comp]
  apply map_congr_on_support
  intro action supported
  have offered := allowed action (response.symm ▸ supported)
  change action ∈ bounds.onePacketActions timeouts leaks who past view at offered
  simp only [Function.comp_def, responseChoice, dite_eq_left offered]

/-- The first-turn Nash reference and a faithful one-packet assessment
agree at a genuine first decision of an intended prefix whenever the
reference player's own recall is consistent. -/
theorem firstTurnOnePacketProfile_eq_at_realization
    {intended : setup.intendedModel.BehavioralAssessment} {native : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      intended native)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    {who : Player} (sourceSite : setup.intendedModel.InformationSite who)
    (site : (model).InformationSite who)
    (realization : SourceDecisionRealization setup timeouts leaks bounds horizon scheduler
      sourceSite site)
    {remaining : Nat} (current : (application setup timeouts leaks).Execution)
    (trace : ((menu).protocol initial horizon scheduler).Trace
      (some ⟨remaining, some who, current⟩))
    (input : site.1 = some (current.logs who,
      current.observe (application setup timeouts leaks) who))
    (event : setup.informationGraph.EventId) (rank : Nat)
    (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (fits : current.application.publicView.InclusionFitsDeadline timeouts bound event) :
    let admission := CommitmentInterface.values setup.program
    let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
      (setup.intendedSourceProfile admission intended.strategy))
    let timing := firstTurnTiming setup turns
    (serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      timing source who).Consistent (current.logs who) →
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (scheduler := scheduler)
      bound turns intended.strategy who site.1 = native.strategy who site.1 := by
  intro admission source timing consistent
  rw [fidelity.strategy sourceSite site realization, input]
  exact firstTurnOnePacketProfile_eq_honestChoice_at_first intended covered coversInputs capacity
    bound turns current trace event rank ordered point decoded intendedPoint
    (input ▸ realization.first) (input ▸ pending) fits consistent

/-- At every supported prefix under one unilateral replacement, the other
players' recalls still follow their first-turn policies. -/
theorem firstTurnOnePacket_recall_consistent_of_unilateral_prefix
    (intended : setup.intendedModel.BehavioralAssessment)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (deviator : Player) (replacement : (model).BehavioralPolicy deviator)
    (fuel : Nat) (history : ((menu).protocol initial horizon scheduler).History)
    (supported : history ∈ ((model).runBehavioral
      (Profile.update (sig := (model).behavioralSignature)
        (firstTurnOnePacketProfile (bounds := bounds) bound turns intended.strategy)
        deviator replacement) fuel).support)
    (control : (application setup timeouts leaks).Control) (current : history.state = some control)
    (who : Player) (foreign : who ≠ deviator) :
    let admission := CommitmentInterface.values setup.program
    let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
      (setup.intendedSourceProfile admission intended.strategy))
    (serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      (firstTurnTiming setup turns) source who).Consistent (control.execution.logs who) := by
  intro admission source
  let app := application setup timeouts leaks
  let timing := firstTurnTiming setup turns
  let physical := serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks
    bound turns timing source
  let policy := serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks
    bound turns timing source who
  let updated := Function.update physical deviator
    (app.decodePolicy ((menu).embedPolicy initial horizon scheduler deviator replacement))
  have same : updated who = policy.recover app.silentPolicy := by
    rw [show updated who = physical who from Function.update_of_ne foreign _ _]
    rfl
  have invariant := policy.recover_invariant app.silentPolicy who updated same
  have valid := (menu).run_restrict_update_support_invariant initial horizon scheduler physical
    (fun player => onePacketMenu_admits_client (bound := bound) covered
      (candidateValues_initial (setup := setup) coversInputs) capacity timing source player)
    deviator replacement (fun execution => policy.Consistent (execution.logs who)) invariant
    (fun _ _ => ReactiveApplication.Policy.Consistent.nil) fuel history supported
  rwa [current] at valid

/-- A timely intended callback uses the canonical law whenever its owner followed the client. -/
theorem firstTurnOnePacket_eq_honestChoice_of_consistent_recall
    (intended : setup.intendedModel.BehavioralAssessment)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (history : ((menu).protocol initial horizon scheduler).History)
    (who : Player)
    {remaining : Nat} {current : (application setup timeouts leaks).Execution}
    (state : history.state = some ⟨remaining, some who, current⟩)
    (rank : Nat) (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (nonlate : ¬ LateDelivery setup timeouts leaks who ((model).infoOf who history.trace)) :
    let admission := CommitmentInterface.values setup.program
    let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
      (setup.intendedSourceProfile admission intended.strategy))
    (serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      (firstTurnTiming setup turns) source who).Consistent (current.logs who) →
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (scheduler := scheduler)
      bound turns intended.strategy who ((model).infoOf who history.trace) =
      honestChoice setup timeouts leaks bounds initial horizon scheduler intended who
        ((model).infoOf who history.trace) := by
  intro admission source consistent
  let app := application setup timeouts leaks
  let control : app.Control := ⟨remaining, some who, current⟩
  let info := some (current.logs who, current.observe app who)
  have trace : ((menu).protocol initial horizon scheduler).Trace (some control) :=
    state ▸ history.trace
  have observed : (model).infoOf who history.trace = info := by
    rw [onePacket_infoOf, state]
    simp [ReactiveApplication.observe, info, app]
  have decodedHere := (decodedPoint_eq_of_isPrefix ordered).trans decoded
  by_cases pending : pendingEvent setup timeouts leaks who info = none
  · let _ := onePacket_choice_subsingleton_of_no_pending trace point decodedHere intendedPoint
      pending
    rw [observed]
    let choice := silenceChoice setup timeouts leaks bounds initial horizon scheduler who info
    exact (eq_pure_of_subsingleton _ choice).trans (eq_pure_of_subsingleton _ choice).symm
  have ⟨event, hasPending⟩ := Option.ne_none_iff_exists'.mp pending
  have noLate : ¬ LateDelivery setup timeouts leaks who info := observed ▸ nonlate
  have first := (firstActivation_or_lateDelivery hasPending).resolve_right noLate
  have atTurn := (pendingEvent_spec hasPending).1
  have never : ∀ entry ∈ current.logs who, ¬ ActivatedAt setup timeouts leaks who event entry :=
    (turnIndex_eq_zero_iff.mp (first.turnIndex_eq_zero hasPending)).2
  have clear := defaulted_eq_empty_of_decodedIntended decodedHere intendedPoint
  have fits := firstActivation_inclusionFits_of_counted_opportunity setup timeouts leaks bounds
    horizon scheduler delay bound
    (fun state trace _ => opportunity state ((menu).toRawTrace initial horizon scheduler trace))
    timely trace rfl clear event atTurn never
  rw [observed]
  exact firstTurnOnePacketProfile_eq_honestChoice_at_first intended covered coversInputs capacity
    bound turns current trace event rank ordered point decoded intendedPoint first hasPending fits
    consistent

/-- At a nonlate foreign callback on an intended unilateral prefix, the
first-turn reference uses the canonical one-packet law. This conclusion
does not require a native assessment or any rationality premise. -/
theorem firstTurnOnePacket_eq_honestChoice_at_intended_unilateral_callback
    (intended : setup.intendedModel.BehavioralAssessment)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (deviator : Player) (replacement : (model).BehavioralPolicy deviator)
    (fuel : Nat) (history : ((menu).protocol initial horizon scheduler).History)
    (supported : history ∈ ((model).runBehavioral
      (Profile.update (sig := (model).behavioralSignature)
        (firstTurnOnePacketProfile (bounds := bounds) bound turns intended.strategy)
        deviator replacement) fuel).support)
    (who : Player) (foreign : who ≠ deviator)
    {remaining : Nat} {current : (application setup timeouts leaks).Execution}
    (state : history.state = some ⟨remaining, some who, current⟩)
    (rank : Nat) (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (nonlate : ¬ LateDelivery setup timeouts leaks who ((model).infoOf who history.trace)) :
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (scheduler := scheduler)
      bound turns intended.strategy who ((model).infoOf who history.trace) =
      honestChoice setup timeouts leaks bounds initial horizon scheduler intended who
        ((model).infoOf who history.trace) := by
  exact firstTurnOnePacket_eq_honestChoice_of_consistent_recall intended covered coversInputs
    capacity opportunity timely turns history who state rank ordered point decoded intendedPoint
    nonlate (firstTurnOnePacket_recall_consistent_of_unilateral_prefix intended covered coversInputs
      capacity bound turns deviator replacement fuel history supported _ state who foreign)

/-- Fidelity determines the entire active response law at a nonlate intended history. -/
theorem OnePacketAssessmentFidelity.honestChoice_eq_of_intended
    (wellFormed : setup.WellFormed)
    {intended : setup.intendedModel.BehavioralAssessment} {native : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      intended native)
    (history : ((menu).protocol initial horizon scheduler).History)
    (running : ¬ ((menu).protocol initial horizon scheduler).terminal history.state)
    (who : Player)
    {remaining : Nat} {current : (application setup timeouts leaks).Execution}
    (state : history.state = some ⟨remaining, some who, current⟩)
    (point : ProtocolState setup.program)
    (decodedHere : decodedPoint setup current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (nonlate : ¬ LateDelivery setup timeouts leaks who ((model).infoOf who history.trace)) :
    honestChoice setup timeouts leaks bounds initial horizon scheduler intended who
        ((model).infoOf who history.trace) =
      native.strategy who ((model).infoOf who history.trace) := by
  let app := application setup timeouts leaks
  let control : app.Control := ⟨remaining, some who, current⟩
  let info := some (current.logs who, current.observe app who)
  have trace : ((menu).protocol initial horizon scheduler).Trace (some control) :=
    state ▸ history.trace
  have observed : (model).infoOf who history.trace = info := by
    rw [onePacket_infoOf, state]
    simp [ReactiveApplication.observe, info, app]
  by_cases pending : pendingEvent setup timeouts leaks who info = none
  · let _ := onePacket_choice_subsingleton_of_no_pending trace point decodedHere intendedPoint
      pending
    rw [observed]
    let choice := silenceChoice setup timeouts leaks bounds initial horizon scheduler who info
    exact (eq_pure_of_subsingleton _ choice).trans (eq_pure_of_subsingleton _ choice).symm
  have ⟨event, hasPending⟩ := Option.ne_none_iff_exists'.mp pending
  have noLate : ¬ LateDelivery setup timeouts leaks who info := observed ▸ nonlate
  have first := (firstActivation_or_lateDelivery hasPending).resolve_right noLate
  have atTurn := (pendingEvent_spec hasPending).1
  have forced : ForcedState setup timeouts leaks who history.state := by
    rw [state]
    exact (forcedState_iff_decodedPoint (timeouts := timeouts) control).mpr
      ⟨point, decodedHere, forcedPoint_of_intended who intendedPoint⟩
  have notOwed : ∀ seen, nativeDecodedState setup timeouts leaks history.state = some seen →
      ¬ ProtocolState.OwesFailure who setup.program seen := by
    rw [state]
    intro seen decodedSeen
    change decodedPoint setup current.application.config = some seen at decodedSeen
    cases Option.some.inj (decodedHere.symm.trans decodedSeen)
    exact ProtocolState.Intended.not_owesFailure who setup.program point intendedPoint
  have active : ((menu).protocol initial horizon scheduler).active history.state who := by
    rw [state]
    rfl
  obtain ⟨site, siteAt⟩ := (model).exists_informationSite_of_active who history running active
  have projected := projectedDecision_of_debtFree (timeouts := timeouts) (leaks := leaks)
    (bounds := bounds) wellFormed ⟨history, observed⟩ atTurn forced notOwed
  let sourceSite : setup.intendedModel.InformationSite who := ⟨_, projected⟩
  have input := siteAt.trans observed
  have realized : SourceDecisionRealization setup timeouts leaks bounds horizon scheduler
      sourceSite site := by
    refine ⟨?_, ?_, ?_⟩
    · change projectView setup timeouts leaks who info = _
      rw [input]
    · rw [siteAt]
      exact forcedAgent_of_history history forced
    · exact input.symm ▸ first
  rw [← siteAt]
  exact (fidelity.strategy sourceSite site realized).symm

/-- On a reference deviation prefix that still decodes to intended play, a
foreign callback agrees with the faithful assessment whenever it is idle
or its first pending turn. Timeliness follows from the service conditions. -/
theorem firstTurnOnePacket_agrees_at_intended_unilateral_callback
    (wellFormed : setup.WellFormed)
    {intended : setup.intendedModel.BehavioralAssessment} {native : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      intended native)
    (covered : bounds.CoversBindingValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (deviator : Player) (replacement : (model).BehavioralPolicy deviator)
    (fuel : Nat) (history : ((menu).protocol initial horizon scheduler).History)
    (supported : history ∈ ((model).runBehavioral
      (Profile.update (sig := (model).behavioralSignature)
        (firstTurnOnePacketProfile (bounds := bounds) bound turns intended.strategy)
        deviator replacement) fuel).support)
    (running : ¬ ((menu).protocol initial horizon scheduler).terminal history.state)
    (who : Player) (foreign : who ≠ deviator)
    {remaining : Nat} {current : (application setup timeouts leaks).Execution}
    (state : history.state = some ⟨remaining, some who, current⟩)
    (rank : Nat) (ordered : current.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank current.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (nonlate : ¬ LateDelivery setup timeouts leaks who ((model).infoOf who history.trace)) :
    firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon) (scheduler := scheduler)
      bound turns intended.strategy who ((model).infoOf who history.trace) =
      native.strategy who ((model).infoOf who history.trace) := by
  exact (firstTurnOnePacket_eq_honestChoice_at_intended_unilateral_callback intended covered
    coversInputs capacity opportunity timely turns deviator replacement fuel history supported who
    foreign state rank ordered point decoded intendedPoint nonlate).trans
    (fidelity.honestChoice_eq_of_intended wellFormed history running who state point
      ((decodedPoint_eq_of_isPrefix ordered).trans decoded) intendedPoint nonlate)

end Vegas
