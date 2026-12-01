module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license. -/

public import Vegas.Game.AsyncServiceRawNash
public import Vegas.Game.IntendedNash
public import Vegas.Game.OnePacket.History.ExclusionPayoff
public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Game.OnePacket.Beliefs.DistributionApproximation
public import Vegas.Game.OnePacket.Incentives.OwnerBase
public import Vegas.Game.OnePacket.History.ReplayInputs
public import Vegas.Game.OnePacket.History.Retention
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
public import GameTheoryExtensions.Analysis.UtilityComparison
public import Interaction.ReactiveMenuNash

@[expose] public section

/-! # First-turn Nash preservation with the fixed-exit payoff

The first-turn Nash correspondence accepts the source exclusion utility.
A complete ledger readout preserves the default record, so this utility
coincides with the native fixed-exit payoff on terminal play.
-/

noncomputable section

namespace Vegas.AsyncServiceSpec

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (service : AsyncServiceSpec Player L)
  {Parameter : Type} (parameter : State L service.setup.context → Parameter)
  (utility : Parameter × PublicOutcome service.setup.program → Player → ℝ)
  (exit : Player → ℝ)

local notation "time" => (EventTimeouts.mk service.duration)
local notation "initial" => initialDistribution service.setup
local notation "model" => service.rawMenu.information initial service.horizon service.scheduler
local notation "admission" => CommitmentInterface.values service.setup.program
local notation "base" => exclusionBase service.setup time parameter utility exit service.leaks

/-- The intended Nash equilibrium supplies a first-turn raw reference profile
for the fixed-exit base payoff. The comparison covers every legal unilateral
policy of the bounded raw menu. -/
theorem intended_firstTurn_fixedExit_isεNash
    (wellFormed : service.setup.WellFormed)
    (below : ∀ (final : service.setup.intendedProtocol.History) terminal,
      service.setup.protocolReadout final.state = some terminal →
        ∀ who, exit who ≤ utility (service.setup.parameterOutcome parameter terminal) who)
    (intended : Profile service.setup.intendedModel.behavioralSignature)
    (source : Profile (service.sourceModel admission).behavioralSignature)
    (agrees : (service.setup.intendedRestriction admission).ExtendsProfile intended source)
    (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (service.setup.intendedModel.toBehavioralGameForm
      (instructionCount service.setup.program + 1))
      (fun final who => (service.setup.protocolReadout final.state).elim 0
        (fun state => utility (service.setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash (service.gameForm service.rawMenu) (fun final who => base final.state who) ε
      (service.clientProfile admission service.rawMenu
        (firstTurnTiming service.setup turns service.setup.informationDependencies) source) := by
  let excluded := exclusionUtility service.setup.program exit utility
  have sourceNash := (service.setup.intended_isεNash_preserved admission
    (sourceService_finiteBindingTypes service.setup service.bounds service.values)
    wellFormed parameter utility exit below intended source agrees ε equilibrium).1
  let sample : List (SettledEvidence service.setup service.setup.informationDependencies) →
      PMF (List (SettledEvidence service.setup service.setup.informationDependencies)) :=
    fun _ => PMF.pure []
  have authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual := by
    intro actual observed supported
    have empty : observed = [] := (PMF.mem_support_pure_iff _ _).mp supported
    subst observed
    exact List.nil_subset _
  have native := (service.isεNash_firstTurnClientProfile_iff admission parameter excluded sample
    authentic (fun _ => 0) (fun _ => le_rfl) turns ε source).2 sourceNash
  simp only [TerminalAudit.utility, mul_zero, sub_zero] at native
  have matching (policies : Profile (model).behavioralSignature)
      (final : (service.rawMenu.protocol initial service.horizon service.scheduler).History)
      (reached : final ∈ ((service.gameForm service.rawMenu).play policies).support)
      (who : Player) :
      base final.state who =
        serviceBaseUtility service.setup service.setup.informationDependencies service.duration
          service.leaks (fun result => excluded (service.setup.parameterOutcome parameter result))
            final.state who := by
    have bounded := service.rawMenu.bounded initial service.horizon service.scheduler
    have ended := (model).runBehavioralFrom_terminal_of_bound policies bounded _ final reached
    cases current : final.state with
    | none => rfl
    | some control =>
        have trace := service.rawMenu.toRawTrace initial service.horizon service.scheduler
          final.trace
        rw [current] at trace ended
        obtain ⟨result, read⟩ := serviceSourceReadout_exists_of_terminal service.setup
          service.setup.informationDependencies service.duration service.leaks control
          (service.completes control trace ended)
        exact exclusionBase_eq_readout_of_readout service.setup time parameter utility exit
          service.leaks _ result read who
  have : Finite (service.gameForm service.rawMenu).sig.Outcome :=
    service.rawMenu.finite_history initial service.horizon service.scheduler
  exact native.of_utility_le_on_support
    (fun who final reached => matching _ final reached who)
    (fun who _ final reached => (matching _ final reached who).le)
    (fun _ _ => hasExpectation_of_payoffIntegrable (payoffIntegrable_of_finite _ _))

end Vegas.AsyncServiceSpec

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  Interaction EventGraphRuntime

/-- The very strategy carried by the intended assessment is Nash from the
root for the intended terminal payoff. -/
theorem SourceProgram.Setup.IntendedSequentialEquilibrium.isNash
    {Player : Type} [DecidableEq Player] [Finite Player]
    {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
    [Finite setup.intendedProtocol.History] {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {intended : setup.intendedModel.BehavioralAssessment}
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    IsNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (euPreference (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)))
      intended.strategy := by
  classical
  let payoff := fun (final : setup.intendedProtocol.History) (who : Player) =>
    (setup.protocolReadout final.state).elim 0
      (fun state => utility (setup.parameterOutcome parameter state) who)
  have truncated := (intended.isSequentialEquilibrium_iff_truncated_of_bounded setup.intendedModel
    setup.intended_decision_antichain setup.intended_bounded.wellFoundedHistories
    setup.intended_bounded (fun who final => payoff final who)).mp equilibrium
  exact ((intended.isSequentialEquilibriumFor_iff_nash_and_unreached setup.intendedModel
    setup.intendedModel_decisionRecall setup.intended_bounded payoff).mp truncated).2.1

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "Initial" => initialDistribution setup
local notation "OnePacket" => bounds.onePacketMenu timeouts leaks

/-- First-turn clients for the intended profile, represented in the original
one-packet menu. -/
def firstTurnOnePacketProfile
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    Profile ((OnePacket).information Initial horizon scheduler).behavioralSignature :=
  let admission := CommitmentInterface.values setup.program
  let source := setup.intendedSourceProfile admission intended
  let players := serviceClientPolicy setup setup.informationDependencies timeouts.duration
    leaks bound turns (firstTurnTiming setup turns setup.informationDependencies)
    (normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission source))
  fun who => (OnePacket).restrictPolicy Initial horizon scheduler who (players who)

/-- Even on a raw history with arbitrary foreign messages, a first-turn or deferred
client uses only one-packet responses if its own candidate budget covers its bindings. -/
theorem client_response_onePacket_of_raw_history
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (Initial).support, bounds.CandidateValues state)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {bound : setup.informationGraph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming setup turns setup.informationDependencies)
    (profile : BehavioralProfile setup.program) (who : Player)
    (control : (application setup timeouts leaks).Control)
    (rawTrace : ((bounds.rawMenu timeouts leaks).protocol Initial horizon scheduler).Trace
      (some control)) (active : control.actor = some who)
    (response : (application setup timeouts leaks).Action)
    (supported : response ∈ (serviceClientPolicy setup setup.informationDependencies
      timeouts.duration leaks bound turns timing profile who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who)).support) :
    response ∈ (OnePacket).actions who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) := by
  let app := application setup timeouts leaks
  let policy := serviceTurnPolicy setup setup.informationDependencies
    timeouts.duration leaks bound turns timing profile who
  by_cases consistent : policy.Consistent (control.execution.logs who)
  · change response ∈ ((policy.recover (app.silentPolicy))
      (control.execution.logs who) (control.execution.observe app who)).support at supported
    rw [ReactiveApplication.Policy.recover_eq _ _ _ _ consistent] at supported
    cases sent : response.transmission with
    | none =>
        cases response
        cases sent
        exact bounds.silence_onePacket timeouts leaks who _ _
    | some material =>
        obtain ⟨event, choice, turn, unsent, fits, rfl⟩ :=
          sourceServiceTurnPolicy_submission (show response ∈ (policy _ _).support from supported)
            sent
        have serial :=
          (toInformationGraph_barrierOrdered setup.program).revealRelaxedOrdered.actorSerial
        obtain ⟨atTurn, slots⟩ := sourceServiceTurnPolicy_consistent_slots bounds serial
          bound turns timing profile rawTrace who consistent
        have actorTrace : ((bounds.rawMenu timeouts leaks).protocol Initial horizon scheduler).Trace
            (some ⟨control.remaining, some who, control.execution⟩) := by
          simpa only [← active] using rawTrace
        have physical := (bounds.rawMenu timeouts leaks).toRawTrace Initial horizon scheduler
          rawTrace
        have fresh := canonicalSlot_fresh_of_used physical who atTurn slots event (serial event)
          turn unsent
        have selected :=
          canonicalFreshSlot_canonical who (control.execution.application.playerView who) fresh
        have counted := (bindingCount_le_bindingEventCount control.execution.application
          who).trans_lt (capacity who)
        have canonical := sourceServiceCanonicalDecision_canonical_of_counted_slot bounds covered
          initialCovered who control.execution actorTrace counted selected event turn
          fits.withinDeadline unsent choice
        exact bounds.canonical_mem_onePacket timeouts leaks who _ _ _ canonical
          fun material sent => canonicalServiceDecision_countPermits physical who event
            turn unsent choice material sent
  · change response ∈ ((policy.recover (app.silentPolicy))
      (control.execution.logs who) (control.execution.observe app who)).support at supported
    rw [ReactiveApplication.Policy.recover_eq_recovery _ _ _ _ consistent] at supported
    have silent : response = ⟨none⟩ := (PMF.mem_support_pure_iff _ _).mp supported
    rw [silent]
    exact bounds.silence_onePacket timeouts leaks who _ _

/-- A covered turn-counted client submits only canonical packets at turns
for which it has no recorded submission. These packets pass the one-packet
filter on every legal one-packet history. The local budget is per owner. -/
theorem onePacketMenu_admits_client
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (Initial).support, bounds.CandidateValues state)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {bound : setup.informationGraph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming setup turns setup.informationDependencies)
    (profile : BehavioralProfile setup.program) (who : Player) :
    (OnePacket).Admissible Initial horizon scheduler who
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks bound
        turns timing profile who) := by
  intro control trace active response supported
  exact client_response_onePacket_of_raw_history covered initialCovered capacity timing profile
    who control ((bounds.onePacketMenu_in_raw timeouts leaks).trace Initial horizon scheduler
      trace) active response supported

/-- The original raw menu also admits the client under a per-owner binding count. -/
theorem rawMenu_admits_client_of_bindingCount
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (Initial).support, bounds.CandidateValues state)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {bound : setup.informationGraph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming setup turns setup.informationDependencies)
    (profile : BehavioralProfile setup.program) (who : Player) :
    (bounds.rawMenu timeouts leaks).Admissible Initial horizon scheduler who
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks bound
        turns timing profile who) := by
  intro control trace active response supported
  exact bounds.onePacketMenu_in_raw timeouts leaks who _ _
    (client_response_onePacket_of_raw_history covered initialCovered capacity timing profile
      who control trace active response supported)

/-- Widening the prepared-slot catalogue includes every old raw response and
leaves the physical application and its observations unchanged. -/
private theorem rawMenu_capacity_mono {larger : MessageBounds setup.informationGraph}
    (values : bounds.values = larger.values) (capacity : bounds.candidateCount ≤
      larger.candidateCount) :
    (bounds.rawMenu timeouts leaks).IncludedIn (larger.rawMenu timeouts leaks) := by
  have handle (h : Handle setup.informationGraph) :
      bounds.AllowsHandle h → larger.AllowsHandle h := by
    rcases h with ⟨owner, slot⟩
    cases slot with
    | initial => exact id
    | prepared => exact fun allowed => lt_of_lt_of_le allowed capacity
  have value {raw : Raw L} (allowed : raw ∈ bounds.values) : raw ∈ larger.values :=
    values ▸ allowed
  intro who past view response member
  rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem] at member ⊢
  rcases response with ⟨_ | submission⟩
  · trivial
  let known : List (Message Player (WitnessedPacket setup.informationGraph)) :=
    ReactiveApplication.ResponseMenu.knownPackets past view
  change submission ∈ bounds.submissions known at member
  change submission ∈ larger.submissions known
  rcases submission with ⟨⟨packet, opening⟩, request⟩
  rw [MessageBounds.submissions_mem] at member ⊢
  rcases member with ⟨⟨allowedPacket, allowedOpening⟩, allowedRequest⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases packet with
    | commitment => exact handle _ allowedPacket
    | opening => exact ⟨handle _ allowedPacket.1, value allowedPacket.2⟩
    | malformed => exact value allowedPacket
  · cases opening with
    | none => trivial
    | some => exact value allowedOpening
  · cases request with
    | none => trivial
    | owned => exact ⟨handle _ allowedRequest.1, value allowedRequest.2⟩
    | forward => exact allowedRequest

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (exit : Player → ℝ)

/-- The first-turn reference has the intended initialized payoff law under
the original one-packet menu. The law is independent of Nash or SE. -/
theorem firstTurnOnePacket_payoff_distribution
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract timeouts leaks Initial horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (intended : Profile setup.intendedModel.behavioralSignature) (turns : Nat) :
    ((OnePacket).run Initial horizon scheduler
        (firstTurnOnePacketProfile (bounds := bounds) bound turns intended)).map
        (fun final => exclusionBase setup timeouts parameter utility exit leaks final.state) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => exclusionReadoutUtility setup parameter utility exit
          (setup.protocolReadout final.state)) := by
  let admission := CommitmentInterface.values setup.program
  let source := setup.intendedSourceProfile admission intended
  let original := setup.decodeBehavioralProfile admission source
  let timing := firstTurnTiming setup turns setup.informationDependencies
  let players := serviceClientPolicy setup setup.informationDependencies timeouts.duration
    leaks bound turns timing (normalizeDisclosureProfile setup.program original)
  let reference := firstTurnOnePacketProfile (bounds := bounds) (horizon := horizon)
    (scheduler := scheduler) bound turns intended
  let run := (OnePacket).run Initial horizon scheduler reference
  let read := fun output : State L setup.program.terminalCtx × DefaultHistory Player =>
    exclusionUtility setup.program exit utility
      (parameter (initialState setup.program output.1), ⟨sourcePublicEnv output.1, output.2⟩)
  let observe := fun state => (sourceReadout setup timeouts leaks state).map
    (fun final => read (final.state, final.defaults))
  let unpack := fun result : Option (Player → ℝ) => result.getD (fun _ => 0)
  have covered : bounds.CoversBindingValues := by
    intro event
    have allValues := covers event
    cases layout : setup.informationGraph.outputLayout event <;>
      first | trivial | simpa only [layout] using allValues
  have states := (OnePacket).run_restrict_eq_roundsFrom Initial horizon scheduler players
    (onePacketMenu_admits_client covered (candidateValues_initial (setup := setup) coversInputs)
      capacity timing _)
  have observed := congrArg (PMF.map observe) states
  simp only [PMF.map_comp, Function.comp_def] at observed
  have physical := sourceServiceClientPolicy_source_observation_distribution_eq
    (turns := turns) timeouts leaks scheduler delay bound original contract timely read
  have fromNative : run.map (fun final => observe final.state) =
      (setup.run original).map (fun final => some (read (final.state, final.defaults))) :=
    observed.trans physical
  have fromSource := setup.runBehavioralFrom_readout admission source
    (instructionCount setup.program + 1) (setup.executionProtocol admission).initHistory le_rfl
  change ((setup.informationModel admission).runBehavioral source
    (instructionCount setup.program + 1)).map (fun final => setup.protocolReadout final.state) =
    (setup.run original).map some at fromSource
  have extension := (setup.intendedRestriction admission).initialized_law intended source
    (setup.intendedSourceProfile_extends admission intended) (instructionCount setup.program + 1)
  have intendedReadout :
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => setup.protocolReadout final.state) = (setup.run original).map some := by
    rw [← extension, PMF.map_comp] at fromSource
    exact fromSource
  have sourcePayoffs := congrArg (PMF.map
    (exclusionReadoutUtility setup parameter utility exit)) intendedReadout
  have nativePayoffs := congrArg (PMF.map unpack) fromNative
  simp only [PMF.map_comp, Function.comp_def] at sourcePayoffs nativePayoffs
  change run.map (fun final => exclusionBase setup timeouts parameter utility exit leaks
    final.state) = _
  rw [sourcePayoffs]
  calc
    _ = run.map (fun final => unpack (observe final.state)) := by
      apply map_congr_on_support
      intro final reached
      have readoutSome :
          ∃ terminal, sourceReadout setup timeouts leaks final.state = some terminal := by
        have supported : observe final.state ∈
            (run.map (fun final => observe final.state)).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨final, reached, rfl⟩
        rw [fromNative, PMF.mem_support_map_iff] at supported
        obtain ⟨_, _, someReadout⟩ := supported
        cases readout : sourceReadout setup timeouts leaks final.state with
        | none => simp [observe, readout] at someReadout
        | some terminal => exact ⟨terminal, rfl⟩
      obtain ⟨terminal, readout⟩ := readoutSome
      funext who
      rw [exclusionBase_eq_readout_of_readout setup timeouts parameter utility exit leaks
        final.state terminal readout who]
      simp only [observe, readout, Option.map_some, unpack, Option.getD_some]
      rfl
    _ = _ := nativePayoffs

/-- The initialized law produced by the assessment construction also matches
the first-turn reference's expected payoffs, before establishing either
profile's incentives. -/
theorem firstTurnOnePacket_payoff_eq_of_readout
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract timeouts leaks Initial horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (intended : Profile setup.intendedModel.behavioralSignature) (turns : Nat)
    (candidate : Profile ((OnePacket).information Initial horizon scheduler).behavioralSignature)
    (readout :
      ((OnePacket).run Initial horizon scheduler candidate).map
        (readoutExclusion setup timeouts leaks bounds Initial horizon scheduler
          parameter utility exit) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (intendedReadoutExclusion setup parameter utility exit)) (who : Player) :
    expect ((OnePacket).run Initial horizon scheduler
        (firstTurnOnePacketProfile (bounds := bounds) bound turns intended))
        (fun final => exclusionBase setup timeouts parameter utility exit leaks final.state who) =
      expect ((OnePacket).run Initial horizon scheduler candidate)
        (fun final =>
          exclusionBase setup timeouts parameter utility exit leaks final.state who) := by
  have other := congrArg (PMF.map Prod.snd) readout
  simp only [PMF.map_comp, Function.comp_def, readoutExclusion, intendedReadoutExclusion] at other
  have law := (firstTurnOnePacket_payoff_distribution parameter utility exit covers coversInputs
    capacity contract timely intended turns).trans other.symm
  have expected := congrArg (fun distribution => expect distribution (fun p => p who)) law
  simpa only [expect_map, Function.comp_def] using expected

variable [nature : (application setup timeouts leaks).FiniteNature
    (initialDistribution setup) scheduler]

include nature in
/-- The first-turn clients are a fixed-exit Nash reference in the original
one-packet menu. The wider catalogue is used only to invoke raw Nash
preservation. Every deviation in the original menu embeds into that game. -/
theorem intended_firstTurn_onePacket_fixedExit_isεNash
    (wellFormed : setup.WellFormed)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks Initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks Initial horizon scheduler bound)
    (completes : CompletesPlay timeouts leaks Initial horizon scheduler)
    (timely : AsyncTimely timeouts delay bound)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, exit who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : Profile setup.intendedModel.behavioralSignature) (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash ((OnePacket).gameForm Initial horizon scheduler)
      (fun final who => exclusionBase setup timeouts parameter utility exit leaks final.state who)
      ε (firstTurnOnePacketProfile (bounds := bounds) bound turns intended) := by
  let admission := CommitmentInterface.values setup.program
  let source := setup.intendedSourceProfile admission intended
  let players := serviceClientPolicy setup setup.informationDependencies timeouts.duration
    leaks bound turns (firstTurnTiming setup turns setup.informationDependencies)
    (normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission source))
  have imageFinite := nature.initial_finite
  change ((setup.initialDistribution.map fun draw => EventGraphRuntime.State.initial
    (graph := setup.informationGraph) (setup.eventInputs draw)).support).Finite at imageFinite
  rw [PMF.support_map] at imageFinite
  have finiteInitial : setup.FiniteInitialSupport := ⟨imageFinite.of_finite_image (by
    intro first _ second _ same
    exact eventInputs_injective (congrArg
      (fun state : EventGraphRuntime.State setup.informationGraph => state.config.inputs) same))⟩
  have bindingValues : bounds.CoversBindingValues := by
    intro event
    have allValues := covers event
    cases layout : setup.informationGraph.outputLayout event <;>
      first | trivial | simpa only [layout] using allValues
  have initialCovered := candidateValues_initial (setup := setup) coversInputs
  let larger : MessageBounds setup.informationGraph :=
    ⟨max bounds.candidateCount setup.informationGraph.order.eventCount, bounds.values⟩
  let service : AsyncServiceSpec Player L :=
    { setup := setup
      duration := timeouts.duration
      leaks := leaks
      bounds := larger
      values := bindingValues
      initialValues := initialCovered
      capacity := le_max_right _ _
      horizon := horizon
      scheduler := scheduler
      delay := delay
      bound := bound
      contract := ⟨opportunity, inclusion, completes⟩
      timely := timely
      initialFinite := finiteInitial
      leaksFinite := ⟨nature.toFiniteEnvironment.observePending_finite⟩
      schedulerFinite := nature.scheduler_finite }
  have nested : (OnePacket).IncludedIn service.rawMenu := by
    intro who past view response member
    exact rawMenu_capacity_mono (bounds := bounds) (larger := larger) rfl
      (le_max_left _ _) who past view
      (bounds.onePacketMenu_in_raw timeouts leaks who past view member)
  exact nested.isεNash_restrictPolicy Initial horizon scheduler players
    (onePacketMenu_admits_client bindingValues initialCovered capacity _ _)
    (exclusionBase setup timeouts parameter utility exit leaks) ε
    (service.intended_firstTurn_fixedExit_isεNash parameter utility exit wellFormed
      below intended source (setup.intendedSourceProfile_extends admission intended)
      turns ε equilibrium)

end Vegas
