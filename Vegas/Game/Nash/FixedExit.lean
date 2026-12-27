module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license. -/

public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
public import Vegas.Game.Program.IntendedPreservation
public import Vegas.Game.Program.IntendedProfile
public import Vegas.Game.OnePacket.History.Retention
public import Vegas.Game.Ledger.ClientPolicy

@[expose] public section

/-! # First-turn Nash preservation with the fixed-exit payoff

The first-turn Nash correspondence accepts the source disqualification utility.
A complete ledger readout preserves the record of disqualifications, so this utility
coincides with the native fixed-exit payoff on terminal play.
-/

noncomputable section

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
    (setup.offeredModel_decisionRecall false) setup.intended_bounded payoff).mp truncated).2.1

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
    leaks bound turns firstTurnTiming
    (normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission source))
  fun who => (OnePacket).restrictPolicy Initial horizon scheduler who (players who)

/-- Even on a raw history with arbitrary foreign messages, a first-turn or deferred
client uses only one-packet responses if its own candidate budget covers its bindings. -/
theorem client_response_onePacket_of_raw_history
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (Initial).support, bounds.CandidateValues state)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {bound : setup.informationGraph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming (serviceGraph setup setup.informationDependencies) turns)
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
        have fresh := canonicalSlot_fresh_of_used _ _ physical who atTurn slots event (serial event)
          turn unsent
        have selected :=
          canonicalFreshSlot_canonical who (control.execution.application.playerView who) fresh
        have counted := (bindingCount_le_bindingEventCount control.execution.application
          who).trans_lt (capacity who)
        have canonical := canonicalServiceDecision_of_counted_slot bounds covered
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
    (timing : TurnTiming (serviceGraph setup setup.informationDependencies) turns)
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
    (timing : TurnTiming (serviceGraph setup setup.informationDependencies) turns)
    (profile : BehavioralProfile setup.program) (who : Player) :
    (bounds.rawMenu timeouts leaks).Admissible Initial horizon scheduler who
      (serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks bound
        turns timing profile who) := by
  intro control trace active response supported
  exact bounds.onePacketMenu_in_raw timeouts leaks who _ _
    (client_response_onePacket_of_raw_history covered initialCovered capacity timing profile
      who control trace active response supported)

end Vegas
