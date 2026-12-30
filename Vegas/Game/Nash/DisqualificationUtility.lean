module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license. -/

public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialFromNash
public import Vegas.Game.Program.AbstractPreservation
public import Vegas.Game.Program.AbstractProfile
public import Vegas.Game.OnePacket.History.Retention
public import Vegas.Game.Ledger.ClientPolicy

@[expose] public section

/-! # First-turn Nash preservation with the fixed disqualification utility

The first-turn Nash correspondence accepts the source disqualification utility.
A complete terminal configuration of the ledger preserves the record of disqualifications, so this
utility coincides with the ledger fixed disqualification utility on terminal play.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  Interaction Ledger

/-- The very strategy carried by the abstract assessment is Nash from the
root for the abstract terminal payoff. -/
theorem SourceProgram.Setup.AbstractSequentialEquilibrium.isNash
    {Player : Type} [DecidableEq Player] [Finite Player]
    {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
    [Finite setup.abstractProtocol.History] {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    {abstract : setup.abstractModel.BehavioralAssessment}
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    IsNash (setup.abstractModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (euPreference (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)))
      abstract.strategy := by
  classical
  let payoff := fun (final : setup.abstractProtocol.History) (who : Player) =>
    (setup.terminalConfig? final.state).elim 0
      (fun state => utility (setup.parameterOutcome parameter state) who)
  have truncated := (abstract.isSequentialEquilibrium_iff_truncated_of_bounded setup.abstractModel
    setup.abstract_decision_antichain setup.abstract_bounded.wellFoundedHistories
    setup.abstract_bounded (fun who final => payoff final who)).mp equilibrium
  exact ((abstract.isSequentialEquilibriumFor_iff_nash_and_unreached setup.abstractModel
    (setup.offeredModel_decisionRecall false) setup.abstract_bounded payoff).mp truncated).2.1

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "Initial" => initialDistribution setup
local notation "OnePacket" => bounds.onePacketMenu deadlines leaks

/-- The first-turn clients of an abstract profile, as strategies of the one-packet game. -/
def firstTurnOnePacketProfile
    (bound : setup.programOrderGraph.EventId → Nat) (turns : Nat)
    (abstract : Profile setup.abstractModel.behavioralSignature) :
    Profile ((OnePacket).information Initial horizon builder).behavioralSignature :=
  let admission := AdmissionRules.values setup.program
  let source := setup.abstractSourceProfile admission abstract
  let players := compiledClient setup setup.programOrderDependencies deadlines.duration
    leaks bound turns firstTurnTiming
    (normalizeAttemptProfile setup.program (setup.decodeBehavioralProfile admission source))
  fun who => (OnePacket).restrictPolicy Initial horizon builder who (players who)

/-- **The bounded raw menu admits what a client sends if there is a slot for each binding of a
player.** Other players may have sent anything. What the client sends even belongs to the one-packet
menu. -/
theorem rawMenu_admits_compiledClient_of_bindingCount
    (covered : bounds.CoversBindingValues)
    (initialCovered : ∀ state ∈ (Initial).support, bounds.CandidateValues state)
    (capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount)
    {bound : setup.programOrderGraph.EventId → Nat} {turns : Nat}
    (timing : TurnTiming (compiledGraph setup setup.programOrderDependencies) turns)
    (profile : BehavioralProfile setup.program) (who : Player) :
    (bounds.rawMenu deadlines leaks).AdmitsPlay Initial horizon builder who
      (compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound
        turns timing profile who) := by
  intro control trace active consistent response supported
  refine bounds.onePacketMenu_in_raw deadlines leaks who _ _ ?_
  cases sent : response.transmission with
  | none =>
      cases response
      cases sent
      exact bounds.silence_onePacket deadlines leaks who _ _
  | some material =>
      obtain ⟨event, choice, turn, unsent, fits, rfl⟩ := compiledClient_submission supported sent
      have serial :=
        (toProgramOrderGraph_barrierOrdered setup.program).revealRelaxedOrdered.actorSerial
      obtain ⟨atTurn, slots⟩ := compiledClient_consistent_slots bounds serial
        bound turns timing profile trace who consistent
      have actorTrace : ((bounds.rawMenu deadlines leaks).protocol Initial horizon builder).Trace
          (some ⟨control.remaining, some who, control.execution⟩) := by
        simpa only [← active] using trace
      have onLedger := (bounds.rawMenu deadlines leaks).toRawTrace Initial horizon builder trace
      have fresh := canonicalSlot_fresh_of_used _ _ onLedger who atTurn slots event (serial event)
        turn unsent
      have selected :=
        canonicalFreshSlot_canonical who (control.execution.application.playerView who) fresh
      have counted := (bindingCount_le_bindingEventCount control.execution.application
        who).trans_lt (capacity who)
      have canonical := canonicalResponse_of_counted_slot bounds covered
        initialCovered who control.execution actorTrace counted selected event turn
        fits.withinDeadline unsent choice
      exact bounds.canonical_mem_onePacket deadlines leaks who _ _ _ canonical
        fun material sent => canonicalResponse_countPermits onLedger who event
          turn unsent choice material sent

end Vegas
