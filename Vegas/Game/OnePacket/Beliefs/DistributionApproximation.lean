module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.Trembles
public import Vegas.Game.OnePacket.History.ExclusionPayoff
public import GameTheoryExtensions.Analysis.Protocol.SupportedChoiceContinuation
public import GameTheoryExtensions.Protocol.ContinuationHorizon

@[expose] public section

/-! # The one-packet law under trembles

The as-if-honest profile plays the as-if-honest choice at every information
state (`Vegas.honestProfile`). A profile of the one-packet game dominates it
with a retention when, at every history the as-if-honest play reaches, every
player's law gives each choice at least that fraction of its as-if-honest mass
(`Vegas.DominatesHonestFrom`); a trembled component of the as-if-honest choice
retains the corresponding fraction of its main law.

At the full intended source budget, equality of the as-if-honest and intended
readout laws gives equality of their joint readout and exclusion-payoff laws
(`Vegas.onePacket_honest_readout_exclusion_distribution`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph)
  (initial : PMF (application setup timeouts leaks).State) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

section Law

/-- **As-if-honest play.** Every player plays the as-if-honest choice at every
information state of the one-packet game. -/
def honestProfile (assessment : setup.intendedModel.BehavioralAssessment) :
    ∀ who, (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy
      who :=
  fun who => honestChoice setup timeouts leaks bounds initial horizon scheduler assessment who

/-- A profile of the one-packet game dominates as-if-honest play from `start`
with retention `retention` when at every history the as-if-honest continuation
from `start` reaches, every player's law gives each choice at least `retention`
times its as-if-honest mass. -/
def DominatesHonestFrom (assessment : setup.intendedModel.BehavioralAssessment)
    (retention : ℝ)
    (profile : ∀ who,
      (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy who)
    (start : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History) : Prop :=
  ∀ fuel history,
    history ∈ ((onePacketModel setup timeouts leaks bounds initial horizon
      scheduler).runBehavioralFrom
      (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment) fuel
        start).support →
    ∀ who choice,
      retention *
          ((honestProfile setup timeouts leaks bounds initial horizon scheduler assessment who
            ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).infoOf who
              history.trace)) choice).toReal ≤
        ((profile who ((onePacketModel setup timeouts leaks bounds initial horizon
          scheduler).infoOf who
          history.trace)) choice).toReal

/-- Exact agreement with a complete intended readout law excludes public defaults
on every supported native history. The full typed readout carries the default
history, so no separate convergence or coupling argument is needed. -/
theorem onePacket_defaulted_eq_empty_of_readout_distribution
    (wellFormed : setup.WellFormed)
    (intended : ∀ who, setup.intendedModel.BehavioralPolicy who)
    (target : ∀ who,
      (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy who)
    (fuel : Nat)
    (law : ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioral
        target fuel).map (fun final => sourceReadout setup timeouts leaks final.state) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => setup.protocolReadout final.state))
    (final : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon scheduler).History)
    (supported : final ∈ ((onePacketModel setup timeouts leaks bounds initial horizon
      scheduler).runBehavioral target fuel).support)
    (control : (application setup timeouts leaks).Control) (state : final.state = some control) :
    control.execution.application.config.defaulted = ∅ := by
  have observed := (PMF.mem_support_map_iff
    (fun final => sourceReadout setup timeouts leaks final.state) _ _).mpr
      ⟨final, supported, rfl⟩
  rw [law] at observed
  obtain ⟨original, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  have terminal := setup.intendedModel.runBehavioralFrom_terminal_of_bound intended
    setup.intended_bounded setup.intendedProtocol.initHistory original reached
  obtain ⟨source, read⟩ := setup.exists_protocolReadout_of_terminal
    (CommitmentInterface.values setup.program) terminal
  have clear : source.defaulted = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun who =>
    setup.not_defaulted_of_intendedState (setup.intendedState_trace wellFormed original.trace)
      who read
  have nativeRead : sourceReadout setup timeouts leaks (some control) = some source := by
    rw [← state]
    exact same.symm.trans read
  have defaults := serviceSourceReadout_defaults setup setup.informationDependencies
    timeouts.duration leaks
    control source nativeRead
  exact (congrArg DefaultHistory.defaulted defaults).symm.trans clear

end Law

section Readout

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (excludedPayoff : Player → ℝ)

/-- A native history's optional terminal source configuration and actual
fixed-exit payoff, including defaults before a terminal readout is available. -/
def readoutExclusion
    (final : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History) :
    Option (Config Player L setup.program.terminalCtx) × (Player → ℝ) :=
  (sourceReadout setup timeouts leaks final.state,
    exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state)

/-- Equality with a complete intended readout law identifies the honest joint
readout and payoff law. Complete readouts follow internally from the canonical
source horizon; no native initialization or success premise is needed. -/
theorem onePacket_honest_readout_exclusion_distribution
    (assessment : setup.intendedModel.BehavioralAssessment)
    (intended : ∀ who, setup.intendedModel.BehavioralPolicy who) (targetFuel : Nat)
    (honestLaw : ((onePacketModel setup timeouts leaks bounds initial horizon
      scheduler).runBehavioral
        (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment)
        targetFuel).map (fun final => sourceReadout setup timeouts leaks final.state) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => setup.protocolReadout final.state)) :
    ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioral
        (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment)
        targetFuel).map
        (readoutExclusion setup timeouts leaks bounds initial horizon scheduler parameter utility
          excludedPayoff) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (intendedReadoutExclusion setup parameter utility excludedPayoff) := by
  have sourceSome (final : setup.intendedProtocol.History)
      (supported : final ∈ (setup.intendedModel.runBehavioral intended
        (instructionCount setup.program + 1)).support) :
      ∃ terminal, setup.protocolReadout final.state = some terminal := by
    let certificate := setup.intended_bounded.wellFoundedHistories
    have terminal := setup.intendedModel.runBehavioralTerminalFrom_support_terminal certificate
      intended setup.intendedProtocol.initHistory final (by
        rw [setup.intendedModel.runBehavioralTerminalFrom_initHistory certificate intended
          setup.intended_bounded]
        exact supported)
    change final.state.elim False (ProtocolState.terminal setup.program) at terminal
    cases current : final.state with
    | none => simp only [current, Option.elim_none] at terminal
    | some point =>
        have stopped : ProtocolState.terminal setup.program point := by
          simpa only [current, Option.elim_some] using terminal
        obtain ⟨result, read⟩ :=
          ProtocolState.exists_readout_of_terminal setup.program point stopped
        exact ⟨result, by
          simpa only [Setup.protocolReadout, current, Option.bind_some] using read⟩
  let attach := fun readout : Option (Config Player L setup.program.terminalCtx) =>
    (readout, exclusionReadoutUtility setup parameter utility excludedPayoff readout)
  have source : intendedReadoutExclusion setup parameter utility excludedPayoff =
      attach ∘ fun final => setup.protocolReadout final.state := rfl
  rw [source, ← PMF.map_comp, ← honestLaw, PMF.map_comp]
  apply map_congr_on_support
  intro final supported
  have observed : sourceReadout setup timeouts leaks final.state ∈
      (((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioral
        (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment)
        targetFuel).map (fun last => sourceReadout setup timeouts leaks last.state)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  rw [honestLaw] at observed
  obtain ⟨original, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  obtain ⟨terminal, read⟩ := sourceSome original reached
  have nativeRead : sourceReadout setup timeouts leaks final.state = some terminal :=
    same.symm.trans read
  apply Prod.ext
  · rfl
  · funext who
    exact exclusionBase_eq_readout_of_readout setup timeouts parameter utility excludedPayoff leaks
      final.state terminal nativeRead who

end Readout

end Vegas
