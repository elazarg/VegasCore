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
does so with the fraction of its main law it keeps. Whatever such a profile does
elsewhere, it has a whole-run law within the missing mass in total variation of
the as-if-honest law, from initialization and from every history
(`Vegas.onePacket_withinTV_honest`, `Vegas.onePacket_continuation_withinTV_honest`).
The missing mass is at most the number of players times the fuel times one
minus the retention, uniformly over what the profile does off that support.

At the full intended source budget, where as-if-honest play has its readout law, the
joint law of typed readout and exclusion payoff of every such profile is within
that bound of the intended joint law
(`Vegas.onePacket_readout_exclusion_withinTV`).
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

/-- **Continuations near as-if-honest play.** From every history, a profile
dominating as-if-honest play from it with retention `retention ∈ [0, 1]` has,
at every fuel, a continuation within `|Player| * fuel * (1 - retention)` in
total variation of the as-if-honest continuation. -/
theorem onePacket_continuation_withinTV_honest
    (assessment : setup.intendedModel.BehavioralAssessment) {retention : ℝ}
    (nonnegative : 0 ≤ retention) (le_one : retention ≤ 1)
    (profile : ∀ who,
      (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy who)
    (start : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History)
    (dominates : DominatesHonestFrom setup timeouts leaks bounds initial horizon scheduler
      assessment
      retention profile start) (fuel : Nat) :
    PMF.WithinTV ((Fintype.card Player * fuel : ℕ) * (1 - retention))
      ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioralFrom
        (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment) fuel start)
      ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioralFrom
        profile fuel start) :=
  (InformationModel.runBehavioralFrom_withinTV_of_supported_choices
    (onePacketModel setup timeouts leaks bounds initial horizon scheduler) _ profile retention
      nonnegative
    le_one start dominates fuel).mono (one_sub_pow_le_mul nonnegative _)

/-- **The whole run near as-if-honest play.** From initialization, a profile
dominating as-if-honest play with retention `retention ∈ [0, 1]` has a run
within `|Player| * fuel * (1 - retention)` in total variation of the
as-if-honest run. -/
theorem onePacket_withinTV_honest
    (assessment : setup.intendedModel.BehavioralAssessment) {retention : ℝ}
    (nonnegative : 0 ≤ retention) (le_one : retention ≤ 1)
    (profile : ∀ who,
      (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy who)
    (dominates : DominatesHonestFrom setup timeouts leaks bounds initial horizon scheduler
      assessment
      retention profile ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
        scheduler).initHistory) (fuel : Nat) :
    PMF.WithinTV ((Fintype.card Player * fuel : ℕ) * (1 - retention))
      ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioral
        (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment) fuel)
      ((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioral
        profile fuel) :=
  onePacket_continuation_withinTV_honest setup timeouts leaks bounds initial horizon scheduler
    assessment
    nonnegative le_one profile _ dominates fuel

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

/-- **The readout and exclusion law under trembles.** At the complete intended
source budget, an exact honest readout law gives the intended joint law within
`|Player| * targetFuel * (1 - retention)` for every dominated native profile. -/
theorem onePacket_readout_exclusion_withinTV
    (assessment : setup.intendedModel.BehavioralAssessment)
    (intended : ∀ who, setup.intendedModel.BehavioralPolicy who) (targetFuel : Nat)
    (honestLaw : ((onePacketModel setup timeouts leaks bounds initial horizon
      scheduler).runBehavioral
        (honestProfile setup timeouts leaks bounds initial horizon scheduler assessment)
        targetFuel).map (fun final => sourceReadout setup timeouts leaks final.state) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => setup.protocolReadout final.state))
    {retention : ℝ} (nonnegative : 0 ≤ retention) (le_one : retention ≤ 1)
    (profile : ∀ who,
      (onePacketModel setup timeouts leaks bounds initial horizon scheduler).BehavioralPolicy who)
    (dominates : DominatesHonestFrom setup timeouts leaks bounds initial horizon scheduler
      assessment
      retention profile ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
        scheduler).initHistory) :
    PMF.WithinTV ((Fintype.card Player * targetFuel : ℕ) * (1 - retention))
      (((onePacketModel setup timeouts leaks bounds initial horizon scheduler).runBehavioral profile
        targetFuel).map
          (readoutExclusion setup timeouts leaks bounds initial horizon scheduler parameter utility
            excludedPayoff))
      ((setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (intendedReadoutExclusion setup parameter utility excludedPayoff)) := by
  have joint := onePacket_honest_readout_exclusion_distribution setup timeouts leaks bounds initial
    horizon
    scheduler parameter utility excludedPayoff assessment intended targetFuel honestLaw
  have close := ((onePacket_withinTV_honest setup timeouts leaks bounds initial horizon scheduler
    assessment nonnegative le_one profile dominates targetFuel).map
      (readoutExclusion setup timeouts leaks bounds initial horizon scheduler parameter utility
        excludedPayoff)).symm
  rw [joint] at close
  exact close

end Readout

end Vegas
