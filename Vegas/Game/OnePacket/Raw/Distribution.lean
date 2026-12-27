module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.DisqualificationPayoff
public import Vegas.Game.OnePacket.Raw.Extension

@[expose] public section

/-! # From the one-packet game to the raw ledger, with results

A sequential equilibrium of the one-packet game extends to one of the raw ledger with the same joint
law of results and payoffs, if the audit deters every packet outside the menu
(`Vegas.raw_sequentialEquilibrium_of_onePacket`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {initial : PMF (reactiveApplication timeouts leaks).State}
  {scheduler : (reactiveApplication timeouts leaks).Scheduler}
  [(reactiveApplication timeouts leaks).FiniteNature initial scheduler]

local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "N" => ReactiveApplication.ResponseMenu.information
  (bounds.onePacketMenu timeouts leaks) initial horizon scheduler
local notation "R" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu timeouts leaks) initial horizon scheduler

/-- The audited raw extension of a one-packet equilibrium keeps its joint law of results and
settled payoffs and its complete normalized state law. Nobody is charged. -/
theorem raw_sequentialEquilibrium_of_onePacket {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (native : (N).BehavioralAssessment)
    (equilibrium : native.IsSequentialEquilibriumFor
      ((menu).decisionInformationAntichain initial horizon scheduler)
      (fun who site => native.truncatedContinuationContext site
        (fun final => disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
          final.state who)
        (2 * horizon + 1)))
    (service : EvidenceReportService (CountEvidence setup.informationGraph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage service observationRate deliveryRate)
    (deposit : Player → ℝ) (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀ (compliant : ((menu).protocol initial horizon scheduler).TerminalHistory)
      (deviating : ((raw).protocol initial horizon scheduler).TerminalHistory) who,
      disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
        deviating.1.state who -
        disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
          compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who) :
    let observe := (reactiveApplication timeouts leaks).stateTraffic
    let audit := countAudit timeouts leaks service.sample
    let base := disqualificationBase setup timeouts parameter utility disqualifiedPayoff leaks
    let payoff := TerminalAudit.utility base observe audit deposit
    let settle := TerminalAudit.settlement base observe audit deposit
    ∃ target : (R).BehavioralAssessment,
      bounds.ExtendsOnePacketAssessment timeouts leaks initial horizon scheduler native target ∧
      target.IsSequentialEquilibriumFor
        ((raw).decisionInformationAntichain initial horizon scheduler)
        (fun who site => target.truncatedContinuationContext site
          (fun history => payoff history.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((R).runBehavioral target.strategy (2 * horizon + 1)).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      ((R).runBehavioral target.strategy (2 * horizon + 1)).map (fun final =>
        (reactiveNormalization timeouts leaks).state final.state) =
          ((N).runBehavioral native.strategy (2 * horizon + 1)).map History.state ∧
      ((R).runBehavioral target.strategy (2 * horizon + 1)).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout setup timeouts leaks final.state, payoffs)) =
        ((N).runBehavioral native.strategy (2 * horizon + 1)).map
          (readoutDisqualification setup timeouts leaks bounds initial horizon scheduler parameter
            utility
            disqualifiedPayoff) := by
  intro observe audit base payoff settle
  have nativeSE := (native.isSequentialEquilibrium_iff_truncated_of_bounded (N)
    ((menu).decisionInformationAntichain initial horizon scheduler)
    ((menu).bounded initial horizon scheduler).wellFoundedHistories
    ((menu).bounded initial horizon scheduler)
    (fun who final => base final.state who)).mpr equilibrium
  obtain ⟨target, refinement, targetSE, clean, states, joint⟩ :=
    bounds.onePacket_raw_sequentialEquilibrium timeouts leaks initial horizon
      scheduler service observationRate deliveryRate delivery_nonnegative coverage base
      (disqualificationBase_normalization setup timeouts parameter utility disqualifiedPayoff leaks)
      deposit deposit_nonnegative sufficient native nativeSE
  refine ⟨target, refinement, targetSE, clean, states, ?_⟩
  let read := fun state : (reactiveApplication timeouts leaks).ProtocolState =>
    sourceReadout setup timeouts leaks state
  have normalized (state : (reactiveApplication timeouts leaks).ProtocolState) :
      read ((reactiveNormalization timeouts leaks).state state) = read state := by
    cases state <;> rfl
  have pairs := congrArg (PMF.map (Prod.map read id)) joint
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq,
    normalized] at pairs
  exact pairs

end Vegas
