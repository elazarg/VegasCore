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
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {initial : PMF (reactiveApplication deadlines leaks).State}
  {builder : (reactiveApplication deadlines leaks).Builder}
  [(reactiveApplication deadlines leaks).FiniteNature initial builder]

local notation "menu" => bounds.onePacketMenu deadlines leaks
local notation "raw" => bounds.rawMenu deadlines leaks
local notation "N" => ReactiveApplication.ResponseMenu.information
  (bounds.onePacketMenu deadlines leaks) initial horizon builder
local notation "R" => ReactiveApplication.ResponseMenu.information
  (bounds.rawMenu deadlines leaks) initial horizon builder

/-- The audited raw extension of a one-packet equilibrium keeps its joint law of results and
settled payoffs and its complete normalized state law. Nobody is charged. -/
theorem raw_sequentialEquilibrium_of_onePacket {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (onePacket : (N).BehavioralAssessment)
    (equilibrium : onePacket.IsSequentialEquilibriumFor
      ((menu).decisionInformationAntichain initial horizon builder)
      (fun who site => onePacket.truncatedContinuationContext site
        (fun final => disqualificationBase setup deadlines parameter utility disqualifiedPayoff
          leaks final.state who)
        (2 * horizon + 1)))
    (collector : EvidenceCollector (CountEvidence setup.programOrderGraph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (deposit : Player → ℝ) (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀ (compliant : ((menu).protocol initial horizon builder).TerminalHistory)
      (deviating : ((raw).protocol initial horizon builder).TerminalHistory) who,
      disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
        deviating.1.state who -
        disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
          compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who) :
    let observe := (reactiveApplication deadlines leaks).stateTraffic
    let audit := countAudit deadlines leaks collector.sample
    let base := disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
    let payoff := TerminalAudit.utility base observe audit deposit
    let settle := TerminalAudit.settlement base observe audit deposit
    ∃ target : (R).BehavioralAssessment,
      bounds.ExtendsOnePacketAssessment deadlines leaks initial horizon builder onePacket target ∧
      target.IsSequentialEquilibriumFor
        ((raw).decisionInformationAntichain initial horizon builder)
        (fun who site => target.truncatedContinuationContext site
          (fun history => payoff history.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((R).runBehavioral target.strategy (2 * horizon + 1)).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      ((R).runBehavioral target.strategy (2 * horizon + 1)).map (fun final =>
        (reactiveNormalization deadlines leaks).state final.state) =
          ((N).runBehavioral onePacket.strategy (2 * horizon + 1)).map History.state ∧
      ((R).runBehavioral target.strategy (2 * horizon + 1)).bind
        (fun final => (settle final.state).map fun payoffs =>
          (sourceReadout setup deadlines leaks final.state, payoffs)) =
        ((N).runBehavioral onePacket.strategy (2 * horizon + 1)).map
          (readoutDisqualification setup deadlines leaks bounds initial horizon builder parameter
            utility
            disqualifiedPayoff) := by
  intro observe audit base payoff settle
  have ledgerSE := (onePacket.isSequentialEquilibrium_iff_truncated_of_bounded (N)
    ((menu).decisionInformationAntichain initial horizon builder)
    ((menu).bounded initial horizon builder).wellFoundedHistories
    ((menu).bounded initial horizon builder)
    (fun who final => base final.state who)).mpr equilibrium
  obtain ⟨target, refinement, targetSE, clean, states, joint⟩ :=
    bounds.onePacket_raw_sequentialEquilibrium deadlines leaks initial horizon
      builder collector observationRate deliveryRate delivery_nonnegative coverage base
      (disqualificationBase_normalization setup deadlines parameter utility
        disqualifiedPayoff leaks)
      deposit deposit_nonnegative sufficient onePacket ledgerSE
  refine ⟨target, refinement, targetSE, clean, states, ?_⟩
  let read := fun state : (reactiveApplication deadlines leaks).ProtocolState =>
    sourceReadout setup deadlines leaks state
  have normalized (state : (reactiveApplication deadlines leaks).ProtocolState) :
      read ((reactiveNormalization deadlines leaks).state state) = read state := by
    cases state <;> rfl
  have pairs := congrArg (PMF.map (Prod.map read id)) joint
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq,
    normalized] at pairs
  exact pairs

end Vegas
