module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.RawEquilibrium

@[expose] public section

/-! # Unaudited Odds–Evens and the uniform funding certificate -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw

open SourceProgram Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvensLedger

local notation "rt" => OddsEvensLedger.deadlines
local notation "one" => OddsEvens.bounds.onePacketMenu rt leaks
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "base" => disqualificationBase OddsEvens.setup rt (fun _ => ())
  OddsEvens.sourceUtility (fun _ => 0) leaks
local notation "read" => readoutDisqualification OddsEvens.setup rt leaks OddsEvens.bounds
  initial horizon OddsEvensLedger.builder (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0)

/-- Without audit transfers the raw game admits a sequential equilibrium. Finite-game
existence does not select which joint law occurs in that equilibrium. -/
theorem unaudited_raw_equilibrium_exists :
    ∃ assessment : ((raw).information initial horizon OddsEvensLedger.builder).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon
        OddsEvensLedger.builder) ((raw).bounded initial horizon
          OddsEvensLedger.builder).wellFoundedHistories
        (fun who h => base h.state who) := by
  exact ((raw).information initial horizon OddsEvensLedger.builder).exists_sequentialEquilibrium
    ((raw).decisionRecall initial horizon OddsEvensLedger.builder)
      (fun _ _ => Classical.arbitrary _)
    _ ((raw).bounded initial horizon OddsEvensLedger.builder).wellFoundedHistories

/-- In the one-packet game an equilibrium without transfers realizes the fair joint law. -/
theorem fair_unaudited_onePacket_equilibrium :
    ∃ assessment : ((one).information initial horizon OddsEvensLedger.builder).BehavioralAssessment,
      assessment.IsSequentialEquilibrium ((one).decisionInformationAntichain initial horizon
        OddsEvensLedger.builder) ((one).bounded initial horizon
          OddsEvensLedger.builder).wellFoundedHistories
        (fun who h => base h.state who) ∧
      ((one).run initial horizon OddsEvensLedger.builder assessment.strategy).map read =
        OddsEvens.uniformJointDistribution := by
  let := specification.finiteNature
  obtain ⟨target, _, sequential, _, law⟩ :=
    abstract_onePacket_sequentialEquilibrium_preserved (deadlines := rt)
      (fun _ => ()) OddsEvens.sourceUtility (fun _ => 0) OddsEvens.wellFormed
      timely.reaction timely.inclusion timely.completes specification.meets
      specification.disqualifiedPayoff_le OddsEvens.uniformAssessment
        OddsEvens.uniformAssessment_equilibrium
      OddsEvens.outputValues OddsEvens.candidateCapacity
  exact ⟨target, (target.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    ((one).bounded initial horizon OddsEvensLedger.builder).wellFoundedHistories
    ((one).bounded initial horizon OddsEvensLedger.builder) _).2 sequential,
    law.trans OddsEvens.uniform_source_joint_distribution⟩

/-- Even the two successful fair payoff rows rule out a zero uniform funding gap.
This lower bound is about the certificate, independently of actual incentives to attempt. -/
theorem fair_payoffs_force_funding (spec : ClientSpec OddsEvens.setup rt leaks
    OddsEvens.bounds horizon OddsEvensLedger.builder (fun _ => ()) OddsEvens.sourceUtility
      (fun _ => 0))
    (who : Bool) :
    52 ≤ spec.observationRate who * spec.deliveryRate who * spec.game.deposit who := by
  obtain ⟨target, _, fair⟩ := fair_unaudited_onePacket_equilibrium
  let bound := (one).bounded initial horizon OddsEvensLedger.builder
  have attained (e o : Bool) :
      ∃ h : ((one).protocol initial horizon OddsEvensLedger.builder).TerminalHistory,
        base h.1.state who = OddsEvens.cash (.success e) (.success o) who := by
    have pair : (e, o) ∈ ((uniformLaw Bool).bind fun a =>
        (uniformLaw Bool).map fun b => (a,b)).support := by
      exact (PMF.mem_support_bind_iff ..).2 ⟨e, mem_support_uniformLaw _, (PMF.mem_support_map_iff
        ..).2 ⟨o, mem_support_uniformLaw _, rfl⟩⟩
    have reached : (some (OddsEvens.bitConfig e o), fun actor =>
        (OddsEvens.cash (.success e) (.success o) actor : ℝ)) ∈
          OddsEvens.uniformJointDistribution.support :=
      (PMF.mem_support_map_iff _ _ _).2 ⟨(e, o), pair, rfl⟩
    change _ ∈ OddsEvens.uniformJointDistribution.support at reached
    rw [← fair] at reached
    obtain ⟨h, visited, same⟩ := (PMF.mem_support_map_iff _ _ _).1 reached
    exact ⟨⟨h, ((one).information initial horizon
      OddsEvensLedger.builder).runBehavioralFrom_terminal_of_bound
      target.strategy bound _ h visited⟩, congrArg (fun p => p.2 who) same⟩
  obtain ⟨low, lowValue⟩ := attained false (!who)
  obtain ⟨high, highValue⟩ := attained false who
  let inclusion := OddsEvens.bounds.onePacketMenu_in_raw rt leaks
  let rawHigh : ((raw).protocol initial horizon OddsEvensLedger.builder).TerminalHistory :=
    ⟨inclusion.history initial horizon OddsEvensLedger.builder high.1, high.2⟩
  have funded := spec.funded low rawHigh who
  change base high.1.state who - base low.1.state who ≤ _ at funded
  rw [highValue, lowValue] at funded
  cases who <;> norm_num [OddsEvens.cash, OddsEvens.even] at funded ⊢ <;> exact funded

end Vegas.Examples.OddsEvensRaw
