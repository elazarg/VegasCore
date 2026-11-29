module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound

@[expose] public section

/-! # History invariants of the existing stopped behavioral law -/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol

variable {Player : Type*} {protocol : ExecutionProtocol Player} [protocol.FiniteMovers]
  (model : InformationModel protocol)

/-- Induct over supported behavioral prefixes. The step may use the fact
that the current history was reached from the original start. -/
theorem runBehavioralFrom_support_history_induction
    (profile : ∀ who, model.BehavioralPolicy who) (start : protocol.History)
    (property : protocol.History → Prop) (initial : property start)
    (advance : ∀ elapsed history,
      history ∈ (model.runBehavioralFrom profile elapsed start).support →
      property history → ¬ protocol.terminal history.state →
      ∀ next ∈ (model.runBehavioralFrom profile 1 history).support, property next) :
    ∀ elapsed history, history ∈ (model.runBehavioralFrom profile elapsed start).support →
      property history := by
  intro elapsed
  induction elapsed with
  | zero =>
    intro history visited
    have same : history = start := (PMF.mem_support_pure_iff _ _).mp visited
    exact same ▸ initial
  | succ elapsed ih =>
    intro next visited
    rw [model.runBehavioralFrom_add, PMF.mem_support_bind_iff] at visited
    obtain ⟨history, reached, stepped⟩ := visited
    by_cases ended : protocol.terminal history.state
    · rw [model.runBehavioralFrom_of_terminal profile 1 ended, PMF.mem_support_pure_iff]
        at stepped
      exact stepped ▸ ih history reached
    · exact advance elapsed history reached (ih history reached) ended next stepped

/-- A property of full histories preserved by actual supported steps remains
true at every stopped endpoint. No state-only representation is required. -/
theorem runBehavioralUntil_support_history_closed
    (certificate : protocol.WellFoundedHistories)
    (profile : ∀ who, model.BehavioralPolicy who) (stopped : protocol.History → Prop)
    (property : protocol.History → Prop)
    (preserved : ∀ history, ¬ stopped history → ¬ protocol.terminal history.state →
      property history → ∀ next ∈ (model.runBehavioralFrom profile 1 history).support,
        property next)
    (start : protocol.History) (holds : property start) :
    ∀ final ∈ (model.runBehavioralUntil certificate profile stopped start).support,
      property final := by
  classical
  induction start using certificate.induction with
  | _ history ih =>
  intro final member
  by_cases halt : stopped history
  · rw [model.runBehavioralUntil_of_stopped certificate profile halt,
      PMF.mem_support_pure_iff] at member
    exact member ▸ holds
  by_cases ended : protocol.terminal history.state
  · rw [model.runBehavioralUntil_of_terminal certificate profile ended,
      PMF.mem_support_pure_iff] at member
    exact member ▸ holds
  rw [model.runBehavioralUntil_of_running certificate profile halt ended,
    PMF.mem_support_bind_iff] at member
  obtain ⟨next, supported, reached⟩ := member
  exact ih next (model.mem_support_runBehavioralFrom_one profile ended supported).1
    (preserved history halt ended holds next supported) final reached

end GameTheory.Protocol.InformationModel
