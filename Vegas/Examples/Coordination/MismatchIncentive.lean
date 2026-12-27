module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.DisclosureIncentive
public import Vegas.Examples.Coordination.SenderContinuation
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash

@[expose] public section

/-! # Mismatch probabilities required by the selected native venue law -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Enforcement GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler
local notation "bound" => ReactiveApplication.ResponseMenu.bounded (raw) initial horizon scheduler
local notation "recall" => ReactiveApplication.ResponseMenu.decisionRecall (raw) initial horizon
  scheduler
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- If a raw sequential equilibrium preserves the selected typed outcome law,
its response to the certified opera deviation must publish the contrary venue
with probability at least (50 − the sender's nominal deposit) / 60. -/
theorem preserving_requires_mismatch_mass (deposit : Player → ℝ) (funded : 0 ≤ deposit even)
    (a : (model).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (recall).decisionInformationAntichain
      (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state i))
    (preserves : ((raw).run initial horizon scheduler a.strategy).map
      (fun h => sourceReadout setup rt leaks h.state) =
      (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state)) :
    let p := (raw).decodeProfile initial horizon scheduler a.strategy
    let run := app.roundsFrom initial scheduler (discloseAtFirst true p) horizon
    (50 - deposit even) / 60 ≤ (run.toOuterMeasure
      {e | e.application.config.outputs (publicationEvent odd) =
        some (.success false)}).toReal := by
  classical
  intro p run
  let payoff := fun (h : ((raw).protocol initial horizon scheduler).History) (i : Player) =>
    TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state i
  let alternative := Function.update p even (p even)
  have same : alternative = p := Function.update_eq_self ..
  let : Finite ((raw).protocol initial horizon scheduler).History := (raw).finite_history ..
  have truncated := (a.isSequentialEquilibrium_iff_truncated_of_bounded (model)
    (recall).decisionInformationAntichain (bound).wellFoundedHistories (bound)
    (fun i h => payoff h i)).mp equilibrium
  have nash := ((a.isSequentialEquilibriumFor_iff_nash_and_unreached (model) (recall)
    (bound) payoff).mp truncated).2.1
  have admitted := (raw).decodeProfile_admissible initial horizon scheduler a.strategy
  have cap := disclosure_gross_bound deposit a.strategy ((isNash_iff_isεNash_zero _ _).mp nash)
    (p even) (admitted even)
  change expect (app.roundsFrom initial scheduler (discloseAtFirst true alternative) horizon)
    (fun e => base (app.finished e) even) ≤ _ at cap
  rw [same] at cap
  have prior := preserving_sender_payoff_le deposit funded a.strategy preserves
  let contrary : Set app.Execution :=
    {e | e.application.config.outputs (publicationEvent odd) = some (.success false)}
  let gross := fun e : app.Execution => base (app.finished e) even
  have result (e : app.Execution) (member : e ∈ run.support) :
      ∃ b : PublicationResult Bool,
        e.application.config.outputs (publicationEvent odd) = some b ∧
        gross e = publicationCash (.success true) b even := by
    have sender := disclosed_sender_publishes true venueOpeningPayoff deposit a equilibrium.1 p
      admitted rfl e member
    have path (k : Nat) (bounded : k ≤ horizon) (inside :
        e ∈ (app.roundsFrom initial scheduler (discloseAtFirst true p) k).support) :=
      app.raw_trace_roundsFrom initial horizon scheduler (discloseAtFirst true p) k bounded e inside
    obtain ⟨legal⟩ := path horizon le_rfl member
    rw [Nat.sub_self] at legal
    obtain ⟨left, right, stored, other, paid⟩ := native_settlement _ legal ⟨rfl, rfl⟩
    cases Option.some.inj (stored.symm.trans sender)
    exact ⟨right, other, paid even⟩
  have gap := expect_le_add_event_gap run contrary gross (fun _ => 16) 15
    (payoffIntegrable_of_bounded _ _ (C := 20) fun e =>
      (abs_of_nonneg (native_payment_mem ..).1).trans_le (native_payment_mem ..).2)
    (payoffIntegrable_constant ..) (fun e member different => by
      obtain ⟨b, value, paid⟩ := result e member
      rw [paid]
      rcases b with _ | (_ | _)
      all_goals first | exact (different value).elim | norm_num [publicationCash,
        CoordinationDisclosure.cash, even])
    (fun e member contrary => by
      obtain ⟨b, value, paid⟩ := result e member
      cases Option.some.inj (value.symm.trans contrary)
      rw [paid]
      norm_num [publicationCash, CoordinationDisclosure.cash, even])
  rw [expect_constant] at gap
  change expect run gross ≤ _ at cap
  change _ ≤ (run.toOuterMeasure contrary).toReal
  linarith

end Vegas.Examples.CoordinationService
