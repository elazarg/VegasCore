module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.MismatchIncentive
public import Vegas.Examples.Coordination.ReceiverActivation
public import Vegas.Examples.Coordination.ReceiverOptimality
public import Vegas.Examples.Coordination.ForcedDisclosure
public import Interaction.ReactiveRoundPaths

@[expose] public section

/-! # A necessary sender deposit for the selected native venue law -/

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
local notation "base" => exclusionBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- Every supported response to Alice's certified disclosure publishes opera
under a sequential assessment with a nonnegative receiver deposit. -/
theorem disclosure_induces_matching (deposit : Player → ℝ) (funded : 0 ≤ deposit odd)
    (a : (model).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (recall).decisionInformationAntichain
      (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state i))
    (final : app.Execution) (run : final ∈ (app.roundsFrom initial scheduler
      (discloseAtFirst true ((raw).decodeProfile initial horizon scheduler a.strategy))
      horizon).support) :
    final.application.config.outputs (publicationEvent odd) = some (.success true) := by
  let p := (raw).decodeProfile initial horizon scheduler a.strategy
  let q := discloseAtFirst true p
  have split : app.roundsFrom initial scheduler q horizon =
      (app.roundsFrom initial scheduler q 278).bind (app.runRounds scheduler q 1994) := by
    unfold ReactiveApplication.roundsFrom
    change initial.bind (fun s => app.runRounds scheduler q (278 + 1994) _) = _
    simp only [ReactiveApplication.runRounds_add, PMF.bind_bind]
  dsimp only [q, p] at split
  rw [split] at run
  obtain ⟨idle, atIdle, tailRun⟩ := (PMF.mem_support_bind_iff ..).mp run
  obtain ⟨window, clock, cursor⟩ := disclosed_receiver_window p idle atIdle
  have selected : scheduler idle.environmentRecall (idle.observeEnvironment app) =
      PMF.pure (.activate odd) := by
    change PMF.pure (PeriodicService.command compiled (Equiv.refl Bool) leaks
      idle.environmentRecall.length _) = _
    rw [cursor]; rfl
  let busy : app.Execution := {idle with environmentRecall := idle.environmentRecall ++
    [⟨idle.observeEnvironment app, .activate odd⟩]}
  have activated : idle.environmentStep app (.activate odd) = PMF.pure busy := by
    rw [ReactiveApplication.Execution.activation_samples]
    change (PMF.pure (∅ : Finset (MessageId Player))).map _ = _
    rw [PMF.pure_map]
    simp only [ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn_empty]; rfl
  obtain ⟨after, callback, later⟩ := (PMF.mem_support_bind_iff ..).mp tailRun
  change after ∈ (app.round scheduler q idle).support at callback
  rw [ReactiveApplication.round, selected, PMF.pure_bind, ReactiveApplication.dispatch, activated,
    PMF.pure_bind] at callback
  obtain ⟨x, chosen, rfl⟩ := (PMF.mem_support_map_iff ..).mp callback
  have forced := disclosed_forced_rounds a true 142
  change idle ∈ (app.roundsFrom initial scheduler q (136 + 142)).support at atIdle
  rw [forced] at atIdle
  obtain ⟨h, atH, positive⟩ := (raw).active_history_of_rounds initial horizon scheduler
    (forceCertificate a true) 278 1993 rfl idle busy odd atIdle
    (selected ▸ (PMF.mem_support_pure_iff ..).2 rfl)
    (activated ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  let c : app.Control := ⟨1993, some odd, busy⟩
  have legal := atH ▸ h.trace
  have actual := (raw).toRawTrace initial horizon scheduler legal
  have plays : x ∈ (p odd (busy.logs odd) (busy.observe app odd)).support := by
    change x ∈ (q odd (busy.logs odd) (busy.observe app odd)).support at chosen
    simpa [q, discloseAtFirst, odd, even] using chosen
  obtain ⟨site, seen, _⟩ := (raw).decoded_choice_at_callback initial horizon scheduler
    a.strategy odd 1993 busy legal x plays
  let hidden : (model).InformationHistory odd site.1 := ⟨h, by
    rw [seen]
    exact ((raw).info initial horizon scheduler odd h.trace).trans (by rw [atH]; rfl)⟩
  have believed := belief_support_after_certificate true a equilibrium.2 site
    (busy.logs odd) (busy.observe app odd) seen clock window.posted hidden positive
  have remembered : busy.logs even ≠ [] := by
    obtain ⟨first, rest, logs, _⟩ := first_action_of_posted_certificate true c actual clock
      window.posted
    rw [show busy.logs even = first :: rest from logs]; simp
  have rememberedAfter : (busy.respond app odd x).logs even ≠ [] := by
    rwa [app.respond_recall_other busy odd even (by decide) x]
  have continued := disclosed_later p true 1993 (busy.respond app odd x) rememberedAfter
  dsimp only [p] at continued
  rw [continued] at later
  apply window.optimal deposit funded a equilibrium.1 site _ _ seen hidden believed
  change app.finished final ∈ (app.finish initial horizon scheduler p h.state).support
  rw [atH]
  dsimp only [p]
  apply (PMF.mem_support_map_iff ..).2
  refine ⟨final, (PMF.mem_support_bind_iff ..).2 ⟨busy.respond app odd x, ?_, later⟩, rfl⟩
  exact (PMF.mem_support_map_iff ..).2 ⟨x, plays, rfl⟩

/-- Any native raw sequential equilibrium with nonnegative nominal deposits
that preserves the selected typed outcome law requires Alice to post at least
fifty. There is no upper or strict positivity assumption on Bob's deposit. -/
theorem sender_deposit_ge_of_preserving (deposit : Player → ℝ) (funded : ∀ i, 0 ≤ deposit i)
    (a : (model).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (recall).decisionInformationAntichain
      (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state i))
    (preserves : ((raw).run initial horizon scheduler a.strategy).map
      (fun h => sourceReadout setup rt leaks h.state) =
      (setup.intendedModel.runBehavioral assessment.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state)) :
    50 ≤ deposit even := by
  let q := discloseAtFirst true ((raw).decodeProfile initial horizon scheduler a.strategy)
  let run := app.roundsFrom initial scheduler q horizon
  let contrary := {e : app.Execution |
    e.application.config.outputs (publicationEvent odd) = some (.success false)}
  have lower := preserving_requires_mismatch_mass deposit (funded even) a equilibrium preserves
  have zero : run.toOuterMeasure contrary = 0 := by
    apply (PMF.toOuterMeasure_apply_eq_zero_iff ..).2
    apply Set.disjoint_left.mpr
    intro e reached wrong
    dsimp only [run, q] at reached
    have right := disclosure_induces_matching deposit (funded odd) a equilibrium e reached
    change e.application.config.outputs (publicationEvent odd) = some (.success false) at wrong
    rw [right] at wrong
    cases wrong
  dsimp only [run, q, contrary] at zero
  dsimp only at lower
  rw [zero, ENNReal.toReal_zero] at lower
  linarith

end Vegas.Examples.CoordinationService
