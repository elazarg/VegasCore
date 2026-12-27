module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash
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
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- Every supported response to Alice's certified disclosure publishes opera
under a sequential assessment with a nonnegative receiver deposit. -/
theorem disclosure_induces_matching
    {gross : app.ProtocolState → Player → ℝ} (opening : SenderOpeningPayoff gross)
    (receiver : ∀ s, gross s odd = base s odd) (deposit : Player → ℝ) (funded : 0 ≤ deposit odd)
    (a : (model).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (recall).decisionInformationAntichain
      (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i))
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
  apply window.optimal opening receiver deposit funded a equilibrium.1 site _ _ seen hidden believed
  change app.finished final ∈ (app.finish initial horizon scheduler p h.state).support
  rw [atH]
  dsimp only [p]
  apply (PMF.mem_support_map_iff ..).2
  refine ⟨final, (PMF.mem_support_bind_iff ..).2 ⟨busy.respond app odd x, ?_, later⟩, rfl⟩
  exact (PMF.mem_support_map_iff ..).2 ⟨x, plays, rfl⟩

/-- For any publication table with positive sender survival and the venue
receiver preferences, the disclosure secures the opera-match payoff. Its
advantage over the selected source law must fit within the quarter audit. -/
theorem certified_match_gain_le_charge
    (cash : PublicationResult Bool → PublicationResult Bool → Player → ℝ)
    (noPay : ∀ a b i, (if i then b else a) = .failure → cash a b i = 0)
    (opening : SenderOpeningPayoff
      (disqualificationBase setup rt (fun _ => ()) (publicationUtility cash) (fun _ => 0) leaks))
    (receiver : ∀ s, disqualificationBase setup rt (fun _ => ()) (publicationUtility cash)
      (fun _ => 0) leaks s odd = base s odd)
    (intended : setup.intendedModel.BehavioralAssessment) (deposit : Player → ℝ)
    (funded : ∀ i, 0 ≤ deposit i) (a : (model).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (recall).decisionInformationAntichain
      (bound).wellFoundedHistories (fun i h => TerminalAudit.utility
        (disqualificationBase setup rt (fun _ => ()) (publicationUtility cash) (fun _ => 0) leaks)
        app.stateTraffic (audit) deposit h.state i))
    (preserves : ((raw).run initial horizon scheduler a.strategy).map
      (fun h => sourceReadout setup rt leaks h.state) =
      (setup.intendedModel.runBehavioral intended.strategy (instructionCount program + 1)).map
        (fun h => setup.protocolReadout h.state)) :
    cash (.success true) (.success true) even -
      expect (setup.intendedModel.runBehavioral intended.strategy (instructionCount program + 1))
        (publicationReward cash · even) ≤ deposit even / 4 := by
  classical
  let := specification.finiteNature
  let : Finite ((raw).protocol initial horizon scheduler).History := (raw).finite_history ..
  let gross := disqualificationBase setup rt (fun _ => ()) (publicationUtility cash) (fun _ => 0)
      leaks
  let payoff := fun (h : ((raw).protocol initial horizon scheduler).History) i =>
    TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i
  have trunc := (a.isSequentialEquilibrium_iff_truncated_of_bounded (model)
    (recall).decisionInformationAntichain (bound).wellFoundedHistories (bound)
    (fun i h => payoff h i)).mp equilibrium
  have nash := ((a.isSequentialEquilibriumFor_iff_nash_and_unreached (model) (recall)
    (bound) payoff).mp trunc).2.1
  let p := (raw).decodeProfile initial horizon scheduler a.strategy
  let q := discloseAtFirst true p
  let run := app.roundsFrom initial scheduler q horizon
  let bill := fun s => TerminalAudit.charge app.stateTraffic (audit) s even
  have admitted := (raw).decodeProfile_admissible initial horizon scheduler a.strategy
  have update : Function.update p even (q even) = q := by
    funext i past view
    by_cases h : i = even
    · subst i; rw [Function.update_self]
    · simp [q, discloseAtFirst, h]
  have physical : app.finish initial horizon scheduler (Function.update p even (q even)) none =
      run.map app.finished := by
    rw [update]
    simp only [run, ReactiveApplication.finish, ReactiveApplication.roundsFrom, PMF.map_bind]
  have compared := native_deviation_gain_le_audit wellFormed intended a.strategy
    (audit) deposit 0 ((isNash_iff_isεNash_zero _ _).mp nash) preserves even (q even)
    (disclose_admitted true p admitted even)
  let mean := expect (setup.intendedModel.runBehavioral intended.strategy
    (instructionCount program + 1)) (publicationReward cash · even)
  let prior := expect ((raw).run initial horizon scheduler a.strategy) (fun h => bill h.state)
  change expect (app.finish initial horizon scheduler (Function.update p even (q even)) none)
    (fun s => gross s even) - mean ≤
    (expect (app.finish initial horizon scheduler (Function.update p even (q even)) none) bill -
      prior) * deposit even + 0 at compared
  rw [physical, expect_map, expect_map, add_zero] at compared
  have payment (e : app.Execution) (reached : e ∈ run.support) :
      gross (app.finished e) even = cash (.success true) (.success true) even := by
    dsimp only [run, q] at reached
    have sender := disclosed_sender_publishes true opening deposit a equilibrium.1 p admitted rfl
      e reached
    dsimp only [p] at reached
    have matched := disclosure_induces_matching opening receiver deposit (funded odd) a equilibrium
      e reached
    have trace (k : Nat) (bounded : k ≤ horizon)
        (inside : e ∈ (app.roundsFrom initial scheduler (discloseAtFirst true
          ((raw).decodeProfile initial horizon scheduler a.strategy)) k).support) :=
      app.raw_trace_roundsFrom initial horizon scheduler _ k bounded e inside
    obtain ⟨legal⟩ := trace horizon le_rfl reached
    rw [Nat.sub_self] at legal
    obtain ⟨x, y, first, second, paid⟩ := publication_settlement cash noPay _ legal ⟨rfl, rfl⟩
    cases Option.some.inj (first.symm.trans sender)
    cases Option.some.inj (second.symm.trans matched)
    exact paid even
  have paid : expect run (fun e => gross (app.finished e) even) =
      cash (.success true) (.success true) even := by
    rw [expect_congr_on_support payment, expect_constant]
  have charged : expect run (fun e => bill (app.finished e)) = 1/4 := by
    rw [expect_congr_on_support (fun e member => disclosure_terminal_charge true p e member),
      expect_constant]
  have nonnegative : 0 ≤ prior := expect_nonneg _ _ fun _ _ => (TerminalAudit.charge_mem_Icc ..).1
  dsimp only [Function.comp_def] at compared
  rw [paid, charged] at compared
  change _ - mean ≤ _
  nlinarith [mul_nonneg nonnegative (funded even)]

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
  have gain := certified_match_gain_le_charge publicationCash publicationCash_default
    venueOpeningPayoff (fun _ => rfl) assessment deposit funded a equilibrium preserves
  have mean := intended_expected_payoff even
  change expect _ (publicationReward publicationCash · even) = 7 / 2 at mean
  rw [mean] at gain
  change 16 - 7 / 2 ≤ deposit even / 4 at gain
  linarith

end Vegas.Examples.CoordinationService
