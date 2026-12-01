module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.Extension
public import Interaction.ReactivePolicyInvariant
public import Interaction.ReactiveMenuRationality
public import GameTheory.Analysis.Protocol.SupportedChoices
public import GameTheory.Math.Probability.ExpectationAlgebra

@[expose] public section

/-! # Forbidden packets at clean information sets in every sequential equilibrium -/

noncomputable section
namespace Vegas.EventGraphRuntime
open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => (reactiveApplication timeouts) leaks

/-- Silence preserves the sender-filtered input list under arbitrary opposing policies. -/
theorem silent_policy_own_inputs (players : Player → (app).Policy) (who : Player)
    (quiet : players who = fun _ _ => PMF.pure ⟨none⟩) (own : List (Message Player (app).Payload)) :
    (app).PolicyInvariant players (fun e => e.network.inputs.filter
      (fun m => decide (m.sender = who)) = own) := by
  constructor
  · intro e actor action before selected
    by_cases same : actor = who
    · subst actor
      rw [quiet] at selected
      obtain rfl := (PMF.mem_support_pure_iff ..).1 selected
      exact before
    · rcases action with ⟨_ | material⟩
      · exact before
      · change (e.network.inputs ++ [_]).filter _ = _
        simpa only [List.filter_append, List.filter_cons, Message.sender, decide_eq_true_eq,
          same, ↓reduceIte, List.filter_nil, List.append_nil] using before
  · intro e next cmd before moved
    rw [(app).environmentStep_inputs e next cmd moved]
    exact before

private theorem info_control (m : (app).ResponseMenu) (initial : PMF (app).State) (horizon : Nat)
    (scheduler : (app).Scheduler) (who : Player)
    (site : (m.information initial horizon scheduler).InformationSite who)
    (past : List (app).PlayerEntry) (view : (app).PlayerView)
    (seen : site.1 = some (past, view))
    (h : (m.information initial horizon scheduler).InformationHistory who site.1) :
    ∃ remaining e, h.1.state = some ⟨remaining, some who, e⟩ ∧
      e.logs who = past ∧ e.observe (app) who = view := by
  obtain ⟨c, state, active⟩ := (app).control_of_active initial horizon scheduler
    (m.toRawHistory _ _ _ h.1) who (InformationModel.InformationSite.active _ site h)
  change h.1.state = some c at state
  obtain ⟨n, actor, e⟩ := c
  change actor = some who at active
  subst actor
  have info := h.2.trans seen
  change (m.signals _ _ _).infoOf who h.1.trace = _ at info
  rw [m.info, state, ReactiveApplication.observe, ite_eq_left rfl] at info
  exact ⟨n, e, state, congrArg Prod.fst (Option.some.inj info),
    congrArg Prod.snd (Option.some.inj info)⟩

/-- From a clean own record silence avoids all count charges, whatever the other
players submit. A strictly funded forbidden packet is therefore absent from every
sequentially rational strategy at that information set, including off path. -/
theorem forbidden_choice_not_supported [Finite Player] (m : (app).ResponseMenu)
    (initial : PMF (app).State) (horizon : Nat) (scheduler : (app).Scheduler)
    [(app).FiniteNature initial scheduler]
    (service : EvidenceReportService (CountEvidence graph))
    (observation delivery : Player → ℝ) (delivery_nonnegative : ∀ who, 0 ≤ delivery who)
    (coverage : CountEvidenceCoverage service observation delivery)
    (base : (app).ProtocolState → Player → ℝ) (deposit : Player → ℝ) (who : Player)
    (low high : ℝ) (range : ∀ s, low ≤ base s who ∧ base s who ≤ high)
    (positive : 0 ≤ deposit who)
    (strict : high - low < observation who * delivery who * deposit who)
    (assessment : (m.information initial horizon scheduler).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational
      (m.bounded initial horizon scheduler).wellFoundedHistories
      (fun i h => TerminalAudit.utility base (app).stateTraffic
        ((countAudit timeouts) leaks service.sample) deposit h.state i))
    (site : (m.information initial horizon scheduler).InformationSite who)
    (past : List (app).PlayerEntry) (view : (app).PlayerView) (seen : site.1 = some (past, view))
    (clean : ∀ msg ∈ (app).outputs past, countPermits ((app).outputs past) msg = true)
    (silence : m.Admissible initial horizon scheduler who (fun _ _ => PMF.pure ⟨none⟩))
    (choice : (m.information initial horizon scheduler).Choice who site.1)
    (material : (app).Submission) (sent : choice.1 = some ⟨some material⟩)
    (forbidden : countPermits ((app).outputs past)
      ((localEnvelope timeouts) leaks who past view material) = false) :
    choice ∉ (assessment.strategy who site.1).support := by
  classical
  let model := m.information initial horizon scheduler
  let bound := m.bounded initial horizon scheduler
  let certificate := bound.wellFoundedHistories
  let audit := (countAudit timeouts) leaks service.sample
  let pay := fun h : (m.protocol initial horizon scheduler).History =>
    TerminalAudit.utility base (app).stateTraffic audit deposit h.state who
  let quiet : (app).Policy := fun _ _ => PMF.pure ⟨none⟩
  let alt := m.restrictPolicy initial horizon scheduler who quiet
  let players := m.decodeProfile initial horizon scheduler assessment.strategy
  apply assessment.not_supported_choice_of_uniform_gap
    (model.runBehavioralTerminalFrom certificate) site (model.runnerFactorsAt_terminal certificate
      (m.decisionRecall initial horizon scheduler).actsOnceWhereItMatters
      (m.informationSite_allNonterminal initial horizon scheduler who site)) pay
    (rational who site) (fun _ => payoffIntegrable_of_finite _ _) choice alt
    (high - observation who * delivery who * deposit who) low (by linarith)
  · intro h
    obtain ⟨n, e, state, past', view'⟩ := info_control m initial horizon scheduler who site
      past view seen h
    let run := model.runBehavioralTerminalFrom certificate (Profile.update
      (sig := model.behavioralSignature) assessment.strategy who
      ((assessment.strategy who).commit site.1 choice)) h.1
    let amount := fun k : (m.protocol initial horizon scheduler).History =>
      TerminalAudit.charge (app).stateTraffic audit k.state who
    have prob := countForbidden_collection_committed m initial horizon scheduler certificate
      service observation delivery delivery_nonnegative coverage assessment.strategy h.1 who n e
      state site.1 choice h.2 material sent (by rwa [past', view'])
    change observation who * delivery who ≤ expect run amount at prob
    have upper := expect_le_const run (fun k => base k.state who) (payoffIntegrable_of_finite ..)
      high (fun k _ => (range k.state).2)
    change expect run (fun k => base k.state who - amount k * deposit who) ≤ _
    rw [expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..),
      expect_mul_const]
    linarith [mul_le_mul_of_nonneg_right prob positive]
  · intro h
    obtain ⟨n, e, state, log, _⟩ := info_control m initial horizon scheduler who site
      past view seen h
    let updated := Function.update players who quiet
    let run := model.runBehavioralTerminalFrom certificate (Profile.update
      (sig := model.behavioralSignature) assessment.strategy who alt) h.1
    have physical : run.map History.state = (app).finish initial horizon scheduler updated
        h.1.state := by
      unfold run
      rw [model.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded certificate bound]
      exact m.run_deviation_eq_finish initial horizon scheduler assessment.strategy players
        (m.decodeProfile_admissible _ _ _ _) (fun k i => congrFun (m.restrict_decode_embedPolicy
          initial horizon scheduler i (assessment.strategy i)) _) who quiet silence h.1
    have trace := state ▸ m.toRawTrace initial horizon scheduler h.1.trace
    have recalled : e.InputRecall (app) := (app).history_inputRecall _ _ _ trace
    have old := recalled who
    rw [log] at old
    change low ≤ expect run pay
    rw [← expect_constant run low]
    apply expect_mono _ (payoffIntegrable_constant ..) (payoffIntegrable_of_finite ..)
    intro k positiveMass
    have present : k.state ∈ (run.map History.state).support :=
      (PMF.mem_support_map_iff ..).2 ⟨k, positiveMass, rfl⟩
    rw [physical, state] at present
    change k.state ∈ (((updated who _ _).map _).bind _ |>.map (app).finished).support at present
    rw [show updated who = quiet from Function.update_self ..] at present
    change k.state ∈ (((PMF.pure _).map _).bind _ |>.map (app).finished).support at present
    rw [PMF.pure_map, PMF.pure_bind] at present
    obtain ⟨final, reached, finalState⟩ := (PMF.mem_support_map_iff ..).1 present
    have keep := silent_policy_own_inputs updated who (Function.update_self ..) ((app).outputs past)
    have own := keep.runRounds scheduler n (e.respond (app) who ⟨none⟩) final old reached
    have inputs := (app).stateTraffic_inputs initial horizon scheduler (m.toRawTrace _ _ _ k.trace)
    rw [← finalState] at inputs
    change ((app).stateTraffic ((app).finished final)).map
      ReactiveApplication.TrafficRecord.envelope = final.network.inputs at inputs
    have noCharge : TerminalAudit.charge (app).stateTraffic audit
        ((app).finished final) who = 0 := by
      apply (app).sampledTrafficAudit_sound _ _ _ _ _ _ (service.sample_authentic _)
      intro rec member author
      change countPermits (((app).stateTraffic ((app).finished final)).map
        ReactiveApplication.TrafficRecord.envelope) rec.envelope = true
      rw [inputs]
      change rec.envelope.sender = who at author
      have emitted := List.mem_map_of_mem (f := ReactiveApplication.TrafficRecord.envelope) member
      rw [inputs] at emitted
      have found : rec.envelope ∈ (app).outputs past := by
        rw [← own]
        exact List.mem_filter.mpr ⟨emitted, decide_eq_true author⟩
      rw [countPermits_congr final.network.inputs ((app).outputs past) rec.envelope (by
        intro other
        unfold EarlierOwnPacket
        rw [← own, List.mem_filter]
        simp only [decide_eq_true_eq]
        rw [author]
        tauto)]
      exact clean _ found
    change low ≤ base k.state who - TerminalAudit.charge (app).stateTraffic audit k.state who * _
    rw [← finalState, noCharge, zero_mul, sub_zero]
    exact (range _).1

/-- The same restriction on the packets emitted by the decoded physical policy. -/
theorem countPermits_of_supported_submission [Finite Player] (m : (app).ResponseMenu)
    (initial : PMF (app).State) (horizon : Nat) (scheduler : (app).Scheduler)
    [(app).FiniteNature initial scheduler]
    (service : EvidenceReportService (CountEvidence graph))
    (observation delivery : Player → ℝ) (delivery_nonnegative : ∀ who, 0 ≤ delivery who)
    (coverage : CountEvidenceCoverage service observation delivery)
    (base : (app).ProtocolState → Player → ℝ) (deposit : Player → ℝ) (who : Player)
    (low high : ℝ) (range : ∀ s, low ≤ base s who ∧ base s who ≤ high)
    (positive : 0 ≤ deposit who)
    (strict : high - low < observation who * delivery who * deposit who)
    (assessment : (m.information initial horizon scheduler).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational
      (m.bounded initial horizon scheduler).wellFoundedHistories
      (fun i h => TerminalAudit.utility base (app).stateTraffic
        ((countAudit timeouts) leaks service.sample) deposit h.state i))
    (site : (m.information initial horizon scheduler).InformationSite who)
    (past : List (app).PlayerEntry) (view : (app).PlayerView) (seen : site.1 = some (past, view))
    (clean : ∀ msg ∈ (app).outputs past, countPermits ((app).outputs past) msg = true)
    (silence : m.Admissible initial horizon scheduler who (fun _ _ => PMF.pure ⟨none⟩))
    (material : (app).Submission)
    (chosen : ⟨some material⟩ ∈
      (m.decodeProfile initial horizon scheduler assessment.strategy who past view).support) :
    countPermits ((app).outputs past) ((localEnvelope timeouts) leaks who past view material) =
      true := by
  classical
  by_contra! bad
  change _ ∈ ((app).decodePolicy (m.embedPolicy initial horizon scheduler who
    (assessment.strategy who)) past view).support at chosen
  rw [ReactiveApplication.decodePolicy, ReactiveApplication.ResponseMenu.embedPolicy,
    PMF.map_comp] at chosen
  obtain ⟨decision, supported, sent⟩ := (PMF.mem_support_map_iff ..).1 chosen
  obtain ⟨action, _, valid⟩ := decision.2
  change decision.1.getD ⟨none⟩ = ⟨some material⟩ at sent
  rw [valid, Option.getD_some] at sent
  subst action
  obtain ⟨record, isSite⟩ := site
  change record = some (past, view) at seen
  subst record
  exact forbidden_choice_not_supported m initial horizon scheduler service observation delivery
    delivery_nonnegative coverage base deposit who low high range positive strict assessment
    rational ⟨_, isSite⟩ past view rfl clean silence decision material valid
    (Bool.eq_false_iff.mpr bad) supported

end Vegas.EventGraphRuntime
