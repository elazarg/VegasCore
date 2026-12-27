module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Receiver
public import Vegas.Game.OnePacket.Raw.CountDeterrence
public import Vegas.Ledger.Audit.ThinnedCollection

@[expose] public section

/-! # The receiver's interim response before the sender's event closes -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Math.Probability
  GameTheory.Enforcement GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)
private def full : Chance := ⟨1, zero_le_one, le_rfl⟩

private theorem perfect_sample (items : List (CountEvidence nativeGraph)) :
    (EvidenceReportService.thinned full full).sample items = PMF.pure items := by
  unfold EvidenceReportService.sample
  rw [show (EvidenceReportService.thinned full full).observations items = PMF.pure items from
    mix_one .., PMF.pure_bind, EvidenceReportService.thinned_delivered_distribution]
  exact mix_one ..

private theorem interim_forbidden (view : app.PlayerView)
    (empty : view.application.publicView.observation.completionOrder = [])
    (material : app.Submission) :
    countPermits (app.outputs []) (localEnvelope deadlines leaks bob [] view material) = false := by
  by_contra! permitted
  let msg := localEnvelope deadlines leaks bob [] view material
  obtain ⟨valid, lawful, _⟩ :=
    (countPermits_eq_true_iff ..).mp (Bool.eq_true_of_not_eq_false permitted)
  obtain ⟨event, named, issued⟩ := (WitnessedPacket.tokenValid_iff msg.payload).mp valid
  have owned : nativeGraph.actor? event = some bob := lawful.actor named
  have earlier : ∀ e : nativeGraph.EventId, nativeGraph.actor? e = some bob →
      ∃ pre, pre ∈ nativeGraph.order.predecessors e := by decide
  obtain ⟨pre, required⟩ := earlier event owned
  change view.application.publicView.tokenFor msg.payload.call = some ⟨event⟩ at issued
  rw [PublicView.tokenFor, named, Option.bind_some] at issued
  have done := ((view.application.publicView.readinessToken?_eq_some_iff ..).1 issued).2
    pre required
  rw [empty] at done
  exact List.not_mem_nil done

private def base (reward forfeit : ℝ) :=
  baseUtility setup deadlines leaks (fun source => forfeitUtility program forfeit
    (grossUtility reward) (setup.parameterOutcome parameter source))

private theorem bob_base (reward forfeit : ℝ) (penalty : 0 ≤ forfeit) (s : app.ProtocolState) :
    -forfeit ≤ base reward forfeit s bob ∧ base reward forfeit s bob ≤ 1 := by
  change -forfeit ≤ (sourceReadout setup deadlines leaks s).elim 0 _ ∧
    (sourceReadout setup deadlines leaks s).elim 0 _ ≤ 1
  cases sourceReadout setup deadlines leaks s with
  | none => exact ⟨neg_nonpos.mpr penalty, zero_le_one⟩
  | some source =>
    let outcome := setup.parameterOutcome parameter source
    have gross := bob_gross_bounds reward outcome
    have count : failedReveals program bob outcome.2 ≤ 1 := by
      unfold failedReveals
      change (List.filter _ [_, _]).length ≤ 1
      rw [List.filter_cons, List.filter_cons, List.filter_nil]
      change (if !((bobResult outcome.2).isSuccess) then [_] else []).length ≤ 1
      split <;> decide
    have amount := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count :
      (failedReveals program bob outcome.2 : ℝ) ≤ (1 : ℕ)) penalty
    simp only [Nat.cast_one, mul_one] at amount
    change -forfeit ≤ grossUtility reward outcome bob - forfeit * _ ∧
      grossUtility reward outcome bob - forfeit * _ ≤ 1
    constructor <;> linarith [gross.1, gross.2, mul_nonneg penalty
      (Nat.cast_nonneg (α := ℝ) (failedReveals program bob outcome.2))]

theorem receiver_payoff_abs_bound (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob) (s : app.ProtocolState) :
    |payoff reward forfeit deposit s bob| ≤ 1 + forfeit + deposit bob := by
  obtain ⟨lower, upper⟩ := bob_base reward forfeit penalty s
  let rate := TerminalAudit.charge app.stateTraffic
    ((countAudit deadlines) leaks (fun items => PMF.pure items)) s bob
  have charge : rate ∈ Set.Icc 0 1 := TerminalAudit.charge_mem_Icc _ _ _ _
  have cost := mul_le_mul_of_nonneg_right charge.2 funded
  change |base reward forfeit s bob - rate * deposit bob| ≤ _
  exact abs_le.mpr ⟨by linarith, by linarith [mul_nonneg charge.1 funded]⟩

/-- With a deposit exceeding the sender's entire possible base payoff range, every
supported submission at a clean sender record passes the count audit. -/
theorem sender_submission_permitted (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (strict : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite alice) (past : List app.PlayerEntry) (view : app.PlayerView)
    (info : site.1 = some (past, view))
    (clean : ∀ m ∈ app.outputs past, countPermits (app.outputs past) m = true)
    (material : app.Submission)
    (chosen : ⟨some material⟩ ∈
      (menu.decodeProfile initial horizon (scheduler q) a.strategy alice past view).support) :
    countPermits (app.outputs past) (localEnvelope deadlines leaks alice past view material) =
      true := by
  let service := EvidenceReportService.thinned (Evidence := CountEvidence nativeGraph) full full
  have sample : service.sample = fun items => PMF.pure items := funext perfect_sample
  have rational : a.IsSequentiallyRational
      (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => TerminalAudit.utility (base reward forfeit) app.stateTraffic
        ((countAudit deadlines) leaks service.sample) deposit final.state who) := by
    rw [sample]
    exact equilibrium.1
  have quiet : menu.Admissible initial horizon (scheduler q) alice
      (fun _ _ => PMF.pure ⟨none⟩) := by
    intro c _ _ x member
    obtain rfl := (PMF.mem_support_pure_iff ..).mp member
    rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    trivial
  apply countPermits_of_supported_submission menu initial horizon (scheduler q) service
    (fun _ => full.val) (fun _ => full.val) (fun _ => zero_le_one)
    (thinnedCountEvidence_coverage full full) (base reward forfeit) deposit alice
    (-(2 * forfeit)) reward _ (by linarith)
    (by change reward - -(2 * forfeit) < 1 * 1 * deposit alice; linarith)
    a rational site past view info clean quiet material chosen
  intro s
  change -(2 * forfeit) ≤ (sourceReadout setup deadlines leaks s).elim 0 _ ∧
    (sourceReadout setup deadlines leaks s).elim 0 _ ≤ reward
  cases sourceReadout setup deadlines leaks s with
  | none =>
    change -(2 * forfeit) ≤ 0 ∧ 0 ≤ reward
    exact ⟨by linarith, positive⟩
  | some src =>
    let result := setup.parameterOutcome parameter src
    have gross := alice_gross_bounds positive result
    have count : failedReveals program alice result.2 ≤ 2 := List.length_filter_le _ _
    have cost := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count : _ ≤ (2 : ℝ)) penalty
    change -(2 * forfeit) ≤ grossUtility reward result alice -
      forfeit * (failedReveals program alice result.2 : ℝ) ∧
      grossUtility reward result alice -
        forfeit * (failedReveals program alice result.2 : ℝ) ≤ reward
    norm_num only [Nat.cast_ofNat] at cost
    constructor <;> linarith [gross.1, gross.2, mul_nonneg penalty
      (Nat.cast_nonneg (α := ℝ) (failedReveals program alice result.2))]

/-- Before the first receipt Bob has no usable credential. A perfect audit costing
more than one plus his single forfeit makes silence his only supported raw response. -/
theorem equilibrium_interim_silence (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite bob) (view : app.PlayerView)
    (info : site.1 = some ([], view))
    (empty : view.application.publicView.observation.completionOrder = []) :
    menu.decodeProfile initial horizon (scheduler q) a.strategy bob [] view = PMF.pure ⟨none⟩ := by
  classical
  let service := EvidenceReportService.thinned (Evidence := CountEvidence nativeGraph) full full
  have exactSample : service.sample = fun items => PMF.pure items := funext perfect_sample
  have rational : a.IsSequentiallyRational
      (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => TerminalAudit.utility (base reward forfeit) app.stateTraffic
        ((countAudit deadlines) leaks service.sample) deposit final.state who) := by
    rw [exactSample]
    exact equilibrium.1
  have quiet : menu.Admissible initial horizon (scheduler q) bob (fun _ _ => PMF.pure ⟨none⟩) := by
    intro c _ _ action chosen
    obtain rfl := (PMF.mem_support_pure_iff ..).1 chosen
    rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    trivial
  apply pmf_eq_pure_of_support_subset_singleton
  rintro ⟨_ | material⟩ chosen
  · rfl
  · have permits := countPermits_of_supported_submission menu initial horizon (scheduler q)
      service (fun _ => full.val) (fun _ => full.val) (fun _ => zero_le_one)
      (thinnedCountEvidence_coverage full full) (base reward forfeit) deposit bob
      (-forfeit) 1 (bob_base reward forfeit penalty) (by linarith)
      (by change 1 - -forfeit < 1 * 1 * deposit bob; linarith) a rational site [] view info
      (fun _ member => (List.not_mem_nil member).elim) quiet material chosen
    rw [interim_forbidden view empty material] at permits
    contradiction

end Vegas.Examples.LateOpeningLedger
