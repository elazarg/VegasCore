module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.ReceiverWindow
public import Vegas.Examples.Coordination.DisclosureIncentive

@[expose] public section

/-! # Optimal play at the receiver's postcertificate information set -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open Interaction EventGraphRuntime GameTheory GameTheory.Protocol GameTheory.Enforcement
  GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler
local notation "bound" => ReactiveApplication.ResponseMenu.bounded (raw) initial horizon scheduler
local notation "base" => exclusionBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

open Classical in
private def matchVenue (past : List app.PlayerEntry) (serial : Nat) : app.Policy :=
  fun earlier view => if earlier = past then
    PMF.pure (reactiveBinding rt leaks odd (bindingEvent odd) .bool (.success true) serial)
  else finishVenue odd serial true earlier view

private theorem matchVenue_admitted (past : List app.PlayerEntry) (serial : Nat)
    (small : serial < 2) :
    (raw).Admissible initial horizon scheduler odd (matchVenue past serial) := by
  intro c trace acting x chosen
  unfold matchVenue at chosen
  split at chosen
  · cases (PMF.mem_support_pure_iff ..).mp chosen
    exact venue_binding_mem odd serial small true _ _
  · exact finishVenue_admitted odd serial small true c trace acting x chosen

private theorem finish_cases (p : Player → app.Policy) (n : Nat) (e : app.Execution)
    (s : app.ProtocolState) (member : s ∈ (app.finish initial horizon scheduler p
      (some ⟨n, some odd, e⟩)).support) :
    ∃ x ∈ (p odd (e.logs odd) (e.observe app odd)).support, ∃ final ∈
      (app.runRounds scheduler p n (e.respond app odd x)).support, s = app.finished final := by
  obtain ⟨final, played, rfl⟩ := (PMF.mem_support_map_iff ..).mp member
  obtain ⟨middle, answered, later⟩ := (PMF.mem_support_bind_iff ..).mp played
  obtain ⟨x, chosen, rfl⟩ := (PMF.mem_support_map_iff ..).mp answered
  exact ⟨x, chosen, final, later, rfl⟩

open Classical in
/-- At a postcertificate site where Bob can repair his binding, every terminal
continuation from a positive-belief history under his assessed play publishes
opera. The entire site, including the comparison policy, can be off path. -/
theorem ReceiverWindow.optimal
    {gross : app.ProtocolState → Player → ℝ} (opening : SenderOpeningPayoff gross)
    (receiver : ∀ s, gross s odd = base s odd) (deposit : Player → ℝ) (funded : 0 ≤ deposit odd)
    (a : (model).BehavioralAssessment) (rational : a.IsSequentiallyRational
      (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i))
    (site : (model).InformationSite odd) (past : List app.PlayerEntry) (view : app.PlayerView)
    (seen : site.1 = some (past, view)) (window : ReceiverWindow past view)
    (h : (model).InformationHistory odd site.1) (believed : h ∈ (a.belief odd site).support)
    (final : app.Execution) (played : app.finished final ∈
      (app.finish initial horizon scheduler
        ((raw).decodeProfile initial horizon scheduler a.strategy) h.1.state).support) :
    final.application.config.outputs (publicationEvent odd) = some (.success true) := by
  classical
  let p := (raw).decodeProfile initial horizon scheduler a.strategy
  let net := fun i (s : app.ProtocolState) =>
    TerminalAudit.utility gross app.stateTraffic (audit) deposit s i
  let sink : ℝ := if app.outputs past = [] then 0 else deposit odd / 4
  let top : ℝ := 4 - sink
  let law (q : Player → app.Policy) := (a.belief odd site).bind fun j =>
    app.finish initial horizon scheduler q j.1.state
  have admissible := (raw).decodeProfile_admissible initial horizon scheduler a.strategy
  have data := (raw).information_control initial horizon scheduler odd site past view seen
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  obtain ⟨n, e, atH, logs, obs⟩ := data h
  have trace := (raw).toRawTrace initial horizon scheduler (atH ▸ h.1.trace)
  obtain ⟨serial, size, selected⟩ := PeriodicService.fresh_slot_le_half_clock
    (roster := Equiv.refl Bool) _ (initEq ▸ trace) odd rfl
  change reactiveFreshSlot (e.observe app odd).application = some serial at selected
  rw [obs] at selected
  have cap : (e.observe app odd).application.publicView.clock / 2 < 2 := obs ▸ window.capacity
  have small : serial < 2 := size.trans_lt cap
  let repair := matchVenue past serial
  let q := Function.update p odd repair
  have covered (i : Player) : (raw).Admissible initial horizon scheduler i (q i) := by
    by_cases eq : i = odd
    · subst i
      simpa only [q, Function.update_self] using matchVenue_admitted past serial small
    · simpa only [q, Function.update_of_ne eq] using admissible i
  have repaired (s : app.ProtocolState) (member : s ∈ (law q).support) : top ≤ net odd s := by
    obtain ⟨j, _, chosen⟩ := (PMF.mem_support_bind_iff ..).mp member
    obtain ⟨k, origin, state, log, look⟩ := data j
    rw [state] at chosen
    obtain ⟨x, answer, out, rest, rfl⟩ := finish_cases q k origin s chosen
    have legal := state ▸ j.1.trace
    have localWindow : ReceiverWindow (origin.logs odd) (origin.observe app odd) :=
      look ▸ log ▸ window
    obtain ⟨slot, _, fresh, _, secure⟩ := repair_secures_publication odd true k origin legal
      localWindow.ready localWindow.active localWindow.fits localWindow.capacity
    rw [look, selected] at fresh
    cases Option.some.inj fresh
    change x ∈ (q odd (origin.logs odd) _).support at answer
    simp only [q, Function.update_self, repair, matchVenue, log, ↓reduceIte,
      PMF.mem_support_pure_iff] at answer
    subst x
    have actual := secure q covered (by
      intro prior v contains
      have different : prior ≠ past := by
        rintro rfl
        rw [← log] at contains
        have earlier := PeriodicService.recalled_clock_lt_at_callback (roster := Equiv.refl Bool)
          _ (initEq ▸ (raw).toRawTrace initial horizon scheduler legal) odd rfl _ contains
        exact (Nat.lt_irrefl _) earlier
      simp only [q, Function.update_self, repair, matchVenue, ite_eq_right different]) out rest
    have sender : q even = p even := Function.update_of_ne (by decide : even ≠ odd) ..
    obtain ⟨b, outEq, amount, limit, _⟩ := localWindow.continuation legal opening deposit a
      rational q
      covered sender _ (by simp [q, repair, matchVenue, log]) out rest
    have output : out.application.config.outputs (publicationEvent odd) =
        some (.success true) := actual.1
    cases Option.some.inj (outEq.symm.trans output)
    change _ ≤ gross _ odd - _ * deposit odd
    rw [receiver]
    rw [amount]
    have four : publicationCash (.success true) (.success true) odd = 4 := by
      norm_num [publicationCash, CoordinationDisclosure.cash, odd]
    rw [four]
    by_cases empty : app.outputs past = []
    · rw [actual.2 (log ▸ empty)]
      simp [top, sink, empty]
    · simp only [top, sink, ite_eq_right empty]
      nlinarith [mul_le_mul_of_nonneg_right limit funded]
  have original (s : app.ProtocolState) (member : s ∈ (law p).support) :
      ∃ out b, s = app.finished out ∧
        out.application.config.outputs (publicationEvent odd) = some b ∧
        net odd s ≤ publicationCash (.success true) b odd - sink := by
    obtain ⟨j, _, chosen⟩ := (PMF.mem_support_bind_iff ..).mp member
    obtain ⟨k, origin, state, log, look⟩ := data j
    rw [state] at chosen
    obtain ⟨x, answer, out, rest, rfl⟩ := finish_cases p k origin s chosen
    have localWindow : ReceiverWindow (origin.logs odd) (origin.observe app odd) :=
      look ▸ log ▸ window
    obtain ⟨b, outEq, amount, _, dirty⟩ := localWindow.continuation (state ▸ j.1.trace) opening
      deposit a
      rational p admissible rfl x answer out rest
    refine ⟨out, b, rfl, outEq, ?_⟩
    change gross _ odd - _ * deposit odd ≤ _
    rw [receiver]
    rw [amount]
    by_cases empty : app.outputs past = []
    · simp only [sink, ite_eq_left empty, sub_zero]
      exact sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc ..).1 funded)
    · rw [dirty (log ▸ empty)]
      simp only [sink, ite_eq_right empty]
      linarith
  have integrable (q : Player → app.Policy) : PayoffIntegrable (law q) (net odd) := by
    apply payoffIntegrable_of_bounded (C := 20 + |deposit odd|)
    intro s
    apply TerminalAudit.utility_abs_le
    rw [receiver]
    exact (abs_of_nonneg (native_payment_mem ..).1).trans_le (native_payment_mem ..).2
  have best := (raw).sequentiallyRational_finish initial horizon scheduler a p admissible
    (fun j i => congrFun ((raw).restrict_decode_embedPolicy initial horizon scheduler i
      (a.strategy i)) _) net
    ((a.isSequentiallyRational_iff_truncated_of_bounded (bound).wellFoundedHistories
      (bound) (fun i h => net i h.state)).mp rational) odd site repair
    (matchVenue_admitted past serial small)
  have upper (s) (member : s ∈ (law p).support) : net odd s ≤ top := by
    obtain ⟨_, b, _, _, le⟩ := original s member
    apply le.trans (sub_le_sub_right _ sink)
    rcases b with _ | (_ | _) <;> norm_num [publicationCash, CoordinationDisclosure.cash, odd]
  have eq : expect (law p) (net odd) = top := by
    apply le_antisymm
    · simpa only [expect_constant] using
        expect_mono upper (integrable p) (payoffIntegrable_constant ..)
    · have lower := expect_mono repaired (payoffIntegrable_constant ..) (integrable q)
      rw [expect_constant] at lower
      exact lower.trans best
  have positive : app.finished final ∈ (law p).support :=
    (PMF.mem_support_bind_iff ..).mpr ⟨h, believed, played⟩
  have optimal := expect_eq_const_of_le_on_support (law p) (net odd) top (integrable p)
    upper eq (app.finished final) positive
  obtain ⟨out, b, same, published, le⟩ := original _ positive
  cases same
  rw [optimal] at le
  change 4 - sink ≤ _ - sink at le
  have right : 4 ≤ publicationCash (.success true) b odd := by linarith
  rcases b with _ | (_ | _)
  all_goals first | exact published | norm_num [publicationCash, CoordinationDisclosure.cash,
    odd] at right

end Vegas.Examples.CoordinationService
