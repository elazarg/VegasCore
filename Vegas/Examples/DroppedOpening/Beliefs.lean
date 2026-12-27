module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Histories
public import Vegas.Examples.LateOpeningLedger.LabelGuess
public import GameTheoryExtensions.Analysis.Protocol.CrossSiteBeliefs

@[expose] public section

/-! # Bob's belief does not depend on the lottery

If Bob has seen Alice's late opening, then the lottery decides whether she has opened or left. It
tells him nothing about her label. So in every consistent assessment he believes the same about the
label in both cases (`Vegas.Examples.DroppedOpening.label_belief_eq`), whether or not Alice ever
opens late. Both cases are possible (`Vegas.Examples.DroppedOpening.exists_site`).
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability LateOpeningRuntimeSource LateOpeningLedger

variable {q : Chance} {h : (ledger q).History} {n k : Nat} {e : app.Execution}

/-- Bob does not see the label. -/
theorem betInfo_eq (bit : Bool) (label mark : Fin 3) (published : Bool) :
    betInfo bit label published = betInfo bit mark published := by
  have here (label : Fin 3) : betInfo bit label published =
      some ([bobObservationRecord bit label true],
        (afterExpiry bit label 0 published).observe app bob) :=
    congrArg (fun log => some (log, (afterExpiry bit label 0 published).observe app bob))
      (expiry_bob_log bit label 0 published)
  rw [here, here]
  exact congrArg some (receiver_record_eq bit bit label mark 0 published fun _ => rfl)

/-- Bob sees whether Alice has opened. -/
theorem betInfo_ne {bit : Bool} {label mark : Fin 3} {published other : Bool}
    (different : published ≠ other) : betInfo bit label published ≠ betInfo bit mark other := by
  intro same
  have failed := congrArg (fun view : app.PlayerView =>
    view.application.publicView.observation.disqualified) (congrArg Prod.snd (Option.some.inj same))
  change (afterExpiry bit label 0 published).application.publicView.observation.disqualified =
    (afterExpiry bit mark 0 other).application.publicView.observation.disqualified at failed
  rw [expiry_physical, expiry_physical, failed_eq, failed_eq] at failed
  revert failed different
  cases published <;> cases other <;> decide

theorem betControl_label (bit : Bool) (label : Fin 3) (published : Bool) :
    stateLabel (some (betControl bit label published)) = label := by
  change executionLabel (betControl bit label published).execution = label
  apply Fin.ext
  change ((afterExpiry bit label 0 published).application.config.inputs
    labelInput : Label).val.toNat = label.val
  rw [expiry_physical]
  cases published <;> rfl

/-- After `n` steps from `root`, the history `n` steps before is `root`. -/
private theorem prior_of_run (p : (who : Player) → (ledgerInformation q).BehavioralPolicy who)
    {root : (ledger q).History} : ∀ (n : Nat) {later : (ledger q).History},
      later ∈ ((ledgerInformation q).runBehavioralFrom p n root).support →
        later.trace.length ≤ root.trace.length + n ∧
          (later.trace.length = root.trace.length + n → History.prior^[n] later = root)
  | 0, later, member => by
      cases (PMF.mem_support_pure_iff _ _).mp member
      exact ⟨le_rfl, fun _ => rfl⟩
  | n + 1, later, member => by
      rw [(ledgerInformation q).runBehavioralFrom_add, PMF.mem_support_bind_iff] at member
      obtain ⟨middle, before, member⟩ := member
      obtain ⟨short, back⟩ := prior_of_run p n before
      by_cases over : (ledger q).terminal middle.state
      · rw [(ledgerInformation q).runBehavioralFrom_of_terminal _ _ over,
          PMF.mem_support_pure_iff] at member
        subst member
        exact ⟨by omega, fun long => by omega⟩
      · obtain ⟨moved, prior⟩ :=
          (ledgerInformation q).prior_of_mem_runBehavioralFrom_one p over member
        have long := History.trace_length_of_prior moved prior
        refine ⟨by omega, fun same => ?_⟩
        rw [Function.iterate_succ_apply, prior]
        exact back (by omega)

/-- What a history shows if Bob is at his turn to bet: the label. -/
private def shows (bit published : Bool) (state : app.ProtocolState) : Option (Fin 3) :=
  open Classical in if app.observe bob state = betInfo bit 0 published then
    some (stateLabel state) else none

private theorem shows_bet (bit : Bool) (label : Fin 3) (published other : Bool) :
    shows bit published (some (betControl bit label other)) =
      if published = other then some label else none := by
  have sees : app.observe bob (some (betControl bit label other)) = betInfo bit label other := rfl
  unfold shows
  rw [sees]
  by_cases same : published = other
  · subst same
    rw [ite_eq_left (betInfo_eq ..), ite_eq_left rfl, betControl_label]
  · rw [ite_eq_right (betInfo_ne (Ne.symm same)), ite_eq_right same]

/-- **The lottery tells Bob nothing about the label.** If Bob has seen the opening, then he believes
the same about Alice's label when she has opened and when she has left. This also holds if the
strategies never lead there. -/
theorem label_belief_eq (included : 0 < q.1) (dropped : q.1 < 1)
    {assessment : (ledgerInformation q).BehavioralAssessment}
    {antichain : (ledgerInformation q).DecisionInformationAntichain}
    (consistent : assessment.IsSequentiallyConsistent antichain) {bit : Bool} {label mark : Fin 3}
    {opened left : (ledgerInformation q).InformationSite bob}
    (first : opened.1 = betInfo bit label true) (second : left.1 = betInfo bit mark false) :
    (assessment.belief bob opened).map (fun h => stateLabel h.1.state) =
      (assessment.belief bob left).map fun h => stateLabel h.1.state := by
  have read {site : (ledgerInformation q).InformationSite bob} {label : Fin 3} {published : Bool}
      (here : site.1 = betInfo bit label published) :
      site.sighting (ledgerInformation q) (fun h => stateLabel h.state) =
        shows bit published ∘ History.state := by
    funext h
    have info : (ledgerInformation q).infoOf bob h.trace = app.observe bob h.state :=
      (bounds.onePacketMenu deadlines leaks).info initial horizon (scheduler q) bob h.trace
    have sees : (ledgerInformation q).infoOf bob h.trace = site.1 ↔
        app.observe bob h.state = betInfo bit 0 published := by
      rw [here, betInfo_eq bit label 0, ← info]
    by_cases there : app.observe bob h.state = betInfo bit 0 published
    · exact (ite_eq_left (sees.mpr there)).trans (ite_eq_left there).symm
    · exact (ite_eq_right (mt sees.mp there)).trans (ite_eq_right there).symm
  have deep {site : (ledgerInformation q).InformationSite bob} {label : Fin 3} {published : Bool}
      (here : site.1 = betInfo bit label published)
      (h : (ledgerInformation q).InformationHistory bob site.1) : h.1.trace.length = 13 + 4 := by
    obtain ⟨_, _, long, _⟩ := bet_root (h.2.trans here)
    exact long
  refine (ledgerInformation q).belief_map_eq_of_proportional_continuation assessment antichain
    consistent opened left (fun h => stateLabel h.state) 13 4 (deep first) (deep second)
    (left := ENNReal.ofReal (1 - q.1)) (right := ENNReal.ofReal q.1)
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr dropped)).ne' ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr included).ne' ENNReal.ofReal_ne_top fun p root long b => ?_
  rw [read first, read second]
  by_cases pending : ∃ label, root.state = some ⟨18, none, beforeLottery bit label 0 true⟩
  · obtain ⟨label, pending⟩ := pending
    have law := lottery_law p ⟨pending⟩
    rw [← PMF.map_comp, ← PMF.map_comp, law, mix_map, mix_map]
    simp only [PMF.pure_map, shows_bet, mix_apply]
    simp only [reduceIte, Bool.true_eq_false, Bool.false_eq_true, PMF.pure_apply, reduceCtorEq,
      mul_zero, add_zero, zero_add]
    exact mul_left_comm _ _ _
  · have never (published : Bool) : (((ledgerInformation q).runBehavioralFrom p 4 root).map
        (shows bit published ∘ History.state)) (some b) = 0 := by
      refine (PMF.apply_eq_zero_iff _ _).mpr fun member => ?_
      obtain ⟨later, reached, sees⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      have info : (ledgerInformation q).infoOf bob later.trace = betInfo bit 0 published := by
        refine ((bounds.onePacketMenu deadlines leaks).info initial horizon (scheduler q) bob
          later.trace).trans ?_
        by_contra elsewhere
        simp only [Function.comp_apply, shows, elsewhere, ite_false, reduceCtorEq] at sees
      obtain ⟨label, _, length, before, _⟩ := bet_root info
      have same := (prior_of_run p 4 reached).2 (by omega)
      exact pending ⟨label, same ▸ before.current⟩
    rw [never, never, mul_zero, mul_zero]

/-! ## Both cases are possible -/

private theorem go_round (ends : Ends h ⟨n + 1, none, e⟩) (slot : e.environmentRecall.length = k)
    {round : app.Command} (chosen : command q k (e.observeEnvironment app) = PMF.pure round)
    {next : app.Execution} (moved : e.environmentStep app round = PMF.pure next) :
    ∃ later : (ledger q).History, Ends later ⟨n, round.actor? app, next⟩ := by
  obtain ⟨trace⟩ := (bounds.onePacketMenu deadlines leaks).trace_environment initial horizon
    (scheduler q) n e next round (ends.current ▸ h.trace) (by
      change round ∈ (command q e.environmentRecall.length _).support
      rw [slot, chosen]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl) (by
        rw [moved]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl)
  exact ⟨⟨_, trace⟩, ⟨rfl⟩⟩

private theorem go_answer {who : Player} (ends : Ends h ⟨n, some who, e⟩) {action : app.Action}
    (member : action ∈ bounds.onePacketActions deadlines leaks who (e.logs who)
      (e.observe app who)) :
    ∃ later : (ledger q).History, Ends later ⟨n, none, e.respond app who action⟩ := by
  obtain ⟨trace⟩ := (bounds.onePacketMenu deadlines leaks).trace_respond initial horizon
    (scheduler q) n e who action (ends.current ▸ h.trace) member
  exact ⟨⟨_, trace⟩, ⟨rfl⟩⟩

private theorem go_silent {who : Player} (ends : Ends h ⟨n, some who, e⟩) :
    ∃ later : (ledger q).History, Ends later ⟨n, none, e.respond app who ⟨none⟩⟩ :=
  go_answer ends (bounds.silence_onePacket deadlines leaks who _ _)

/-- Alice can miss her first turn and open late, and Bob can see it. -/
private theorem exists_pending (q : Chance) (bit : Bool) (label : Fin 3) :
    ∃ h : (ledger q).History, Ends h ⟨18, none, beforeLottery bit label 0 true⟩ := by
  obtain ⟨trace⟩ := (bounds.onePacketMenu deadlines leaks).trace_initial initial horizon
    (scheduler q) (initialPhysical bit label) (initialPhysical_supported bit label)
  obtain ⟨_, h⟩ := go_round (q := q) (h := ⟨_, trace⟩) (n := 25) (e := initialExecution bit label)
    ⟨rfl⟩ rfl rfl (recorded_activation _)
  obtain ⟨_, h⟩ := go_silent (who := alice) h
  obtain ⟨_, h⟩ := go_round (n := 24) h rfl (round := .wait) rfl (recorded_wait _)
  obtain ⟨_, h⟩ := go_round (n := 23) h rfl rfl (recorded_clock _ rfl)
  obtain ⟨_, h⟩ := go_round (n := 22) h rfl rfl (recorded_activation _)
  replace h : Ends _ ⟨22, some alice, firstLateDecision bit label⟩ := h
  obtain ⟨_, h⟩ := go_answer h (opening_offered h).1
  replace h : Ends _ ⟨22, none, beforeBob bit label 0⟩ := h
  have sample : app.observePending bob ((beforeBob bit label 0).observationContext app) =
      PMF.pure {(alice, 0)} := rfl
  obtain ⟨_, h⟩ := go_round (n := 21) (round := .activate bob)
    (next := (beforeBob bit label 0).sampledActivation app bob {(alice, 0)}) h rfl rfl (by
      rw [ReactiveApplication.Execution.activation_samples, sample, PMF.pure_map])
  obtain ⟨_, h⟩ := go_silent (who := bob) h
  replace h : Ends _ ⟨21, none, bobObserved bit label 0 true⟩ := h
  obtain ⟨_, h⟩ := go_round (n := 20) h rfl (round := .wait) rfl (recorded_wait _)
  obtain ⟨_, h⟩ := go_round (n := 19) h rfl rfl (recorded_clock _ rfl)
  obtain ⟨_, h⟩ := go_round (n := 18) h rfl rfl (recorded_activation _)
  exact go_silent (who := alice) h

/-- **Bob can have seen the opening and find it included, and he can find it dropped.** -/
theorem exists_site (included : 0 < q.1) (dropped : q.1 < 1) (bit : Bool) (label : Fin 3)
    (published : Bool) :
    ∃ site : (ledgerInformation q).InformationSite bob, site.1 = betInfo bit label published := by
  obtain ⟨root, pending⟩ := exists_pending q bit label
  let silent (who : Player) : (ledgerInformation q).BehavioralPolicy who := fun info =>
    PMF.pure ((delivery leaving deadlines leaks bounds horizon (scheduler q)).silence who info)
  have member : some (betControl bit label published) ∈
      (((ledgerInformation q).runBehavioralFrom silent 4 root).map History.state).support := by
    rw [lottery_law silent pending]
    cases published
    · exact mem_support_mix_right _ _ _ dropped ((PMF.mem_support_pure_iff _ _).mpr rfl)
    · exact mem_support_mix_left _ _ _ included ((PMF.mem_support_pure_iff _ _).mpr rfl)
  obtain ⟨h, _, current⟩ := (PMF.mem_support_map_iff _ _ _).mp member
  have ends : Ends h (betControl bit label published) := ⟨current⟩
  obtain ⟨site, same⟩ := (ledgerInformation q).exists_informationSite_of_active bob h
    (ends.running rfl) (ends.active_iff.mpr rfl)
  exact ⟨site, same.trans (ends.info rfl)⟩

end Vegas.Examples.DroppedOpening
