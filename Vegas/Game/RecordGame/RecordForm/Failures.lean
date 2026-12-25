module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.RecordForm.Results
public import Vegas.Game.RecordGame.Network.Preservation

@[expose] public section

/-! # Protocols in which players may fail

In a protocol in record form, let the action without a name be a failure. Everyone sees who
failed. A player that failed never acts again, and its payoff depends on what it kept
(`Vegas.RecordForm.Failures`).

Then the record game of the protocol has a deadline at every turn
(`Vegas.RecordForm.Failures.deadlines`). So the moves can travel as messages over any network,
and all equilibrium results are kept (`Vegas.RecordForm.Failures.results_subset`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

namespace RecordForm

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E}

/-- The actions without a name are failures. -/
structure Failures (R : RecordForm M) (payoff : ι → E.State → ℝ) where
  /-- The players that have failed. -/
  gone : R.Public → Set ι
  /-- The payoff of a player that has failed. -/
  exit : ι → R.Private → ℝ
  gone_init : ∀ i, i ∉ gone (R.shown E.init)
  /-- A player fails by its own action only. -/
  gone_step : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {target i},
    target ∈ (E.step h.state ⟨joint, legal⟩).support → (i ∈ gone (R.shown target) ↔
      i ∈ gone (R.shown h.state) ∨ ∃ action, joint i = some action ∧ R.name i action = none)
  gone_active : ∀ (h : E.History) {i}, E.active h.state i → i ∉ gone (R.shown h.state)
  /-- A player can always fail. -/
  offered : ∀ (h : E.History) {i}, E.active h.state i →
    ∃ action ∈ E.available h.state i, R.name i action = none
  /-- Nobody learns more from a failure than that it happened. -/
  silent : ∀ {h h' : E.History} {joint joint'} (legal : E.Legal h.state joint)
    (legal' : E.Legal h'.state joint') {target target' i action action'},
    R.shown h.state = R.shown h'.state →
    joint i = some action → R.name i action = none →
    joint' i = some action' → R.name i action' = none →
    target ∈ (E.step h.state ⟨joint, legal⟩).support →
    target' ∈ (E.step h'.state ⟨joint', legal'⟩).support → R.shown target = R.shown target'
  /-- A failure has one possible result. -/
  settled : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {i action},
    joint i = some action → R.name i action = none →
      ∃ target, E.step h.state ⟨joint, legal⟩ = PMF.pure target
  pays : ∀ (h : E.History) {i}, E.terminal h.state → i ∈ gone (R.shown h.state) →
    payoff i h.state = exit i (R.kept i h.state)

/-- The play after the mover fails. -/
def failed (R : RecordForm M) [DecidableEq ι] (h : E.History) : E.History :=
  (h.follow (R.plan h (R.mover (R.node h)) none)).support_nonempty.some

namespace Failures

variable {R : RecordForm M} {payoff : ι → E.State → ℝ} (F : R.Failures payoff)

/-! ## Failing after a play -/

section Play

include F

theorem none_offered {h : E.History} {i : ι} (acts : E.active h.state i) :
    none ∈ R.offers h (R.mover (R.node h)) := by
  obtain ⟨action, offered, unnamed⟩ := F.offered h acts
  rw [R.mover_eq_some.mpr acts]
  refine ⟨action, offered, ?_⟩
  have same := R.move_val offered
  rw [unnamed] at same
  exact Option.map_eq_none_iff.mp same

variable [DecidableEq ι]

/-- The joint action of a failure. -/
theorem plan_none {h : E.History} {i : ι} (acts : E.active h.state i) :
    ∃ action, R.plan h (R.mover (R.node h)) none i = some action ∧ R.name i action = none := by
  obtain ⟨action, offered, unnamed⟩ := F.offered h acts
  have same := R.move_val offered
  rw [unnamed] at same
  refine ⟨action, ?_, unnamed⟩
  rw [R.mover_eq_some.mpr acts, ← Option.map_eq_none_iff.mp same]
  exact plan_self acts offered

theorem legal_none {h : E.History} {i : ι} (acts : E.active h.state i) :
    E.Legal h.state (R.plan h (R.mover (R.node h)) none) :=
  legal_plan (R.active_running h acts) (F.none_offered acts)

theorem follow_none {h : E.History} {i : ι} (acts : E.active h.state i) :
    h.follow (R.plan h (R.mover (R.node h)) none) = PMF.pure (R.failed h) := by
  obtain ⟨action, chosen, unnamed⟩ := F.plan_none acts
  obtain ⟨target, certain⟩ := F.settled (F.legal_none acts) chosen unnamed
  refine pmf_eq_pure_of_support_subset_singleton _ _ fun later member => ?_
  have only {later : E.History}
      (member : later ∈ (h.follow (R.plan h (R.mover (R.node h)) none)).support) :
      later.state = target := by
    obtain ⟨_, reached, rfl⟩ := (History.mem_follow_support (F.legal_none acts)).mp member
    rwa [certain, PMF.mem_support_pure_iff] at reached
  exact R.tree ((only member).trans (only (PMF.support_nonempty _).some_mem).symm)

theorem exists_failed {h : E.History} {i : ι} (acts : E.active h.state i) :
    ∃ target, ∃ reached : target ∈
      (E.step h.state ⟨_, F.legal_none acts⟩).support,
        R.failed h = h.extend (F.legal_none acts) reached :=
  (History.mem_follow_support (F.legal_none acts)).mp (PMF.support_nonempty _).some_mem

/-- Everyone sees the same after a failure at the same node. -/
theorem node_failed {h h' : E.History} (same : R.node h = R.node h') {i : ι}
    (acts : E.active h.state i) : R.node (R.failed h) = R.node (R.failed h') := by
  have acts' := R.active_shown (R.node_eq.mp same) acts
  obtain ⟨action, chosen, unnamed⟩ := F.plan_none acts
  obtain ⟨action', chosen', unnamed'⟩ := F.plan_none acts'
  obtain ⟨target, reached, first⟩ := F.exists_failed acts
  obtain ⟨target', reached', second⟩ := F.exists_failed acts'
  rw [first, second]
  exact R.node_eq.mpr (F.silent _ _ (R.node_eq.mp same) chosen unnamed chosen' unnamed' reached
    reached')

/-- The mover has failed after a play exactly if it had failed before or fails now. -/
theorem gone_later {h : E.History} {i : ι} (acts : E.active h.state i) {choice : R.Move}
    (offered : choice ∈ R.offers h (R.mover (R.node h))) {target : E.State}
    (reached : target ∈ (E.step h.state
      ⟨_, legal_plan (R.active_running h acts) offered⟩).support) (j : ι) :
    j ∈ F.gone (R.shown target) ↔ j ∈ F.gone (R.shown h.state) ∨ (j = i ∧ choice = none) := by
  rw [F.gone_step _ reached]
  refine or_congr Iff.rfl ?_
  have legal := E.legalOption_of_legal (legal_plan (R.active_running h acts) offered) j
  have moves := R.mover_eq_some.mpr acts
  rw [moves] at offered legal ⊢
  obtain ⟨action, available, rfl⟩ := offered
  have name : R.move i action = none ↔ R.name i action = none := by
    rw [← R.move_val available, Option.map_eq_none_iff]
  constructor
  · rintro ⟨other, chosen, unnamed⟩
    rw [chosen] at legal
    obtain rfl := R.alone h legal.1 acts
    rw [plan_self acts available] at chosen
    exact ⟨rfl, name.mpr (Option.some.inj chosen ▸ unnamed)⟩
  · rintro ⟨rfl, unnamed⟩
    exact ⟨action, plan_self acts available, name.mp unnamed⟩

theorem gone_failed {h : E.History} {i : ι} (acts : E.active h.state i) (j : ι) :
    j ∈ F.gone (R.shown (R.failed h).state) ↔ j ∈ F.gone (R.shown h.state) ∨ j = i := by
  obtain ⟨target, reached, same⟩ := F.exists_failed acts
  rw [same]
  exact (F.gone_later acts (F.none_offered acts) reached j).trans
    (or_congr Iff.rfl (and_iff_left rfl))

end Play

/-! ## The game with deadlines -/

variable [Fintype ι] [DecidableEq ι] [Finite E.History]

/-- The payoff of a player that has failed, in the record game. -/
def leave : Option ι → R.Record → ℝ
  | some i, some own => F.exit i own.1
  | _, _ => 0

open Classical in
/-- The payoffs in the record game. The additional player gets nothing. -/
def utility : Option ι → R.game.State → ℝ
  | some i, state => if i ∈ F.gone state.1.1 then F.leave (some i) (state.2 (some i))
      else payoff i (R.read state)
  | none, _ => 0

theorem utility_state (h : E.History) (i : ι) (stopped : E.terminal h.state) :
    F.utility (some i) (R.state h) = payoff i h.state := by
  by_cases gone : i ∈ F.gone (R.shown h.state)
  · exact (ite_eq_left gone).trans (F.pays h stopped gone).symm
  · exact (ite_eq_right gone).trans (congrArg (payoff i) (read_state h))

/-- **The record game has a deadline at every turn.** -/
@[reducible] def deadlines : R.game.Deadlines F.utility where
  timed := {place | ∃ i, R.mover place = some i}
  pass := none
  fail place := R.node (R.failed (R.play place))
  quiet place record := R.note (R.failed (R.pick place record)) (R.mover place)
  gone place := some '' F.gone place.1
  exit := F.leave
  running := by
    rintro place ⟨i, moves⟩ stopped
    rw [← R.node_play place] at moves stopped
    exact R.active_running _ (R.mover_eq_some.mp moves) (leaf_iff.mp stopped)
  pass_offered := by
    rintro place ⟨i, moves⟩ record
    have here := node_pick (R := R) place record
    rw [← here] at moves
    have offered := F.none_offered (R.mover_eq_some.mp moves)
    rwa [here] at offered
  move_pass := by
    rintro place ⟨i, moves⟩ record
    have here := node_pick (R := R) place record
    have acts := R.mover_eq_some.mp (here.symm ▸ moves)
    have certain := F.follow_none acts
    rw [here] at certain
    change (History.follow _ _).map _ = _
    rw [certain, PMF.pure_map]
    exact congrArg PMF.pure
      (Prod.ext (F.node_failed (here.trans (R.node_play place).symm) acts) rfl)
  act_ne_fail := by
    rintro place record action child ⟨i, moves⟩ offered acted reached same
    have here := node_pick (R := R) place record
    have acts := R.mover_eq_some.mp (here.symm ▸ moves)
    change child ∈ (R.result _ _ _).support at reached
    replace offered : action ∈ R.offers (R.pick place record)
        (R.mover (R.node (R.pick place record))) := here.symm ▸ offered
    rw [show R.mover place = R.mover (R.node (R.pick place record)) from congrArg _ here.symm]
      at reached
    have legal := legal_plan (R.active_running _ acts) offered
    obtain ⟨later, member, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    obtain ⟨target, possible, rfl⟩ := (History.mem_follow_support legal).mp member
    have fails := (F.gone_failed (h := R.pick place record) acts i).mpr (.inr rfl)
    have shown := R.node_eq.mp (same.trans (F.node_failed (here.trans
      (R.node_play place).symm) acts).symm)
    rw [← shown] at fails
    exact ((F.gone_later acts offered possible i).mp fails).elim (F.gone_active _ acts)
      fun failure => acted failure.2
  gone_fail := by
    rintro place ⟨i, moves⟩
    have acts := R.mover_eq_some.mp ((R.node_play place).symm ▸ moves)
    exact ⟨i, (F.gone_failed acts i).mpr (.inr rfl), moves.symm⟩
  gone_child := by
    rintro place _ entered ⟨i, gone, rfl⟩
    obtain ⟨h, joint, legal, target, reached, rfl⟩ := exists_extend entered
    change i ∈ F.gone (R.node _).1 at gone
    rw [node_prior legal reached (R.node_play _)] at gone
    exact ⟨i, (F.gone_step legal reached).mpr (.inl gone), rfl⟩
  gone_mover := by
    rintro place - ⟨i, gone, moves⟩
    have here := R.node_play place
    have acts := R.mover_eq_some.mp (here.symm ▸ moves.symm)
    rw [← here] at gone
    exact F.gone_active _ acts gone
  pays := by
    rintro place _ stopped ⟨i, gone, rfl⟩ records
    exact ite_eq_left gone

/-- If the players' actions have certain results, then so do their moves in the record game. -/
theorem move_certain (settled : ∀ {h : E.History} {i}, E.active h.state i →
      ∀ joint (legal : E.Legal h.state joint), ∃ target, E.step h.state ⟨joint, legal⟩ =
        PMF.pure target)
    {place : R.Node} {record : R.Record} {action : R.Move} {child child' : R.Node × R.Record}
    (timed : place ∈ F.deadlines.timed) (offered : action ∈ R.game.menu place record)
    (reached : child ∈ (R.game.move place record action).support)
    (reached' : child' ∈ (R.game.move place record action).support) : child.1 = child'.1 := by
  obtain ⟨i, moves⟩ := timed
  have here := node_pick (R := R) place record
  have acts := R.mover_eq_some.mp (here.symm ▸ moves)
  replace offered : action ∈ R.offers (R.pick place record)
      (R.mover (R.node (R.pick place record))) := here.symm ▸ offered
  have legal := legal_plan (R.active_running _ acts) offered
  obtain ⟨target, certain⟩ := settled acts _ legal
  change child ∈ (R.result _ _ _).support at reached
  change child' ∈ (R.result _ _ _).support at reached'
  rw [show R.mover place = R.mover (R.node (R.pick place record)) from congrArg _ here.symm]
    at reached reached'
  obtain ⟨later, member, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  obtain ⟨later', member', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
  obtain ⟨_, possible, rfl⟩ := (History.mem_follow_support legal).mp member
  obtain ⟨_, possible', rfl⟩ := (History.mem_follow_support legal).mp member'
  rw [certain, PMF.mem_support_pure_iff] at possible possible'
  exact R.node_eq.mpr (congrArg R.shown (possible.trans possible'.symm))

/-! ## Networks -/

/-- **A network keeps every equilibrium result of a protocol in which players may fail.** -/
theorem results_subset [E.FiniteMovers] [Nonempty ((i : ι) → M.BehavioralPolicy i)]
    (certificate : E.WellFoundedHistories) (recalls : M.DecisionRecall)
    (N : RecordGame.Network F.deadlines) :
    {law | ∃ assessment : M.BehavioralAssessment, assessment.IsSequentialEquilibrium
        recalls.decisionInformationAntichain certificate
        (fun who history => payoff who history.state) ∧
          (M.runBehavioralTerminalFrom certificate assessment.strategy E.initHistory).map
            History.state = law} ⊆
      PMF.map (fun state => R.read (N.read state)) '' N.game.Results N.utility := by
  rw [← R.results_eq certificate recalls fun h i => F.utility_state h i]
  refine (Set.image_mono N.results_subset).trans ?_
  rintro _ ⟨_, ⟨law, isResult, rfl⟩, rfl⟩
  exact ⟨law, isResult, (PMF.map_comp N.read law R.read).symm⟩

end Failures

end RecordForm

end Vegas
