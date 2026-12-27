module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OffPathAudit.Announcement

@[expose] public section

/-! # The unique history preceding the announced callbacks -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open Interaction EventGraphRuntime GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open Player

def Seen (h : proto.History) : Prop :=
  ∃ i past view, app.observe i h.state = some (past, view) ∧ view.messages.leaked ≠ []

private theorem unseen_idle (n : Nat) (ex : app.Execution) (t : proto.Trace (idle n ex)) :
    ¬ Seen ⟨_, t⟩ := by
  rintro ⟨i, past, view, obs, _⟩
  simp [ReactiveApplication.observe] at obs

private theorem unseen_quiet (ctl : app.Control) (t : proto.Trace (some ctl))
    (q : Quiet ctl.execution) : ¬ Seen ⟨_, t⟩ := by
  rintro ⟨i, past, view, obs, nonempty⟩
  change (if ctl.actor = some i then some _ else none) = some _ at obs
  split at obs <;> cases obs
  exact nonempty (q i)

private theorem rejected_descendant (h z : proto.History) (path : proto.HistoryReaches h z)
    (bad : ∃ ctl, h.state = some ctl ∧ Rejected ctl.execution ∧ Quiet ctl.execution) :
    ¬ Seen z := by
  obtain ⟨_, path⟩ := path
  induction path with
  | refl =>
    obtain ⟨ctl, eq, _, q⟩ := bad
    rintro ⟨i, past, view, obs, nonempty⟩
    rw [eq] at obs
    change (if ctl.actor = some i then some _ else none) = some _ at obs
    split at obs <;> cases obs
    exact nonempty (q i)
  | @step _ h _ joint legal state moved _ ih =>
    obtain ⟨ctl, atH, invalid⟩ := bad
    apply ih
    change ∃ c, state = some c ∧ _
    have step : state ∈ (app.transition (initialDistribution setup) horizon builder
        (some ctl) joint).support := atH ▸ moved
    exact rejected_invariant.transition_from_control _ _ ctl state joint invalid
      (atH ▸ legal) step

private theorem idle_joint (s : app.ProtocolState) (noActor : app.actor s = none)
    (joint : Player → Option app.Action) (legal : proto.Legal s joint) : joint = fun _ => none := by
  funext j
  have l := legal.2 j
  cases eq : joint j with
  | none => rfl
  | some a =>
    rw [eq] at l
    exact False.elim (Option.some_ne_none j (l.1.symm.trans noActor))

theorem initializing : proto.Legal none (fun _ => none) := by
  exact ⟨fun f => f, fun _ h => by cases h⟩

theorem initial_step (joint : Player → Option app.Action) :
    app.transition (initialDistribution setup) horizon builder none joint =
      PMF.pure (idle horizon start) := by
  change (((PMF.pure _).map _).map _).map _ = _
  erw [PMF.pure_map, PMF.pure_map, PMF.pure_map]
  rfl

def initialTrace : proto.Trace (idle horizon start) :=
  .extend .start _ initializing (by
    change _ ∈ (app.transition (initialDistribution setup) horizon builder none
      (fun _ => none)).support
    rw [initial_step]; simp)

private theorem initial_path (z : proto.History) (seen : Seen z) :
    proto.HistoryReaches ⟨_, initialTrace⟩ z := by
  rcases (proto.reachesWithin_from_init z).eq_or_step with eq | ⟨joint, legal, target, hit, k, rest⟩
  · subst z
    obtain ⟨_, _, _, obs, _⟩ := seen
    cases obs
  · have hj := idle_joint _ rfl joint legal
    subst joint
    change target ∈ (app.transition (initialDistribution setup) horizon builder none
      (fun _ => none)).support at hit
    rw [initial_step] at hit
    cases (PMF.mem_support_pure_iff ..).mp hit
    exact ⟨k, rest⟩

def activateTrace {n : Nat} {ex : app.Execution} (t : proto.Trace (idle (n + 1) ex))
    (i : Player) (called : Called ex i) : proto.Trace (active n i (activate i ex)) :=
  .extend t (fun _ => none) (by
    constructor
    · rintro ⟨h, _⟩; exact Nat.succ_ne_zero n h
    · intro j h; cases h) (by
    change _ ∈ (app.transition (initialDistribution setup) horizon builder
      (idle (n + 1) ex) (fun _ => none)).support
    rw [activation_step n ex i called]; simp)

private theorem activation_path {n : Nat} {ex : app.Execution} (t : proto.Trace (idle (n + 1) ex))
    (i : Player) (called : Called ex i) (z : proto.History) (seen : Seen z)
    (path : proto.HistoryReaches ⟨_, t⟩ z) :
    proto.HistoryReaches ⟨_, activateTrace t i called⟩ z := by
  obtain ⟨_, path⟩ := path
  rcases path.eq_or_step with eq | ⟨joint, legal, target, hit, k, rest⟩
  · exact False.elim (unseen_idle _ _ t (eq.symm ▸ seen))
  · have hj := idle_joint _ rfl joint legal
    subst joint
    change target ∈ (app.transition (initialDistribution setup) horizon builder
      (idle (n + 1) ex) (fun _ => none)).support at hit
    rw [activation_step n ex i called] at hit
    cases (PMF.mem_support_pure_iff ..).mp hit
    exact ⟨k, rest⟩

def responseJoint (i : Player) (a : app.Action) (j : Player) := if j = i then some a else none

abbrev Available (ex : app.Execution) (i : Player) (a : app.Action) :=
  a ∈ raw.actions i (ex.logs i) (ex.observe app i)

def responseTrace {n : Nat} {i : Player} {ex : app.Execution} (t : proto.Trace (active n i ex))
    (a : app.Action) (allowed : Available ex i a) : proto.Trace (idle n (ex.respond app i a)) :=
  .extend t (responseJoint i a) (by
    constructor
    · rintro ⟨_, h⟩; cases h
    · intro j
      by_cases eq : j = i
      · subst j; simp only [responseJoint, ite_true]; exact ⟨rfl, allowed⟩
      · simp [responseJoint, eq, proto, ReactiveApplication.ResponseMenu.protocol,
          ReactiveApplication.actor, active, Ne.symm eq]) (by
    apply (PMF.mem_support_pure_iff ..).mpr
    simp only [responseJoint, ite_true, Option.getD_some])

private theorem response_path {n : Nat} {i : Player} {ex : app.Execution}
    (t : proto.Trace (active n i ex)) (z : proto.History) (seen : Seen z) (q : Quiet ex)
    (path : proto.HistoryReaches ⟨_, t⟩ z) :
    ∃ a, ∃ allowed : Available ex i a, proto.HistoryReaches ⟨_, responseTrace t a allowed⟩ z := by
  obtain ⟨_, path⟩ := path
  rcases path.eq_or_step with eq | ⟨joint, legal, target, hit, k, rest⟩
  · exact False.elim (unseen_quiet _ t q (eq.symm ▸ seen))
  · have l := legal.2 i
    cases at_i : joint i with
    | none => rw [at_i] at l; exact False.elim (l rfl)
    | some a =>
      rw [at_i] at l
      have hj : joint = responseJoint i a := by
        funext j
        by_cases same : j = i
        · subst j; simp only [responseJoint, ite_true]; exact at_i
        · have localLaw := legal.2 j
          cases at_j : joint j with
          | none => simp only [responseJoint, ite_eq_right (fun h => (same h).elim)]
          | some other =>
            rw [at_j] at localLaw
            exact False.elim (same (Option.some.inj localLaw.1).symm)
      subst joint
      refine ⟨a, l.2, ?_⟩
      change target ∈ (PMF.pure _).support at hit
      have stateEq : target = idle n (ex.respond app i a) := by
        have e := (PMF.mem_support_pure_iff ..).mp hit
        exact e.trans (by simp only [responseJoint, ite_true]; rfl)
      subst target
      exact ⟨k, rest⟩

def roundTrace {n : Nat} {ex : app.Execution} (t : proto.Trace (idle (n + 1) ex))
    (i : Player) (called : Called ex i) (a : app.Action) (ok : Available (activate i ex) i a) :
    proto.Trace (idle n (respondAt ex i a)) :=
  responseTrace (activateTrace t i called) a ok

private theorem early_quiet {ex : app.Execution} (q : Quiet ex) (i : Player)
    (early : ex.environmentRecall.length < 4) : Quiet (activate i ex) := by
  apply quiet_activate q
  unfold announcement
  apply ite_eq_right
  rintro ⟨enough, _⟩
  change 4 ≤ (ex.environmentRecall.map _).length at enough
  rw [List.length_map] at enough
  omega

private theorem round_path {n : Nat} {ex : app.Execution} (t : proto.Trace (idle (n + 1) ex))
    (i : Player) (called : Called ex i) (z : proto.History) (seen : Seen z)
    (q : Quiet ex) (early : ex.environmentRecall.length < 4)
    (path : proto.HistoryReaches ⟨_, t⟩ z) :
    ∃ a, ∃ ok : Available (activate i ex) i a,
      proto.HistoryReaches ⟨_, roundTrace t i called a ok⟩ z ∧ Quiet (respondAt ex i a) := by
  have noneSeen := early_quiet q i early
  obtain ⟨a, ok, after⟩ := response_path _ z seen noneSeen (activation_path t i called z seen path)
  exact ⟨a, ok, after, quiet_respond noneSeen i a⟩

def markRound {n : Nat} {ex : app.Execution} (t : proto.Trace (idle (n + 1) ex))
    (i : Player) (called : Called ex i) :=
  roundTrace t i called ⟨some (mark i)⟩ (mark_allowed i _ _)

def markedHistory : proto.History :=
  ⟨markedControl, markRound (markRound (markRound (markRound initialTrace first rfl)
    second rfl) productCheck rfl) equalityCheck rfl⟩

private theorem submission_at_empty {ex : app.Execution} {i : Player} {a : app.Action}
    (ok : Available ex i a)
    (empty : ReactiveApplication.ResponseMenu.knownPackets (ex.logs i) (ex.observe app i) = []) :
    ∀ s, a.transmission = some s → s ∈ bounds.submissions [] := by
  intro s sent
  rcases a with ⟨tx⟩
  cases sent
  unfold Available raw MessageBounds.rawMenu at ok
  erw [ReactiveApplication.ResponseMenu.fromSubmissions_mem] at ok
  simp only [empty] at ok
  exact ok

/-- At every callback that sees a pending envelope the four canonical marks are
an ancestor of the entire raw history, including the players' hidden actions. -/
theorem marked_ancestor (z : proto.History) (seen : Seen z) :
    proto.HistoryReaches markedHistory z := by
  obtain ⟨x, hx, rx, qx⟩ := round_path initialTrace first rfl z seen (fun _ => rfl) (by decide)
    (initial_path z seen)
  obtain ⟨y, hy, ry, qy⟩ := round_path _ second rfl z seen qx (show 1 < 4 by decide) rx
  obtain ⟨c, hc, rc, qc⟩ := round_path _ productCheck rfl z seen qy (show 2 < 4 by decide) ry
  obtain ⟨d, hd, rd, qd⟩ := round_path _ equalityCheck rfl z seen qc (show 3 < 4 by decide) rc
  by_cases good : Markers (firstPass x y c d).network.inputs
  · have legal : ∀ a ∈ [x, y, c, d], ∀ s, a.transmission = some s → s ∈ bounds.submissions [] := by
      intro a mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact submission_at_empty hx rfl
      · exact submission_at_empty hy (by rcases x with ⟨_ | x⟩ <;> rfl)
      · exact submission_at_empty hc (by rcases x with ⟨_ | x⟩ <;> rcases y with ⟨_ | y⟩ <;> rfl)
      · exact submission_at_empty hd (by
          rcases x with ⟨_ | x⟩ <;> rcases y with ⟨_ | y⟩ <;> rcases c with ⟨_ | c⟩ <;> rfl)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := actions_of_markers x y c d legal good
    exact rd
  · have base := failed_fifth (firstPass x y c d) rfl good
    have later := activation_path _ first rfl z seen rd
    exact (rejected_descendant _ z later ⟨_, rfl, base.2, quiet_activate qd first base.1⟩ seen).elim

end Vegas.Examples.OffPathAudit
