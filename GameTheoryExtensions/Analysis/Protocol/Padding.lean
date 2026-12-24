module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.SharedDecisions
public import GameTheoryExtensions.Analysis.Protocol.ReachBounds

@[expose] public section

/-! # Forced moves do not change sequential equilibria

A padding of a game has the same decisions and, between them, moves that offer
one option only. It is described by reading each state of the padded game as a
state of the original one. A step of the padded game is then either a pause,
which has one possible outcome and keeps the reading, or it matches one step of
the original game: a decision with corresponding actions, or a step in which
nobody decides anything.

These conditions concern single steps
(`GameTheory.Protocol.InformationModel.Reading.Pads`). They imply that the two
games share their decisions, and hence that they have the same laws of final
states in sequential equilibrium
(`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open GameTheory GameTheory.Math.Probability ExecutionProtocol

variable {ι κ : Type*} {E : ExecutionProtocol ι} {F : ExecutionProtocol κ}

/-- How to read the states and actions of a game `N` as those of `M`. The play
of `N` starts where the history `origin` of `M` ends. -/
structure Reading (M : InformationModel E) (N : InformationModel F) where
  seat : ι → κ
  read : F.State → E.State
  translate : ∀ i, E.Action i → F.Action (seat i)
  origin : E.History

namespace Reading

variable {M : InformationModel E} {N : InformationModel F} (R : M.Reading N)

/-- The step from this state has one possible outcome, and nothing happens in
the original game. -/
def Pauses (state : F.State) : Prop :=
  (∀ j, F.active state j → (F.available state j).Subsingleton) ∧
    ∃ target, R.read target = R.read state ∧ ∀ joint, F.step state joint = PMF.pure target

/-- The joint actions contain corresponding actions. -/
def Corresponds {state : F.State}
    (joint : {joint : ∀ i, Option (E.Action i) // E.Legal (R.read state) joint})
    (joint' : {joint : ∀ j, Option (F.Action j) // F.Legal state joint}) : Prop :=
  ∀ i action, joint.1 i = some action → joint'.1 (R.seat i) = some (R.translate i action)

/-- The step from this state is a step of the original game. -/
structure Matches (state : F.State) : Prop where
  running : ¬ E.terminal (R.read state)
  decides : ∀ i, E.active (R.read state) i → F.active state (R.seat i) ∧
    Set.BijOn (R.translate i) (E.available (R.read state) i) (F.available state (R.seat i))
  forced : ∀ j, F.active state j →
    (∃ i, R.seat i = j ∧ E.active (R.read state) i) ∨ (F.available state j).Subsingleton
  step : ∀ joint joint', R.Corresponds joint joint' →
    (F.step state joint').map R.read = E.step (R.read state) joint
  faithful : ∀ joint, Set.InjOn R.read (F.step state joint).support

/-- A player of the original game decides at this state. -/
def Decides (i : ι) (state : F.State) : Prop := R.Matches state ∧ E.active (R.read state) i

/-- Every step of `N` is a pause or a step of `M`. In both games a state
determines its history, and one player moves at a time. -/
structure Pads [E.FiniteMovers] : Prop where
  seat_injective : Function.Injective R.seat
  tree : Function.Injective fun history : E.History => history.state
  tree' : Function.Injective fun history : F.History => history.state
  alone : ∀ (history : E.History) i i', E.active history.state i → E.active history.state i' →
    i = i'
  alone' : ∀ (history : F.History) j j', F.active history.state j → F.active history.state j' →
    j = j'
  active_running : ∀ (history : E.History) i, E.active history.state i →
    ¬ E.terminal history.state
  active_running' : ∀ (history : F.History) j, F.active history.state j →
    ¬ F.terminal history.state
  origin_state : R.origin.state = R.read F.init
  origin_certain : ∀ profile, M.historyReachWeight profile R.origin = 1
  origin_first : ∀ (history : E.History) i, E.active history.state i →
    E.HistoryReaches R.origin history
  terminal : ∀ history : F.History, F.terminal history.state → E.terminal (R.read history.state)
  cases : ∀ history : F.History, ¬ F.terminal history.state →
    R.Pauses history.state ∨ R.Matches history.state
  same_info : ∀ i (first second : F.History) (k k' : E.History), R.Decides i first.state →
    k.state = R.read first.state → k'.state = R.read second.state →
      (N.infoOf (R.seat i) second.trace = N.infoOf (R.seat i) first.trace ↔
        R.Decides i second.state ∧ M.infoOf i k'.trace = M.infoOf i k.trace)

variable {R}

/-! ## Histories -/

theorem Matches.exists_corresponds {state : F.State} (matching : R.Matches state)
    (joint' : {joint : ∀ j, Option (F.Action j) // F.Legal state joint}) :
    ∃ joint, R.Corresponds joint joint' := by
  have pick (i : ι) : ∃ option, LegalOption E (R.read state) i option ∧
      ∀ action, option = some action → joint'.1 (R.seat i) = some (R.translate i action) := by
    by_cases acts : E.active (R.read state) i
    · obtain ⟨acts', bijective⟩ := matching.decides i acts
      have allowed := F.legalOption_of_legal joint'.2 (R.seat i)
      obtain ⟨action', chosen⟩ := allowed.exists_eq_some_of_active _ acts'
      rw [chosen] at allowed ⊢
      obtain ⟨action, offered, rfl⟩ := bijective.surjOn allowed.2
      exact ⟨some action, ⟨acts, offered⟩, by rintro _ ⟨⟩; rfl⟩
    · exact ⟨none, acts, nofun⟩
  choose joint legal corresponds using pick
  exact ⟨⟨joint, legal_of_legalOption matching.running legal⟩, corresponds⟩

theorem Matches.exists_corresponds' (injective : Function.Injective R.seat) {state : F.State}
    (matching : R.Matches state) (running : ¬ F.terminal state)
    (joint : {joint : ∀ i, Option (E.Action i) // E.Legal (R.read state) joint}) :
    ∃ joint', R.Corresponds joint joint' := by
  obtain ⟨other, allowed⟩ := F.exists_legal running
  have pick (j : κ) : ∃ option, LegalOption F state j option ∧ ∀ i (same : R.seat i = j) action,
      joint.1 i = some action → option = some (same ▸ R.translate i action) := by
    by_cases shared : ∃ i, R.seat i = j ∧ E.active (R.read state) i
    · obtain ⟨i, rfl, acts⟩ := shared
      obtain ⟨acts', bijective⟩ := matching.decides i acts
      have legal := E.legalOption_of_legal joint.2 i
      obtain ⟨action, chosen⟩ := legal.exists_eq_some_of_active _ acts
      rw [chosen] at legal
      refine ⟨some (R.translate i action), ⟨acts', bijective.mapsTo legal.2⟩, ?_⟩
      intro i' same action' chosen'
      obtain rfl := injective same
      rw [chosen] at chosen'
      cases chosen'
      rfl
    · refine ⟨other j, F.legalOption_of_legal allowed j, fun i same action chosen => ?_⟩
      have legal := E.legalOption_of_legal joint.2 i
      rw [chosen] at legal
      exact absurd ⟨i, same, legal.1⟩ shared
  choose joint' legal corresponds using pick
  exact ⟨⟨joint', legal_of_legalOption running legal⟩, fun i action chosen =>
    corresponds _ i rfl action chosen⟩

namespace Pads

variable [E.FiniteMovers] (P : R.Pads)
include P

theorem exists_history : ∀ {state : F.State} (_ : F.Trace state),
    ∃ history : E.History, history.state = R.read state
  | _, .start => ⟨R.origin, P.origin_state⟩
  | _, .extend (source := source) prior joint legal reached => by
      obtain ⟨⟨before, trace⟩, same⟩ := exists_history prior
      change before = _ at same
      subst same
      rcases P.cases ⟨source, prior⟩ legal.1 with ⟨_, target, same, certain⟩ | matching
      · rw [certain, PMF.mem_support_pure_iff] at reached
        exact ⟨⟨_, trace⟩, reached ▸ same.symm⟩
      · obtain ⟨own, corresponds⟩ := matching.exists_corresponds ⟨joint, legal⟩
        refine ⟨⟨_, trace.extend own.1 own.2 (target := R.read _) ?_⟩, rfl⟩
        rw [← matching.step own ⟨joint, legal⟩ corresponds]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, reached, rfl⟩

/-- The history of the original game at this point. -/
def history (h : F.History) : E.History := (P.exists_history h.trace).choose

theorem history_state (h : F.History) : (P.history h).state = R.read h.state :=
  (P.exists_history h.trace).choose_spec

theorem history_eq {h : F.History} {k : E.History} (same : k.state = R.read h.state) :
    P.history h = k := P.tree ((P.history_state h).trans same.symm)

theorem history_init : P.history F.initHistory = R.origin := P.history_eq P.origin_state

/-- A pause keeps the history of the original game. -/
theorem history_pause {h : F.History} (pauses : R.Pauses h.state)
    {joint : ∀ j, Option (F.Action j)} (legal : F.Legal h.state joint) {target : F.State}
    (reached : target ∈ (F.step h.state ⟨joint, legal⟩).support) :
    P.history (h.extend legal reached) = P.history h := by
  obtain ⟨_, next, same, certain⟩ := pauses
  refine P.history_eq ((P.history_state h).trans ?_)
  rw [certain, PMF.mem_support_pure_iff] at reached
  exact (reached ▸ same).symm

/-- Other steps extend it by a step. -/
theorem history_step {h : F.History} (matching : R.Matches h.state)
    {joint : ∀ j, Option (F.Action j)} (legal : F.Legal h.state joint) {target : F.State}
    (reached : target ∈ (F.step h.state ⟨joint, legal⟩).support) :
    ∃ (own : ∀ i, Option (E.Action i)) (legal' : E.Legal (P.history h).state own)
      (reached' : R.read target ∈ (E.step (P.history h).state ⟨own, legal'⟩).support),
      P.history (h.extend legal reached) = (P.history h).extend legal' reached' := by
  have state := P.history_state h
  generalize P.history h = k at state ⊢
  obtain ⟨before, trace⟩ := k
  change before = _ at state
  subst state
  obtain ⟨own, corresponds⟩ := matching.exists_corresponds ⟨joint, legal⟩
  refine ⟨own.1, own.2, ?_, P.history_eq rfl⟩
  change _ ∈ (E.step (R.read h.state) own).support
  rw [← matching.step own ⟨joint, legal⟩ corresponds]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, reached, rfl⟩

/-- Every step of the original game is a step of the padded one. -/
theorem exists_step {h : F.History} (matching : R.Matches h.state) (running : ¬ F.terminal h.state)
    {own : ∀ i, Option (E.Action i)} (legal : E.Legal (P.history h).state own) {target : E.State}
    (reached : target ∈ (E.step (P.history h).state ⟨own, legal⟩).support) :
    ∃ later : F.History, F.HistorySuccessor later h ∧
      P.history later = (P.history h).extend legal reached := by
  have state := P.history_state h
  generalize P.history h = k at state legal reached ⊢
  obtain ⟨before, trace⟩ := k
  change before = _ at state
  subst state
  obtain ⟨joint, corresponds⟩ :=
    matching.exists_corresponds' P.seat_injective running ⟨own, legal⟩
  change _ ∈ (E.step (R.read h.state) _).support at reached
  have moved := reached
  rw [← matching.step ⟨own, legal⟩ joint corresponds] at moved
  obtain ⟨next, reached', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
  exact ⟨h.extend joint.2 reached', ⟨joint.1, joint.2, reached'⟩, P.history_eq rfl⟩

/-- The reading separates the results of a step, also those of different actions. -/
theorem faithful {h : F.History} (matching : R.Matches h.state)
    {joint joint' : {joint : ∀ j, Option (F.Action j) // F.Legal h.state joint}}
    {target target' : F.State} (reached : target ∈ (F.step h.state joint).support)
    (reached' : target' ∈ (F.step h.state joint').support)
    (same : R.read target = R.read target') : target = target' := by
  have state := P.history_state h
  generalize P.history h = k at state
  obtain ⟨before, trace⟩ := k
  change before = _ at state
  subst state
  obtain ⟨own, corresponds⟩ := matching.exists_corresponds joint
  obtain ⟨own', corresponds'⟩ := matching.exists_corresponds joint'
  have moved : R.read target ∈ (E.step (R.read h.state) own).support := by
    rw [← matching.step own joint corresponds]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, reached, rfl⟩
  have moved' : R.read target ∈ (E.step (R.read h.state) own').support := by
    rw [← matching.step own' joint' corresponds', same]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, reached', rfl⟩
  have histories : (⟨_, trace.extend own.1 own.2 moved⟩ : E.History) =
      ⟨_, trace.extend own'.1 own'.2 moved'⟩ := P.tree rfl
  have owns : own.1 = own'.1 := by
    injection histories with _ traces
    injection traces
  obtain rfl : joint = joint' := by
    refine Subtype.ext (funext fun j => ?_)
    have allowed := F.legalOption_of_legal joint.2 j
    have allowed' := F.legalOption_of_legal joint'.2 j
    by_cases acts : F.active h.state j
    · rcases matching.forced j acts with ⟨i, rfl, decides⟩ | single
      · obtain ⟨action, chosen⟩ :=
          (E.legalOption_of_legal own.2 i).exists_eq_some_of_active _ decides
        exact (corresponds i action chosen).trans
          (corresponds' i action (owns ▸ chosen)).symm
      · obtain ⟨action, chosen⟩ := allowed.exists_eq_some_of_active _ acts
        obtain ⟨action', chosen'⟩ := allowed'.exists_eq_some_of_active _ acts
        rw [chosen] at allowed ⊢
        rw [chosen'] at allowed' ⊢
        exact congrArg some (single allowed.2 allowed'.2)
    · rw [allowed.eq_none_of_inactive _ acts, allowed'.eq_none_of_inactive _ acts]
  exact matching.faithful joint reached reached' same

theorem not_pauses {h : F.History} (matching : R.Matches h.state) (running : ¬ F.terminal h.state) :
    ¬ R.Pauses h.state := by
  rintro pauses
  obtain ⟨joint, legal⟩ := F.exists_legal running
  obtain ⟨target, reached⟩ := (F.step h.state ⟨joint, legal⟩).support_nonempty
  obtain ⟨own, legal', reached', same⟩ := P.history_step matching legal reached
  rw [P.history_pause pauses] at same
  have lengths := congrArg (fun history : E.History => history.trace.length) same
  simp only [History.extend, Trace.length] at lengths
  omega

variable (R) in
/-- The game has stopped, or its next step is one of the original game. -/
def Settled (h : F.History) : Prop := F.terminal h.state ∨ R.Matches h.state

/-- After finitely many pauses the game is settled. -/
theorem exists_settled (certificate : F.WellFoundedHistories) (h : F.History) :
    ∃ later, Settled R later ∧ P.history later = P.history h := by
  induction h using certificate.induction with
  | _ h ih =>
      by_cases stopped : F.terminal h.state
      · exact ⟨h, .inl stopped, rfl⟩
      · rcases P.cases h stopped with pauses | matching
        · obtain ⟨joint, legal⟩ := F.exists_legal stopped
          obtain ⟨target, reached⟩ := (F.step h.state ⟨joint, legal⟩).support_nonempty
          obtain ⟨later, settled, same⟩ := ih (h.extend legal reached) ⟨joint, legal, reached⟩
          exact ⟨later, settled, same.trans (P.history_pause pauses legal reached)⟩
        · exact ⟨h, .inr matching, rfl⟩

/-- Every history after the origin has a settled counterpart. -/
theorem exists_counterpart (certificate : F.WellFoundedHistories) {k : E.History}
    (later : E.HistoryReaches R.origin k) : ∃ h, Settled R h ∧ P.history h = k := by
  obtain ⟨fuel, reaches⟩ := later
  have start : ∃ h, Settled R h ∧ P.history h = R.origin := by
    obtain ⟨h, settled, same⟩ := P.exists_settled certificate F.initHistory
    exact ⟨h, settled, same.trans P.history_init⟩
  generalize R.origin = first at reaches start
  induction reaches with
  | refl => exact start
  | step joint legal reached rest ih =>
      refine ih ?_
      obtain ⟨h, settled, rfl⟩ := start
      have running : ¬ F.terminal h.state := fun stopped =>
        legal.1 (P.history_state h ▸ P.terminal h stopped)
      obtain ⟨next, -, same⟩ :=
        P.exists_step (settled.resolve_left running) running legal reached
      obtain ⟨h', settled', same'⟩ := P.exists_settled certificate next
      exact ⟨h', settled', same'.trans same⟩

variable (R) in
omit P in
/-- The second history follows the first one after pauses only. -/
private inductive Follows : F.History → F.History → Prop
  | refl (h : F.History) : Follows h h
  | step {h later : F.History} {joint : ∀ j, Option (F.Action j)} {target : F.State}
      (pauses : R.Pauses h.state) (legal : F.Legal h.state joint)
      (reached : target ∈ (F.step h.state ⟨joint, legal⟩).support)
      (rest : Follows (h.extend legal reached) later) : Follows h later

omit P [E.FiniteMovers] in
private theorem Follows.snoc {first h : F.History} (follows : Follows R first h)
    {joint : ∀ j, Option (F.Action j)} {target : F.State} (pauses : R.Pauses h.state)
    (legal : F.Legal h.state joint) (reached : target ∈ (F.step h.state ⟨joint, legal⟩).support) :
    Follows R first (h.extend legal reached) := by
  induction follows with
  | refl => exact .step pauses legal reached (.refl _)
  | step pauses' legal' reached' rest ih => exact .step pauses' legal' reached' (ih pauses _ _)

private theorem Follows.history_eq {first h : F.History} (follows : Follows R first h) :
    P.history h = P.history first := by
  induction follows with
  | refl => rfl
  | step pauses legal reached rest ih => exact ih.trans (P.history_pause pauses legal reached)

private theorem Follows.unique {first h h' : F.History} (follows : Follows R first h)
    (follows' : Follows R first h') (settled : Settled R h) (settled' : Settled R h') :
    h = h' := by
  have clash {h : F.History} {joint : ∀ j, Option (F.Action j)} (settled : Settled R h)
      (legal : F.Legal h.state joint) : ¬ R.Pauses h.state :=
    P.not_pauses (settled.resolve_left legal.1) legal.1
  induction follows with
  | refl =>
      cases follows' with
      | refl => rfl
      | step pauses legal => exact absurd pauses (clash settled legal)
  | step pauses legal reached rest ih =>
      cases follows' with
      | refl => exact absurd pauses (clash settled' legal)
      | step _ legal' reached' rest' =>
          refine ih ?_ settled
          convert rest' using 1
          obtain ⟨_, target, -, certain⟩ := pauses
          rw [certain, PMF.mem_support_pure_iff] at reached reached'
          exact P.tree' (reached.trans reached'.symm)

private theorem exists_first : ∀ {state : F.State} (trace : F.Trace state),
    ∃ first, Follows R first ⟨state, trace⟩ ∧ (first = F.initHistory ∨
      ∃ h : F.History, R.Matches h.state ∧
        ∃ (joint : ∀ j, Option (F.Action j)) (legal : F.Legal h.state joint)
          (target : F.State) (reached : target ∈ (F.step h.state ⟨joint, legal⟩).support),
          first = h.extend legal reached)
  | _, .start => ⟨_, .refl _, .inl rfl⟩
  | _, .extend (source := source) prior joint legal reached => by
      rcases P.cases ⟨source, prior⟩ legal.1 with pauses | matching
      · obtain ⟨first, follows, cause⟩ := exists_first prior
        exact ⟨first, follows.snoc pauses legal reached, cause⟩
      · exact ⟨_, .refl _, .inr ⟨⟨source, prior⟩, matching, joint, legal, _, reached, rfl⟩⟩

private theorem origin_le : ∀ {state : F.State} (trace : F.Trace state),
    R.origin.trace.length ≤ (P.history ⟨state, trace⟩).trace.length
  | _, .start => (congrArg (fun k : E.History => k.trace.length) P.history_init).ge
  | _, .extend (source := source) prior joint legal reached => by
      have before := origin_le prior
      rcases P.cases ⟨source, prior⟩ legal.1 with pauses | matching
      · exact before.trans_eq (congrArg (fun k : E.History => k.trace.length)
          (P.history_pause pauses legal reached)).symm
      · obtain ⟨own, legal', reached', same⟩ := P.history_step matching legal reached
        refine (before.trans (Nat.le_succ _)).trans_eq
          (congrArg (fun k : E.History => k.trace.length) same).symm

/-- Settled histories have different counterparts. -/
theorem history_injective {h h' : F.History} (settled : Settled R h) (settled' : Settled R h')
    (same : P.history h = P.history h') : h = h' := by
  induction length : (P.history h).trace.length using Nat.strong_induction_on
    generalizing h h' with
  | _ n ih =>
      obtain ⟨first, follows, cause⟩ := P.exists_first h.trace
      obtain ⟨first', follows', cause'⟩ := P.exists_first h'.trace
      suffices equal : first = first' by
        subst equal
        exact follows.unique P follows' settled settled'
      have firsts : P.history first = P.history first' :=
        (follows.history_eq P).symm.trans (same.trans (follows'.history_eq P))
      have longer {b : F.History} (matching : R.Matches b.state)
          {joint : ∀ j, Option (F.Action j)} (legal : F.Legal b.state joint) {target : F.State}
          (reached : target ∈ (F.step b.state ⟨joint, legal⟩).support) :
          (P.history (b.extend legal reached)).prior = P.history b ∧
            (P.history (b.extend legal reached)).trace.length =
              (P.history b).trace.length + 1 := by
        obtain ⟨own, legal', reached', same⟩ := P.history_step matching legal reached
        rw [same]
        exact ⟨rfl, rfl⟩
      rcases cause with rfl | ⟨b, matching, joint, legal, target, reached, rfl⟩ <;>
        rcases cause' with rfl | ⟨b', matching', joint', legal', target', reached', rfl⟩
      · rfl
      · have := (longer matching' legal' reached').2
        rw [← firsts, P.history_init] at this
        have : _ ≤ (P.history b').trace.length := P.origin_le b'.trace
        omega
      · have := (longer matching legal reached).2
        rw [firsts, P.history_init] at this
        have : _ ≤ (P.history b).trace.length := P.origin_le b.trace
        omega
      · have grown := longer matching legal reached
        have grown' := longer matching' legal' reached'
        have before : P.history b = P.history b' :=
          grown.1.symm.trans ((congrArg History.prior firsts).trans grown'.1)
        have shorter : (P.history b).trace.length < n := by
          rw [← length, show P.history h = _ from follows.history_eq P, grown.2]
          exact Nat.lt_succ_self _
        obtain rfl := ih _ shorter (.inr matching) (.inr matching') before rfl
        have states := congrArg History.state firsts
        rw [P.history_state, P.history_state] at states
        exact P.tree' (P.faithful matching reached reached' states)

/-! ## Shared decisions -/

/-- At a decision of the original game, the padded game is at a decision too. -/
theorem decides {h : F.History} {i : ι} (settled : Settled R h)
    (acts : E.active (P.history h).state i) : R.Decides i h.state := by
  have running := P.active_running _ i acts
  rw [P.history_state] at acts running
  exact ⟨settled.resolve_left fun stopped => running (P.terminal h stopped), acts⟩

theorem exists_decision (certificate : F.WellFoundedHistories) (i : ι)
    (own : M.InformationSite i) :
    ∃ h : F.History, R.Decides i h.state ∧ M.infoOf i (P.history h).trace = own.1 := by
  obtain ⟨k, _, _⟩ := own.2
  obtain ⟨h, settled, same⟩ :=
    P.exists_counterpart certificate (P.origin_first k.1 i (own.active M k))
  exact ⟨h, P.decides settled (same ▸ own.active M k), same ▸ k.2⟩

theorem running {h : F.History} {i : ι} (decides : R.Decides i h.state) :
    ¬ F.terminal h.state := P.active_running' h _ (decides.1.decides i decides.2).1

/-- The information set of the padded game at a decision of the original one. -/
def site (certificate : F.WellFoundedHistories) (i : ι) (own : M.InformationSite i) :
    N.InformationSite (R.seat i) :=
  let found := (P.exists_decision certificate i own).choose_spec.1
  ⟨N.infoOf (R.seat i) (P.exists_decision certificate i own).choose.trace, ⟨_, rfl⟩,
    P.running found, by
      obtain ⟨acts, bijective⟩ := found.1.decides i found.2
      obtain ⟨joint, legal⟩ := F.exists_legal (P.running found)
      have allowed := F.legalOption_of_legal legal (R.seat i)
      obtain ⟨action, chosen⟩ := allowed.exists_eq_some_of_active _ acts
      exact ⟨action, (N.menu_adequate _ _ _).mpr (chosen ▸ allowed)⟩⟩

theorem mem_site (certificate : F.WellFoundedHistories) (i : ι) (own : M.InformationSite i)
    (h : F.History) : N.infoOf (R.seat i) h.trace = (P.site certificate i own).1 ↔
      R.Decides i h.state ∧ M.infoOf i (P.history h).trace = own.1 := by
  have found := (P.exists_decision certificate i own).choose_spec
  rw [← found.2]
  exact P.same_info i _ h _ _ found.1 (P.history_state _) (P.history_state _)

private theorem exists_option {h : F.History} {i : ι} (decides : R.Decides i h.state)
    (option : Option (E.Action i)) (allowed : option ∈ M.menu i (M.infoOf i (P.history h).trace)) :
    ∃ action ∈ E.available (R.read h.state) i, option = some action := by
  have legal := (M.menu_adequate i _ option).mp allowed
  rw [P.history_state] at legal
  obtain ⟨action, rfl⟩ := legal.exists_eq_some_of_active _ decides.2
  exact ⟨action, legal.2, rfl⟩

theorem translate_mem {h : F.History} {i : ι} (decides : R.Decides i h.state)
    {option : Option (E.Action i)}
    (allowed : option ∈ M.menu i (M.infoOf i (P.history h).trace)) :
    option.map (R.translate i) ∈ N.menu (R.seat i) (N.infoOf (R.seat i) h.trace) := by
  obtain ⟨action, offered, rfl⟩ := P.exists_option decides option allowed
  obtain ⟨acts, bijective⟩ := decides.1.decides i decides.2
  exact (N.menu_adequate _ _ _).mpr ⟨acts, bijective.mapsTo offered⟩

/-- Translating the actions at an information set. -/
def option (certificate : F.WellFoundedHistories) (i : ι) (own : M.InformationSite i)
    (choice : M.Choice i own.1) : N.Choice (R.seat i) (P.site certificate i own).1 :=
  ⟨choice.1.map (R.translate i), P.translate_mem (P.exists_decision certificate i own).choose_spec.1
    (by rw [(P.exists_decision certificate i own).choose_spec.2]; exact choice.2)⟩

theorem option_bijective (certificate : F.WellFoundedHistories) (i : ι)
    (own : M.InformationSite i) : Function.Bijective (P.option certificate i own) := by
  have found := (P.exists_decision certificate i own).choose_spec
  obtain ⟨acts, bijective⟩ := found.1.1.decides i found.1.2
  refine ⟨fun first second same => Subtype.ext ?_, fun ⟨option, allowed⟩ => ?_⟩
  · obtain ⟨action, offered, chosen⟩ :=
      P.exists_option found.1 first.1 (by rw [found.2]; exact first.2)
    obtain ⟨action', offered', chosen'⟩ :=
      P.exists_option found.1 second.1 (by rw [found.2]; exact second.2)
    have equal := congrArg Subtype.val same
    simp only [option, chosen, chosen', Option.map_some, Option.some.injEq] at equal
    rw [chosen, chosen', bijective.injOn offered offered' equal]
  · have legal := (N.menu_adequate _ _ _).mp allowed
    obtain ⟨action', rfl⟩ := legal.exists_eq_some_of_active _ acts
    obtain ⟨action, offered, rfl⟩ := bijective.surjOn legal.2
    have allowed' : some action ∈ M.menu i own.1 := by
      rw [← found.2]
      refine (M.menu_adequate _ _ _).mpr ?_
      rw [P.history_state]
      exact ⟨found.1.2, offered⟩
    exact ⟨⟨some action, allowed'⟩, rfl⟩

/-- The original history of a history in an information set. -/
def member (certificate : F.WellFoundedHistories) (i : ι) (own : M.InformationSite i)
    (h : N.InformationHistory (R.seat i) (P.site certificate i own).1) :
    M.InformationHistory i own.1 :=
  ⟨P.history h.1, ((P.mem_site certificate i own h.1).mp h.2).2⟩

theorem member_bijective (certificate : F.WellFoundedHistories) (i : ι)
    (own : M.InformationSite i) : Function.Bijective (P.member certificate i own) := by
  refine ⟨fun first second same => Subtype.ext ?_, fun k => ?_⟩
  · exact P.history_injective (.inr ((P.mem_site certificate i own _).mp first.2).1.1)
      (.inr ((P.mem_site certificate i own _).mp second.2).1.1) (congrArg Subtype.val same)
  · obtain ⟨h, settled, same⟩ :=
      P.exists_counterpart certificate (P.origin_first k.1 i (own.active M k))
    exact ⟨⟨h, (P.mem_site certificate i own h).mpr
      ⟨P.decides settled (same ▸ own.active M k), same ▸ k.2⟩⟩, Subtype.ext same⟩

/-- The information set at a decision. -/
def siteOf {h : F.History} {i : ι} (decides : R.Decides i h.state) : M.InformationSite i :=
  ⟨M.infoOf i (P.history h).trace, ⟨_, rfl⟩, by rw [P.history_state]; exact decides.1.running, by
    have acts : E.active (P.history h).state i := by rw [P.history_state]; exact decides.2
    obtain ⟨joint, legal⟩ := E.exists_legal (P.active_running _ i acts)
    have allowed := E.legalOption_of_legal legal i
    obtain ⟨action, chosen⟩ := allowed.exists_eq_some_of_active _ acts
    exact ⟨action, (M.menu_adequate _ _ _).mpr (chosen ▸ allowed)⟩⟩

theorem site_siteOf (certificate : F.WellFoundedHistories) {h : F.History} {i : ι}
    (decides : R.Decides i h.state) :
    (P.site certificate i (P.siteOf decides)).1 = N.infoOf (R.seat i) h.trace :=
  ((P.mem_site certificate i _ h).mpr ⟨decides, rfl⟩).symm

omit [E.FiniteMovers] P in
private theorem subsingleton_choice {h : F.History} {j : κ} (acts : F.active h.state j)
    (single : (F.available h.state j).Subsingleton) :
    Subsingleton (N.Choice j (N.infoOf j h.trace)) := by
  refine N.subsingleton_choice_of_menu_subsingleton _ fun first mem second mem' => ?_
  have legal := (N.menu_adequate _ _ _).mp mem
  have legal' := (N.menu_adequate _ _ _).mp mem'
  obtain ⟨action, rfl⟩ := legal.exists_eq_some_of_active _ acts
  obtain ⟨action', rfl⟩ := legal'.exists_eq_some_of_active _ acts
  exact congrArg some (single legal.2 legal'.2)

/-- A padding shares the decisions of the original game. -/
def shared (certificate : F.WellFoundedHistories) : M.SharedDecisions N where
  seat := R.seat
  seat_injective := P.seat_injective
  site := P.site certificate
  site_injective i own own' same := by
    have found := (P.exists_decision certificate i own).choose_spec
    have here := (P.mem_site certificate i own' (P.exists_decision certificate i own).choose).mp
      (congrArg Subtype.val same)
    exact Subtype.ext (found.2.symm.trans here.2)
  forced j place := by
    obtain ⟨⟨h, info⟩, running, _⟩ := place.2
    have acts := place.active N ⟨h, info⟩
    have alone (single : (F.available h.state j).Subsingleton) :
        Subsingleton (N.Choice j place.1) := info ▸ subsingleton_choice acts single
    rcases P.cases h running with pauses | matching
    · exact .inl (alone (pauses.1 j acts))
    · rcases matching.forced j acts with ⟨i, rfl, decides⟩ | single
      · exact .inr ⟨i, P.siteOf ⟨matching, decides⟩, Sigma.ext rfl (heq_of_eq
          (Subtype.ext ((P.site_siteOf certificate _).trans info)))⟩
      · exact .inl (alone single)
  choice i own := Equiv.ofBijective _ (P.option_bijective certificate i own)
  history i own := (Equiv.ofBijective _ (P.member_bijective certificate i own)).symm

/-! ## Laws of play -/

omit P in
private theorem joint_bind {ι : Type*} {E : ExecutionProtocol ι} [E.FiniteMovers]
    (M : InformationModel E) [DecidableEq ι] {α : Type*} (profile : (i : ι) → M.BehavioralPolicy i)
    {state : E.State} (trace : E.Trace state) (running : ¬ E.terminal state) (i : ι)
    (alone : ∀ i', E.active state i' → i' = i)
    (f : {joint : ∀ i, Option (E.Action i) // E.Legal state joint} → PMF α)
    (g : Option (E.Action i) → PMF α)
    (same : ∀ option legal, f ⟨E.singletonJoint i option, legal⟩ = g option) :
    (M.behavioralJoint profile trace running).bind f =
      ((profile i (M.infoOf i trace)).map Subtype.val).bind g := by
  rw [M.behavioralJoint_eq_map_of_at_most_one_active profile trace running i alone,
    PMF.bind_map, PMF.bind_map]
  exact bind_congr_on_support _ fun choice _ => same choice.1 _

omit P in
private theorem run_map_state {ι : Type*} {E : ExecutionProtocol ι} [E.FiniteMovers]
    (M : InformationModel E) (profile : (i : ι) → M.BehavioralPolicy i) {h : E.History}
    (running : ¬ E.terminal h.state) :
    (M.runBehavioralFrom profile 1 h).map History.state =
      (M.behavioralJoint profile h.trace running).bind (E.step h.state) := by
  rw [M.runBehavioralFrom_succ_of_not_terminal profile 0 running, PMF.map_bind]
  refine bind_congr_on_support _ fun joint _ => ?_
  rw [map_bindOnSupport]
  exact (bindOnSupport_eq_bind_of_eq_on_support _ fun _ _ => PMF.pure_map _ _).trans
    (PMF.bind_pure _)

variable [F.FiniteMovers]

omit P in
/-- Corresponding laws at a decision give corresponding steps. -/
private theorem step_law {h : F.History} {k : E.History} (state : k.state = R.read h.state)
    (matching : R.Matches h.state) (running : ¬ F.terminal h.state)
    (running' : ¬ E.terminal k.state)
    (alone : ∀ i i', E.active k.state i → E.active k.state i' → i = i')
    (alone' : ∀ j j', F.active h.state j → F.active h.state j' → j = j')
    {profile : (i : ι) → M.BehavioralPolicy i} {profile' : (j : κ) → N.BehavioralPolicy j}
    (laws : ∀ i, E.active k.state i →
      (profile' (R.seat i) (N.infoOf (R.seat i) h.trace)).map Subtype.val =
        ((profile i (M.infoOf i k.trace)).map Subtype.val).map (Option.map (R.translate i))) :
    ((N.behavioralJoint profile' h.trace running).bind (F.step h.state)).map R.read =
      (M.behavioralJoint profile k.trace running').bind (E.step k.state) := by
  classical
  obtain ⟨before, trace⟩ := k
  change before = _ at state
  subst state
  rw [PMF.map_bind]
  by_cases idle : ∀ i, ¬ E.active (R.read h.state) i
  · have constant (joint') : (F.step h.state joint').map R.read =
        E.step (R.read h.state) ⟨E.noop, E.noop_isLegal running' idle⟩ :=
      matching.step _ joint' nofun
    have constant' (joint) : E.step (R.read h.state) joint =
        E.step (R.read h.state) ⟨E.noop, E.noop_isLegal running' idle⟩ :=
      congrArg _ (Subtype.ext (E.eq_noop_of_legal_of_inactive joint.2 idle))
    rw [funext constant, PMF.bind_const]
    exact ((congrArg _ (funext constant')).trans (PMF.bind_const _ _)).symm
  · push Not at idle
    obtain ⟨i, acts⟩ := idle
    let g (option : Option (E.Action i)) : PMF E.State :=
      if legal : E.Legal (R.read h.state) (E.singletonJoint i option) then
        E.step (R.read h.state) ⟨_, legal⟩ else PMF.pure (R.read h.state)
    let g' (option : Option (F.Action (R.seat i))) : PMF E.State :=
      if legal : F.Legal h.state (F.singletonJoint (R.seat i) option) then
        (F.step h.state ⟨_, legal⟩).map R.read else PMF.pure (R.read h.state)
    rw [joint_bind N profile' h.trace running (R.seat i)
        (fun j other => alone' _ _ other (matching.decides i acts).1) _ g'
        fun option legal => by simp only [g', dite_eq_left legal],
      joint_bind M profile trace running' i (fun i' other => alone _ _ other acts) _ g
        fun option legal => by simp only [g, dite_eq_left legal],
      laws i acts, PMF.bind_map]
    refine bind_congr_on_support _ fun option chosen => ?_
    obtain ⟨⟨_, allowed⟩, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
    have option_legal := (M.menu_adequate i trace _).mp allowed
    obtain ⟨action, rfl⟩ := option_legal.exists_eq_some_of_active _ acts
    have legal : E.Legal (R.read h.state) (E.singletonJoint i (some action)) := by
      refine legal_of_legalOption running' fun i' => ?_
      by_cases same : i' = i
      · subst same
        rw [singletonJoint_self]
        exact option_legal
      · rw [singletonJoint_of_ne (hne := same)]
        exact fun other => same (alone _ _ other acts)
    obtain ⟨acts', bijective⟩ := matching.decides i acts
    have legal' : F.Legal h.state
        (F.singletonJoint (R.seat i) (some (R.translate i action))) := by
      refine legal_of_legalOption running fun j => ?_
      by_cases same : j = R.seat i
      · subst same
        rw [singletonJoint_self]
        exact ⟨acts', bijective.mapsTo option_legal.2⟩
      · rw [singletonJoint_of_ne (hne := same)]
        exact fun other => same (alone' _ _ other acts')
    refine (dite_eq_left legal').trans (Eq.trans ?_ (dite_eq_left legal).symm)
    refine matching.step _ _ fun i' action' chosen' => ?_
    by_cases same : i' = i
    · subst same
      simp only [singletonJoint_self, Option.some.injEq] at chosen' ⊢
      rw [chosen', Option.map_some]
    · simp only [singletonJoint_of_ne (hne := same), reduceCtorEq] at chosen'

variable {certificate : F.WellFoundedHistories} {profile : (i : ι) → M.BehavioralPolicy i}
  {profile' : (j : κ) → N.BehavioralPolicy j}

omit [F.FiniteMovers] in
private theorem agrees_law (agrees : (P.shared certificate).Agrees profile profile')
    {h : F.History} {i : ι} (decides : R.Decides i h.state) :
    (profile' (R.seat i) (N.infoOf (R.seat i) h.trace)).map Subtype.val =
      ((profile i (M.infoOf i (P.history h).trace)).map Subtype.val).map
        (Option.map (R.translate i)) := by
  have moved {info info' : N.InfoState (R.seat i)} (same : info = info') :
      (profile' (R.seat i) info).map Subtype.val = (profile' (R.seat i) info').map Subtype.val := by
    subst same
    rfl
  rw [← moved (P.site_siteOf certificate decides)]
  refine (congrArg (PMF.map Subtype.val) (agrees i (P.siteOf decides)).symm).trans ?_
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- One step of play, read in the original game. -/
theorem run_one (agrees : (P.shared certificate).Agrees profile profile') {h : F.History}
    (matching : R.Matches h.state) (running : ¬ F.terminal h.state) :
    (N.runBehavioralFrom profile' 1 h).map P.history =
      M.runBehavioralFrom profile 1 (P.history h) := by
  have running' : ¬ E.terminal (P.history h).state := P.history_state h ▸ matching.running
  refine pmf_map_injective P.tree ?_
  rw [PMF.map_comp]
  refine Eq.trans (Eq.trans ?_ (step_law (P.history_state h) matching running running'
    (P.alone _) (P.alone' _) fun i acts => P.agrees_law agrees
      ⟨matching, P.history_state h ▸ acts⟩)) (run_map_state M profile running').symm
  rw [← run_map_state N profile' running, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext P.history_state)

omit P [E.FiniteMovers] in
private theorem run_support {h later : F.History} (running : ¬ F.terminal h.state)
    (reached : later ∈ (N.runBehavioralFrom profile' 1 h).support) :
    ∃ joint, later.state ∈ (F.step h.state joint).support := by
  have mapped : later.state ∈ ((N.runBehavioralFrom profile' 1 h).map History.state).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨_, reached, rfl⟩
  rw [run_map_state N profile' running, PMF.support_bind] at mapped
  obtain ⟨joint, _, moved⟩ := Set.mem_iUnion₂.mp mapped
  exact ⟨joint, moved⟩

omit P [E.FiniteMovers] in
private theorem run_pause {h : F.History} (pauses : R.Pauses h.state)
    (running : ¬ F.terminal h.state) : ∃ target, R.read target = R.read h.state ∧
      (N.runBehavioralFrom profile' 1 h).map History.state = PMF.pure target := by
  obtain ⟨_, target, same, certain⟩ := pauses
  exact ⟨target, same, by rw [run_map_state N profile' running, funext certain, PMF.bind_const]⟩

/-- Corresponding histories are reached with the same probability. -/
theorem reach (agrees : (P.shared certificate).Agrees profile profile') :
    ∀ {state : F.State} (trace : F.Trace state),
      M.historyReachWeight profile (P.history ⟨state, trace⟩) =
        N.historyReachWeight profile' ⟨state, trace⟩
  | _, .start => by
      have one := N.historyReachWeight_initHistory profile'
      have one' := P.origin_certain profile
      rw [← P.history_init] at one'
      exact one'.trans one.symm
  | target, .extend (source := source) prior joint legal reached => by
      have before := reach agrees prior
      let h : F.History := ⟨source, prior⟩
      let later : F.History := h.extend legal reached
      change M.historyReachWeight profile (P.history later) = N.historyReachWeight profile' later
      rw [N.historyReachWeight_eq_prior_mul profile' later (Nat.succ_pos _)]
      change _ = N.historyReachWeight profile' h * N.runBehavioralFrom profile' 1 h later
      rw [← before]
      rcases P.cases h legal.1 with pauses | matching
      · obtain ⟨next, -, certain⟩ := run_pause (N := N) (profile' := profile') pauses legal.1
        have here : target = next := by
          obtain ⟨_, other, -, certain'⟩ := pauses
          rw [certain', PMF.mem_support_pure_iff] at reached
          rw [run_map_state N profile' legal.1, funext certain', PMF.bind_const] at certain
          exact reached.trans ((PMF.mem_support_pure_iff _ _).mp
            (certain ▸ (PMF.mem_support_pure_iff _ _).mpr rfl))
        rw [P.history_pause pauses legal reached, ← pmf_map_apply_of_injective _ P.tree' later]
        change _ = _ * ((N.runBehavioralFrom profile' 1 h).map History.state) target
        rw [certain, here, PMF.pure_apply, ite_eq_left rfl, mul_one]
      · obtain ⟨own, legal', reached', same⟩ := P.history_step matching legal reached
        have prior' : (P.history later).prior = P.history h := congrArg History.prior same
        have positive : 0 < (P.history later).trace.length :=
          (congrArg (fun k : E.History => k.trace.length) same).symm ▸ Nat.succ_pos _
        rw [M.historyReachWeight_eq_prior_mul profile _ positive, prior',
          ← P.run_one agrees matching legal.1, PMF.map_apply, tsum_eq_single later]
        · rw [ite_eq_left rfl]
        · intro other different
          split_ifs with equal
          · by_contra possible
            obtain ⟨joint', moved⟩ :=
              run_support legal.1 ((PMF.mem_support_iff _ _).mpr possible)
            have states := congrArg History.state equal
            rw [P.history_state, P.history_state] at states
            exact different (P.tree' (P.faithful matching reached moved states)).symm
          · rfl

/-- The final histories have the same law. -/
theorem terminal_law (certificate' : E.WellFoundedHistories)
    (agrees : (P.shared certificate).Agrees profile profile') (h : F.History) :
    (N.runBehavioralTerminalFrom certificate profile' h).map P.history =
      M.runBehavioralTerminalFrom certificate' profile (P.history h) := by
  induction h using certificate.induction with
  | _ h ih =>
      by_cases stopped : F.terminal h.state
      · have done : N.runBehavioralTerminalFrom certificate profile' h = PMF.pure h :=
          F.randomizedBackwardLaw_of_terminal stopped
        have done' : M.runBehavioralTerminalFrom certificate' profile (P.history h) =
            PMF.pure (P.history h) :=
          E.randomizedBackwardLaw_of_terminal (P.history_state h ▸ P.terminal h stopped)
        rw [done, done', PMF.pure_map]
      · rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom certificate profile' 1 h,
          PMF.map_bind]
        have later : (N.runBehavioralFrom profile' 1 h).bind (fun next =>
            (N.runBehavioralTerminalFrom certificate profile' next).map P.history) =
              ((N.runBehavioralFrom profile' 1 h).map P.history).bind
                (M.runBehavioralTerminalFrom certificate' profile) := by
          rw [PMF.bind_map]
          refine bind_congr_on_support _ fun next reached => ih next ?_
          obtain ⟨joint, moved⟩ := run_support stopped reached
          exact ⟨joint.1, joint.2, moved⟩
        rw [later]
        rcases P.cases h stopped with pauses | matching
        · obtain ⟨target, same, certain⟩ :=
            run_pause (N := N) (profile' := profile') pauses stopped
          have still : (N.runBehavioralFrom profile' 1 h).map P.history =
              PMF.pure (P.history h) := by
            refine pmf_map_injective P.tree ?_
            rw [PMF.map_comp, PMF.pure_map]
            have mapped := congrArg (PMF.map R.read) certain
            rw [PMF.map_comp, PMF.pure_map, same, ← P.history_state h] at mapped
            exact (congrArg (PMF.map · _) (funext P.history_state)).trans mapped
          rw [still, PMF.pure_bind]
        · rw [P.run_one agrees matching stopped,
            ← M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom]

/-! ## Sequential equilibria -/

variable {payoff : ι → E.History → ℝ} {payoff' : κ → F.History → ℝ}

/-- If the payoffs agree at the end, the shared decisions have the same reach
weights and values. -/
theorem samePlay (certificate' : E.WellFoundedHistories)
    (pays : ∀ i h k, F.terminal h.state → k.state = R.read h.state →
      payoff' (R.seat i) h = payoff i k) :
    (P.shared certificate).SamePlay certificate' certificate payoff payoff' where
  reach {profile profile'} agrees i own k := by
    obtain ⟨h, rfl⟩ := (P.member_bijective certificate i own).surjective k
    refine (P.reach agrees h.1.trace).trans ?_
    exact congrArg (fun other => N.historyReachWeight profile' other.1)
      (Equiv.ofBijective_symm_apply_apply _ (P.member_bijective certificate i own) h).symm
  value {profile profile'} agrees i own k := by
    obtain ⟨h, rfl⟩ := (P.member_bijective certificate i own).surjective k
    have back : ((P.shared certificate).history i own (P.member certificate i own h)) = h :=
      Equiv.ofBijective_symm_apply_apply _ (P.member_bijective certificate i own) h
    rw [back]
    refine (congrArg (expect · _) (P.terminal_law certificate' agrees h.1).symm).trans ?_
    rw [expect_map]
    exact expect_congr_on_support fun final reached => (pays i final _
      (N.runBehavioralTerminalFrom_support_terminal certificate profile' h.1 final reached)
      (P.history_state final)).symm

/-- The two games have the same law of final states. -/
theorem outcome_law (certificate' : E.WellFoundedHistories)
    (agrees : (P.shared certificate).Agrees profile profile') :
    (N.runBehavioralTerminalFrom certificate profile' F.initHistory).map
        (fun h => R.read h.state) =
      (M.runBehavioralTerminalFrom certificate' profile E.initHistory).map History.state := by
  have certain : M.runBehavioralFrom profile R.origin.trace.length E.initHistory =
      PMF.pure R.origin :=
    pmf_eq_pure_of_support_subset_singleton _ _
      ((PMF.apply_eq_one_iff _ _).mp (P.origin_certain profile)).le
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom certificate' profile
    R.origin.trace.length, certain, PMF.pure_bind, ← P.history_init,
    ← P.terminal_law certificate' agrees, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun h => (P.history_state h).symm)

/-- **Forced moves do not change what can happen in sequential equilibrium.** -/
theorem results_eq [DecidableEq ι] [DecidableEq κ] [Countable κ] [Finite E.History]
    [Finite F.History] [∀ j (place : N.InformationSite j), Finite (N.Choice j place.1)]
    [Nonempty ((i : ι) → M.BehavioralPolicy i)] [Nonempty ((j : κ) → N.BehavioralPolicy j)]
    (certificate : F.WellFoundedHistories) (certificate' : E.WellFoundedHistories)
    (recalls : M.DecisionRecall) (recalls' : N.DecisionRecall)
    (pays : ∀ i h k, F.terminal h.state → k.state = R.read h.state →
      payoff' (R.seat i) h = payoff i k) :
    {law | ∃ assessment : N.BehavioralAssessment, assessment.IsSequentialEquilibrium
        recalls'.decisionInformationAntichain certificate payoff' ∧
          (N.runBehavioralTerminalFrom certificate assessment.strategy F.initHistory).map
            (fun h => R.read h.state) = law} =
      {law | ∃ assessment : M.BehavioralAssessment, assessment.IsSequentialEquilibrium
        recalls.decisionInformationAntichain certificate' payoff ∧
          (M.runBehavioralTerminalFrom certificate' assessment.strategy E.initHistory).map
            History.state = law} := by
  have same := P.samePlay (certificate := certificate) certificate' pays
  ext law
  constructor
  · rintro ⟨assessment', equilibrium, rfl⟩
    obtain ⟨assessment, equilibrium', carries⟩ :=
      SharedDecisions.exists_left same recalls recalls' (Classical.arbitrary _) equilibrium
    exact ⟨assessment, equilibrium', (P.outcome_law certificate' carries.1).symm⟩
  · rintro ⟨assessment, equilibrium, rfl⟩
    obtain ⟨assessment', equilibrium', carries⟩ :=
      SharedDecisions.exists_right same recalls recalls' (Classical.arbitrary _) equilibrium
    exact ⟨assessment', equilibrium', P.outcome_law certificate' carries.1⟩

end Pads

end Reading

end GameTheory.Protocol.InformationModel
