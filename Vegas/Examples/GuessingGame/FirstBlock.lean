module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.GuessingGame.Runs

@[expose] public section

/-! # Alice's first packet does not depend on Bob's bit

Alice has its first turn before Bob has done anything, so what Alice has committed to after the
first block has the same law for both bits (`Vegas.Examples.GuessingGame.first_bound`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks}

theorem legal_begin (bit : Bool) : Legal risk ⟨22, none, begin_ leaks bit⟩ :=
  (menu leaks).trace_initial (initial leaks) horizon (scheduler risk leaks) _ (by
    rw [initial_eq]
    exact (PMF.mem_support_map_iff ..).mpr
      ⟨bit, by rw [PMF.mem_support_iff, uniformLaw_apply]; simp, rfl⟩)

/-- Alice does not see Bob's bit. -/
theorem opened_view : (opened true).playerView alice = (opened false).playerView alice := by
  have only (input : graph.InputId) : input = bitInput := Subsingleton.elim (α := Fin 1) _ _
  have mine : graph.playerObserve alice (opened true).config =
      graph.playerObserve alice (opened false).config := by
    refine EventPlayerObservation.ext rfl (graph.playerStore_congr alice _ _
      fun field visible => ?_) rfl rfl
    rcases field with input | event
    · obtain rfl := only input
      exact absurd visible (by decide)
    · rfl
  have everybody : graph.publicObserve (opened true).config =
      graph.publicObserve (opened false).config := by
    refine EventPublicObservation.ext rfl (graph.publicStore_congr _ _ fun field visible => ?_) rfl
    rcases field with input | event
    · obtain rfl := only input
      exact absurd visible (by decide)
    · rfl
  have contract : (opened true).publicView = (opened false).publicView :=
    congrArg (fun observation => PublicView.mk observation (opened true).accepted 0
      (opened true).activatedAt) everybody
  have candidates : (fun slot => (opened true).candidates.lookup (alice, slot)) =
      fun slot => (opened false).candidates.lookup (alice, slot) := by
    funext slot
    cases slot with
    | initial input =>
        obtain rfl := only input
        rfl
    | prepared serial => rfl
  change EventGraphRuntime.PlayerView.mk _ _ _ _ = EventGraphRuntime.PlayerView.mk _ _ _ _
  rw [contract, mine, candidates]

/-- Alice at its first turn, after it has seen some of the waiting packets. -/
def asked (leaks : Leaks) (bit : Bool) (selected : Finset (MessageId Player)) :
    (app leaks).Execution :=
  { begin_ leaks bit with
    network := (begin_ leaks bit).network.learn alice selected
    environmentRecall := [⟨(begin_ leaks bit).observeEnvironment (app leaks), .activate alice⟩] }

theorem asked_alike (selected : Finset (MessageId Player)) :
    (asked leaks true selected).observe (app leaks) alice =
      (asked leaks false selected).observe (app leaks) alice :=
  let view (own : (app leaks).LocalObservation) : (app leaks).PlayerView :=
    ⟨((asked leaks true selected).observe (app leaks) alice).messages, own, []⟩
  congrArg view opened_view

/-- The packets that Alice sees at its first turn. -/
def firstSight (leaks : Leaks) : PMF (Finset (MessageId Player)) :=
  leaks alice ((begin_ leaks true).observationContext (app leaks))

/-- The first round consists of Alice's first turn. -/
theorem first_round (players : Player → (app leaks).Policy) (bit : Bool) (count : ℕ) :
    run risk players (count + 1) (begin_ leaks bit) = (firstSight leaks).bind fun selected =>
      (players alice [] ((asked leaks bit selected).observe (app leaks) alice)).bind fun action =>
        run risk players count ((asked leaks bit selected).respond (app leaks) alice action) := by
  have same : firstSight leaks = leaks alice ((begin_ leaks bit).observationContext (app leaks)) :=
    by cases bit <;> rfl
  change (((PMF.pure _).bind _).bind _) = _
  rw [PMF.pure_bind, same]
  change ((((leaks alice _).map _).map _).bind _).bind _ = _
  rw [PMF.map_comp, PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun selected => ?_)
  exact PMF.bind_map ..

theorem asked_onSchedule (bit : Bool) (selected : Finset (MessageId Player))
    (seen : selected ∈ (firstSight leaks).support) :
    OnSchedule ⟨21, some alice, asked leaks bit selected⟩ := by
  have same : firstSight leaks = leaks alice ((begin_ leaks bit).observationContext (app leaks)) :=
    by cases bit <;> rfl
  refine (onSchedule (risk := ⟨0, by simp⟩)).environment 21 (begin_ leaks bit) _ (.activate alice)
    (onSchedule_begin bit) ((PMF.mem_support_pure_iff _ _).mpr rfl) ?_
  refine (PMF.mem_support_map_iff ..).mpr ⟨_, (PMF.mem_support_map_iff ..).mpr
    ⟨selected, by rw [same] at seen; exact seen, rfl⟩, rfl⟩

/-- **What Alice has committed to in the first block does not depend on Bob's bit.** -/
theorem first_bound (players : Player → (app leaks).Policy) :
    (run risk players 2 (begin_ leaks true)).map (bound · alice) =
      (run risk players 2 (begin_ leaks false)).map (bound · alice) := by
  have each (bit : Bool) (selected : Finset (MessageId Player))
      (seen : selected ∈ (firstSight leaks).support) (action : (app leaks).Action) :
      (run risk players 1 ((asked leaks bit selected).respond (app leaks) alice action)).map
        (bound · alice) = PMF.pure (result (settled (asked leaks bit selected) alice action).config
          (commit alice)) := by
    refine pmf_eq_pure_of_support_subset_singleton _ _ ?_
    intro value member
    obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp member
    have valid := asked_onSchedule bit selected seen
    obtain ⟨_, _, settled_, same⟩ := settles (count := 0) valid
      (.inl (by rw [valid.place]; rfl)) action reached
    cases (PMF.mem_support_pure_iff _ _).mp same
    exact congrArg (fun state : EventGraphRuntime.State graph =>
      result state.config (commit alice)) settled_
  rw [first_round, first_round, PMF.map_bind, PMF.map_bind]
  refine bind_congr_on_support _ fun selected seen => ?_
  rw [PMF.map_bind, PMF.map_bind, asked_alike]
  refine congrArg _ (funext fun action => ?_)
  rw [each true selected seen, each false selected seen]
  exact congrArg PMF.pure (view_facts (settled_congr (asked_onSchedule false selected seen).books
    (asked_onSchedule true selected seen).books rfl (asked_alike selected) action)).1

end Vegas.Examples.GuessingGame
