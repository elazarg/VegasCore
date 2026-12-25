module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Values

@[expose] public section

/-! # The results of a delivered game

If nothing is late, and the players send at their first opportunity, then play ends
where the program ends, with the same probabilities
(`GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_law`). So everything that can
be read from the final history of the program has the same law
(`GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_map`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}
  [Finite E.History]

/-- **Punctual play ends where the program ends.** -/
theorem Laws.terminal_law (laws : D.Laws) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) :
    (N.runBehavioralTerminalFrom ends' profile h).map (fun final => (D.place final).map Prod.fst) =
      (M.runBehavioralTerminalFrom ends program x).map some := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  suffices claim : ∀ n (h : E.History) x d, bound ≤ h.trace.length + n →
      D.place h = some (x, d) → D.late d = none →
      (N.runBehavioralTerminalFrom ends' profile h).map
          (fun final => (D.place final).map Prod.fst) =
        (M.runBehavioralTerminalFrom ends program x).map some from
    claim bound h x d (Nat.le_add_left _ _) placed punctual
  intro n
  induction n with
  | zero =>
      intro h x d long placed _
      have over := bounded _ h.trace long
      rw [show N.runBehavioralTerminalFrom ends' profile h = PMF.pure h from
          E.randomizedBackwardLaw_of_terminal over,
        show M.runBehavioralTerminalFrom ends program x = PMF.pure x from
          T.randomizedBackwardLaw_of_terminal (laws.finished placed over).1,
        PMF.pure_map, PMF.pure_map, placed]
      rfl
  | succ n ih =>
      intro h x d long placed punctual
      by_cases over : E.terminal h.state
      · rw [show N.runBehavioralTerminalFrom ends' profile h = PMF.pure h from
            E.randomizedBackwardLaw_of_terminal over,
          show M.runBehavioralTerminalFrom ends program x = PMF.pure x from
            T.randomizedBackwardLaw_of_terminal (laws.finished placed over).1,
          PMF.pure_map, PMF.pure_map, placed]
        rfl
      have place_later {p : Passage T D.Record} (member : p ∈ (D.moves lottery d).support)
          {place : Option (T.History × D.Record)}
          (arrived : place ∈ (p.arrive x (M.runBehavioralFrom program 1 x)).support) :
          ∃ y r, place = some (y, r) ∧ D.late r = none := by
        have possible := possible_of_mem placed over member
        rcases place with _ | ⟨y, r⟩
        · cases p with
          | fails =>
              obtain ⟨_, j, late⟩ := laws.fails possible
              simp [punctual] at late
          | stays next => simp [Passage.arrive] at arrived
          | moves next => simp [Passage.arrive] at arrived
        · exact ⟨y, r, rfl, laws.stays_on_time prompt placed over punctual member
            (Passage.leads_of_mem_arrive (fun next same y reached =>
              M.prior_of_mem_runBehavioralFrom_one program (laws.going (same ▸ possible)) reached)
              arrived)⟩
      let onward : Option (T.History × D.Record) → PMF (Option T.History) := fun place =>
        place.elim (PMF.pure none) fun p => (M.runBehavioralTerminalFrom ends program p.1).map some
      have step := laws.step plays placed over
      calc _ = (N.runBehavioralFrom profile 1 h).bind (onward ∘ D.place) := by
            rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends' _ 1 h, PMF.map_bind]
            refine bind_congr_on_support _ fun later member => ?_
            obtain ⟨later', prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile over member
            have reached : D.place later ∈
                ((N.runBehavioralFrom profile 1 h).map D.place).support :=
              (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, rfl⟩
            rw [step, PMF.mem_support_bind_iff] at reached
            obtain ⟨p, possible, arrived⟩ := reached
            obtain ⟨y, r, found, onTime⟩ := place_later possible arrived
            have lengths := History.trace_length_of_prior later' prior
            rw [ih later y r (by omega) found onTime, Function.comp_apply, found]
            rfl
        _ = ((N.runBehavioralFrom profile 1 h).map D.place).bind onward :=
            (PMF.bind_map _ _ _).symm
        _ = _ := by
            rw [step, PMF.bind_bind]
            refine (bind_congr_on_support _ fun p member => ?_).trans (PMF.bind_const _ _)
            cases p with
            | fails =>
                obtain ⟨_, _, impossible, _⟩ := place_later member
                  ((PMF.mem_support_pure_iff _ _).mpr rfl)
                cases impossible
            | stays next => exact PMF.pure_bind _ _
            | moves next =>
                refine (PMF.bind_map _ _ _).trans ?_
                rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends _ 1 x, PMF.map_bind]
                rfl

/-- Punctual play ends in regular histories. -/
theorem Laws.terminal_placed (laws : D.Laws) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {final : E.History}
    (member : final ∈ (N.runBehavioralTerminalFrom ends' profile h).support) :
    ∃ y r, D.place final = some (y, r) := by
  have reached : (D.place final).map Prod.fst ∈
      ((M.runBehavioralTerminalFrom ends program x).map some).support := by
    rw [← laws.terminal_law ends ends' plays prompt placed punctual]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨final, member, rfl⟩
  obtain ⟨y, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  obtain ⟨⟨_, r⟩, here, rfl⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨_, r, here⟩

/-- **What is read at the end of punctual play has the program's law**, if it can be read
from the history of the program. -/
theorem Laws.terminal_map (laws : D.Laws) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {α : Type*} {read : E.History → α} {read' : T.History → α}
    (agree : ∀ {final y r}, D.place final = some (y, r) → E.terminal final.state →
      read final = read' y) :
    (N.runBehavioralTerminalFrom ends' profile h).map read =
      (M.runBehavioralTerminalFrom ends program x).map read' := by
  refine pmf_map_injective (Option.some_injective α) ?_
  have law := congrArg (PMF.map (Option.map read'))
    (laws.terminal_law ends ends' plays prompt placed punctual)
  rw [PMF.map_comp, PMF.map_comp] at law
  rw [PMF.map_comp, PMF.map_comp]
  refine (map_congr_on_support _ fun final member => ?_).trans law
  obtain ⟨y, r, here⟩ := laws.terminal_placed ends ends' plays prompt placed punctual member
  rw [Function.comp_apply, Function.comp_apply, here, agree here
    (N.runBehavioralTerminalFrom_support_terminal ends' profile h final member)]
  rfl

end GameTheory.Protocol.InformationModel.Delivery
