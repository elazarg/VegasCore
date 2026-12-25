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

private theorem Laws.step_placed (laws : D.Laws) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) (running : ¬ E.terminal h.state) {later : E.History}
    (member : later ∈ (N.runBehavioralFrom profile 1 h).support) :
    ∃ y r, D.place later = some (y, r) ∧ D.late r = none := by
  have reached : D.place later ∈ ((N.runBehavioralFrom profile 1 h).map D.place).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, rfl⟩
  rw [laws.step plays placed running, PMF.mem_support_bind_iff] at reached
  obtain ⟨p, chosen, arrived⟩ := reached
  have possible := possible_of_mem placed running chosen
  cases found : D.place later with
  | none =>
      rw [found] at arrived
      cases p with
      | fails =>
          obtain ⟨_, j, late⟩ := laws.fails possible
          cases punctual.symm.trans late
      | stays next => simp [Passage.arrive] at arrived
      | moves next => simp [Passage.arrive] at arrived
  | some place =>
      rw [found] at arrived
      exact ⟨place.1, place.2, rfl, laws.stays_on_time prompt placed running punctual chosen
        (Passage.leads_of_mem_arrive (fun next same y reached =>
          M.prior_of_mem_runBehavioralFrom_one program (laws.going (same ▸ possible)) reached)
          arrived)⟩

/-- **Punctual play stays regular**: everything that it reaches stands at a history of the
program, and nothing there is late. -/
theorem Laws.placed_of_mem (laws : D.Laws) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {n : ℕ} {later : E.History}
    (member : later ∈ (N.runBehavioralFrom profile n h).support) :
    ∃ y r, D.place later = some (y, r) ∧ D.late r = none := by
  induction n generalizing later with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp member
      exact ⟨x, d, placed, punctual⟩
  | succ n ih =>
      rw [N.runBehavioralFrom_add, PMF.mem_support_bind_iff] at member
      obtain ⟨before, reached, member⟩ := member
      obtain ⟨y, r, here, onTime⟩ := ih reached
      by_cases over : E.terminal before.state
      · rw [N.runBehavioralFrom_of_terminal _ _ over, PMF.mem_support_pure_iff] at member
        exact member ▸ ⟨y, r, here, onTime⟩
      · exact laws.step_placed plays prompt here onTime over member

/-- **Punctual play ends where the program ends.** -/
theorem Laws.terminal_law [Finite E.History] (laws : D.Laws) (ends : T.WellFoundedHistories)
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
      let onward : Option (T.History × D.Record) → PMF (Option T.History) := fun place =>
        place.elim (PMF.pure none) fun p => (M.runBehavioralTerminalFrom ends program p.1).map some
      have step := laws.step plays placed over
      calc _ = (N.runBehavioralFrom profile 1 h).bind (onward ∘ D.place) := by
            rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends' _ 1 h, PMF.map_bind]
            refine bind_congr_on_support _ fun later member => ?_
            obtain ⟨later', prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile over member
            obtain ⟨y, r, found, onTime⟩ :=
              laws.step_placed plays prompt placed punctual over member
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
                obtain ⟨_, _, late⟩ := laws.fails (possible_of_mem placed over member)
                cases punctual.symm.trans late
            | stays next => exact PMF.pure_bind _ _
            | moves next =>
                refine (PMF.bind_map _ _ _).trans ?_
                rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends _ 1 x, PMF.map_bind]
                rfl

/-- Punctual play ends in regular histories. -/
theorem Laws.terminal_placed [Finite E.History] (laws : D.Laws) (ends' : E.WellFoundedHistories)
    {profile : (i : ι) → N.BehavioralPolicy i} {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF D.Way} (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {final : E.History}
    (member : final ∈ (N.runBehavioralTerminalFrom ends' profile h).support) :
    ∃ y r, D.place final = some (y, r) := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  rw [N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends' bounded] at member
  obtain ⟨y, r, here, _⟩ := laws.placed_of_mem plays prompt placed punctual member
  exact ⟨y, r, here⟩

/-- **What is read at the end of punctual play has the program's law**, if it can be read
from the history of the program. -/
theorem Laws.terminal_map [Finite E.History] (laws : D.Laws) (ends : T.WellFoundedHistories)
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
  obtain ⟨y, r, here⟩ := laws.terminal_placed ends' plays prompt placed punctual member
  rw [Function.comp_apply, Function.comp_apply, here, agree here
    (N.runBehavioralTerminalFrom_support_terminal ends' profile h final member)]
  rfl

end GameTheory.Protocol.InformationModel.Delivery
