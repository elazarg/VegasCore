module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Preservation

@[expose] public section

/-! # Every history of the program is played

Every decision of the program comes up in the delivered game, at a first opportunity
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_first_turn`). And what a record
allows, happens with it: if a record occurs, then it occurs with each history of the
program that it fits (`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_place`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}

/-- Where a step of regular play can arrive. -/
private theorem Laws.exists_later (laws : D.Laws)
    (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF D.Way) {h : E.History}
    {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (running : ¬ E.terminal h.state) {p : Passage T D.Record}
    (member : p ∈ (D.moves lottery d).support) {place : Option (T.History × D.Record)}
    (arrived : place ∈ (p.arrive x (M.runBehavioralFrom program 1 x)).support) :
    ∃ later, D.place later = place ∧ later.trace.length = h.trace.length + 1 := by
  let profile : (i : ι) → N.BehavioralPolicy i := fun i info => D.carry program lottery i info
  have reached : place ∈ ((N.runBehavioralFrom profile 1 h).map D.place).support := by
    rw [laws.step (lottery := lottery) (program := program) (fun _ _ _ => rfl) placed running]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨p, member, arrived⟩
  obtain ⟨later, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  obtain ⟨moved, prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile running supported
  exact ⟨later, same, History.trace_length_of_prior moved prior⟩

variable {program : (i : ι) → M.BehavioralPolicy i}
  (mixed : ∀ i (site : M.InformationSite i), FullSupport (program i site.1))
include mixed

omit [DecidableEq ι] in
/-- A fully mixed program makes each of its steps. -/
private theorem mem_step {x y : T.History} (moved : y ≠ T.initHistory) (prior : y.prior = x) :
    y ∈ (M.runBehavioralFrom program 1 x).support := by
  refine (PMF.mem_support_iff _ _).mpr fun zero => ?_
  have positive := M.historyReachWeight_pos_of_fullSupport program mixed y
  rw [← reach_mul_step M program moved prior, zero, mul_zero] at positive
  exact positive.false

omit [DecidableEq ι] [E.FiniteMovers] in
/-- Where a passage can lead, a fully mixed program arrives. -/
private theorem mem_arrive_of_leads {x y : T.History} {d : D.Record} {p : Passage T D.Record}
    (leads : p.Leads x y d) :
    some (y, d) ∈ (p.arrive x (M.runBehavioralFrom program 1 x)).support := by
  cases p with
  | fails => exact leads.elim
  | stays next =>
      obtain ⟨rfl, rfl⟩ := leads
      exact (PMF.mem_support_pure_iff _ _).mpr rfl
  | moves next =>
      obtain ⟨moved, prior, rfl⟩ := leads
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, mem_step mixed moved prior, rfl⟩

/-- **A record occurs with every history of the program that it fits.** -/
theorem Laws.exists_place [Finite E.History] [Finite D.Way] [Nonempty D.Way] (laws : D.Laws)
    {h : E.History} {x y : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (fits : D.Fits y d) : ∃ h', D.place h' = some (y, d) := by
  classical
  let _ : Fintype D.Way := Fintype.ofFinite _
  let lottery : D.Key → PMF D.Way := fun _ => uniformLaw D.Way
  suffices claim : ∀ n x d, some (x, d) ∈ (D.chainLaw program lottery n).support →
      D.Fits x d ∧ ∀ y, D.Fits y d → ∃ h, D.place h = some (y, d) from
    (claim _ x d ((PMF.mem_support_iff _ _).mpr
      (laws.chainLaw_ne_zero mixed (fun _ => mem_support_uniformLaw) placed))).2 y fits
  intro n
  induction n with
  | zero =>
      intro x d member
      obtain ⟨start, begins, _, only⟩ := laws.start
      have same := (PMF.mem_support_pure_iff _ _).mp member
      rw [begins] at same
      cases same
      exact ⟨laws.fits begins, fun y fits => ⟨_, only y fits ▸ begins⟩⟩
  | succ n ih =>
      intro x d member
      rw [chainLaw_succ, PMF.mem_support_bind_iff] at member
      obtain ⟨_ | ⟨before, r⟩, earlier, member⟩ := member
      · cases (PMF.mem_support_pure_iff _ _).mp member
      obtain ⟨fitted, reaches⟩ := ih before r earlier
      by_cases running : D.Over r
      · rw [show D.chain program lottery (some (before, r)) = _ from ite_eq_left running] at member
        cases (PMF.mem_support_pure_iff _ _).mp member
        exact ⟨fitted, reaches⟩
      rw [show D.chain program lottery (some (before, r)) = _ from ite_eq_right running] at member
      obtain ⟨p, chosen, arrived⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
      obtain ⟨h, here⟩ := reaches before fitted
      have going : ¬ E.terminal h.state := fun over => running ⟨h, before, here, over⟩
      have possible := possible_of_mem here going chosen
      have leads := Passage.leads_of_mem_arrive (fun next same y reached =>
        M.prior_of_mem_runBehavioralFrom_one program (laws.going (same ▸ possible)) reached)
          arrived
      obtain ⟨_, same, _⟩ := laws.exists_later program lottery here going chosen arrived
      refine ⟨laws.fits same, fun y fits => ?_⟩
      obtain ⟨before', fitting, leads'⟩ := laws.recalls possible leads fits
      obtain ⟨h', here'⟩ := reaches before' fitting
      have going' : ¬ E.terminal h'.state := fun over => running ⟨h', before', here', over⟩
      obtain ⟨later, same, _⟩ := laws.exists_later program lottery here' going' chosen
        (mem_arrive_of_leads mixed leads')
      exact ⟨later, same⟩

/-- **Every decision of the program comes up, at a first opportunity.** -/
theorem Laws.exists_first_turn [Finite E.History] [Nonempty D.Way] (laws : D.Laws)
    (x : T.History) {i : ι} (running : ¬ T.terminal x.state) (active : T.active x.state i) :
    ∃ h d way, D.Acting i h x d ∧ D.prompt (D.keyOf d) = some way := by
  classical
  let lottery : D.Key → PMF D.Way := fun key =>
    PMF.pure ((D.prompt key).getD (Classical.arbitrary D.Way))
  have prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way :=
    fun key way first => by simp only [lottery, first, Option.getD_some]
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  have onward : ∀ n (h : E.History) x d, bound ≤ h.trace.length + n →
      ¬ T.terminal x.state → D.place h = some (x, d) → D.late d = none →
        ∃ h d next, D.place h = some (x, d) ∧ D.late d = none ∧ ¬ E.terminal h.state ∧
          .moves next ∈ (D.moves lottery d).support := by
    intro n
    induction n with
    | zero =>
        intro h x d long running placed _
        exact (running (laws.finished placed (bounded _ h.trace long)).1).elim
    | succ n ih =>
        intro h x d long running placed onTime
        have going : ¬ E.terminal h.state := fun over => running (laws.finished placed over).1
        obtain ⟨p, member⟩ := (D.moves lottery d).support_nonempty
        cases p with
        | fails =>
            obtain ⟨_, _, late⟩ := laws.fails (possible_of_mem placed going member)
            cases onTime.symm.trans late
        | stays next =>
            obtain ⟨later, here, longer⟩ := laws.exists_later program lottery placed going member
              ((PMF.mem_support_pure_iff _ _).mpr rfl)
            exact ih later x _ (by omega) running here
              (laws.stays_on_time prompt placed going onTime member ⟨rfl, rfl⟩)
        | moves next => exact ⟨h, d, next, placed, onTime, going, member⟩
  have reached : ∀ {state} (trace : T.Trace state), ∃ h d, D.place h = some (⟨state, trace⟩, d) ∧
      D.late d = none := by
    intro state trace
    induction trace with
    | start =>
        obtain ⟨d, begins, onTime, _⟩ := laws.start
        exact ⟨_, d, begins, onTime⟩
    | extend prior joint legal realized ih =>
        obtain ⟨h, d, placed, onTime⟩ := ih
        obtain ⟨h, d, next, placed, onTime, going, member⟩ :=
          onward bound h _ d (Nat.le_add_left _ _) legal.1 placed onTime
        have leads : (Passage.moves next).Leads ⟨_, prior⟩
            ⟨_, prior.extend joint legal realized⟩ (next ⟨_, prior.extend joint legal realized⟩) :=
          ⟨fun same => (by cases congrArg (fun x => x.trace.length) same), rfl, rfl⟩
        obtain ⟨later, here, _⟩ := laws.exists_later program lottery placed going member
          (mem_arrive_of_leads mixed leads)
        exact ⟨later, _, here, laws.stays_on_time prompt placed going onTime member leads⟩
  obtain ⟨h, d, placed, onTime⟩ := reached x.trace
  obtain ⟨h, d, next, placed, onTime, going, member⟩ :=
    onward bound h x d (Nat.le_add_left _ _) running placed onTime
  cases turn : D.turn d with
  | none => exact ((laws.chance turn (possible_of_mem placed going member)).2 i active).elim
  | some j =>
      have acts : D.Acting j h x d := ⟨placed, turn⟩
      obtain rfl := laws.alone (laws.acting acts).2.2.2 active
      cases first : D.prompt (D.keyOf d) with
      | none => cases onTime.symm.trans (laws.overdue acts first)
      | some way => exact ⟨h, d, way, acts, first⟩

end GameTheory.Protocol.InformationModel.Delivery
