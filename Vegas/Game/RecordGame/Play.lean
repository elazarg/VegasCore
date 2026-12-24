module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Protocol
public import GameTheoryExtensions.Analysis.Protocol.ReachBounds

@[expose] public section

/-! # Play of a record game by a table

A table that plays like a profile at every information set gives the same final
laws, and its reach weights are the reach probabilities of the profile.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable {G : RecordGame}

variable (G) in
/-- A behavioral profile. -/
abbrev Profiles := (who : G.Player) → G.model.BehavioralPolicy who

/-- The table plays like the profile at every information set. -/
def Agrees (profile : G.Profiles) (table : G.Table) : Prop :=
  ∀ (who : G.Player) (site : G.model.InformationSite who),
    (profile who site.1).map act = table site.1.1 site.1.2

variable (G) in
/-- One step of play from a state. -/
def kernel (table : G.Table) (state : G.State) : PMF G.State :=
  if G.Leaf state.1 then PMF.pure state else
    (table state.1 (state.2 (G.mover state.1))).bind fun action =>
      (G.move state.1 (state.2 (G.mover state.1)) action).map (G.next state)

theorem expect_kernel (table : G.Table) (f : G.State → ℝ) (state : G.State) :
    expect (G.kernel table state) f = G.flow table f state := by
  rw [kernel, flow]
  split_ifs
  · exact expect_pure _ _
  · rw [expect_bind_of_finite]
    simp only [expect_map]
    rfl

theorem run_map_state {profile : G.Profiles} {table : G.Table} (agrees : Agrees profile table)
    (fuel : ℕ) (history : G.arena.History) :
    (G.model.runBehavioralFrom profile fuel history).map ExecutionProtocol.History.state =
      (fun law => law.bind (G.kernel table))^[fuel] (PMF.pure history.state) := by
  refine ExecutionProtocol.runRandomizedFor_map_state (G.model.randomizedChooser profile)
    (G.kernel table) (fun state stopped => ite_eq_left stopped) ?_ fuel history
  intro history running
  have alone (who : G.Player) (acts : G.arena.active history.state who) :
      who = G.mover history.state.1 := acts.2.symm
  change (G.model.behavioralJoint profile history.trace running).bind _ = _
  rw [G.model.behavioralJoint_eq_map_of_at_most_one_active profile history.trace running
    (G.mover history.state.1) alone, PMF.bind_map, kernel,
    ite_eq_right (show ¬ G.Leaf history.state.1 from running)]
  have played := agrees (G.mover history.state.1) (siteAt ⟨history, rfl⟩ running)
  change PMF.map act (profile (G.mover history.state.1) (G.view _ history.state)) =
    table history.state.1 (history.state.2 (G.mover history.state.1)) at played
  rw [← played, PMF.bind_map]
  have seen : G.model.infoOf (G.mover history.state.1) history.trace =
      G.view (G.mover history.state.1) history.state := G.infoOf_eq _ history.trace
  calc _ = (profile (G.mover history.state.1)
        (G.model.infoOf (G.mover history.state.1) history.trace)).bind fun choice =>
          (G.move history.state.1 (history.state.2 (G.mover history.state.1))
            (choice.1.getD default)).map (G.next history.state) := by
        congr 1
        funext choice
        change (G.move history.state.1 (history.state.2 (G.mover history.state.1))
          ((G.arena.singletonJoint (G.mover history.state.1) choice.1
            (G.mover history.state.1)).getD default)).map _ = _
        rw [ExecutionProtocol.singletonJoint_self]
    _ = _ := by
        rw [seen]
        rfl

theorem expect_iterate (table : G.Table) (f : G.State → ℝ) (fuel : ℕ) (law : PMF G.State) :
    expect ((fun law => law.bind (G.kernel table))^[fuel] law) f =
      expect law ((G.flow table)^[fuel] f) := by
  induction fuel generalizing law with
  | zero => rfl
  | succ fuel ih =>
      rw [Function.iterate_succ_apply, ih, expect_bind_of_finite, Function.iterate_succ_apply']
      simp only [expect_kernel]

/-- The expected final value of play is the value computed on the tree. -/
theorem expect_terminal {profile : G.Profiles} {table : G.Table} (agrees : Agrees profile table)
    (f : G.State → ℝ) (history : G.arena.History) :
    expect (G.model.runBehavioralTerminalFrom G.terminates profile history)
      (fun final => f final.state) = G.value table f history.state := by
  rw [G.model.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _ G.bounded]
  have moved := expect_map ExecutionProtocol.History.state
    (G.model.runBehavioralFrom profile G.bound history) f
  rw [run_map_state agrees, expect_iterate, expect_pure] at moved
  exact moved.symm

variable (G) in
/-- The law of the final state. -/
def outcome (profile : G.Profiles) : PMF G.State :=
  (G.model.runBehavioralTerminalFrom G.terminates profile G.arena.initHistory).map
    ExecutionProtocol.History.state

theorem expect_outcome {profile : G.Profiles} {table : G.Table} (agrees : Agrees profile table)
    (f : G.State → ℝ) :
    expect (G.outcome profile) f = G.value table f (G.root, G.start) := by
  rw [outcome, expect_map]
  exact expect_terminal agrees f G.arena.initHistory

/-- The final law is determined by its expectations. -/
theorem law_ext {α : Type*} [Finite α] {first second : PMF α}
    (same : ∀ f : α → ℝ, expect first f = expect second f) : first = second := by
  classical
  ext value
  have := same fun other => if value = other then 1 else 0
  rw [expect_ite_eq, expect_ite_eq, mul_one, mul_one] at this
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp this

/-! ## Reach probabilities -/

variable (G) in
/-- The product of the players' weights at a state. -/
def path (table : G.Table) (state : G.State) : ℝ :=
  ∏ who, G.weight table who state.1 (state.2 who)

theorem path_root (table : G.Table) : G.path table (G.root, G.start) = 1 := by
  simp [path, weight_root]

/-- A move changes only the mover's weight. -/
theorem path_next {table : G.Table} (legal : G.Legal table) {state : G.State}
    (running : ¬ G.Leaf state.1)
    (holds : state.2 (G.mover state.1) ∈ G.held state.1 (G.mover state.1)) {action : G.Action}
    (offered : action ∈ G.menu state.1 (state.2 (G.mover state.1))) {child : G.Node × G.Record}
    (reached : child ∈ (G.move state.1 (state.2 (G.mover state.1)) action).support) :
    G.path table (G.next state child) = G.path table state *
      ((table state.1 (state.2 (G.mover state.1)) action).toReal *
        (G.move state.1 (state.2 (G.mover state.1)) action child).toReal) := by
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  simp only [path, next]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (G.mover state.1)),
    ← Finset.mul_prod_erase Finset.univ (fun who => G.weight table who state.1 (state.2 who))
      (Finset.mem_univ (G.mover state.1)), Function.update_self,
    weight_child legal running holds offered reached]
  have others : ∏ who ∈ Finset.univ.erase (G.mover state.1),
      G.weight table who child.1 (Function.update state.2 (G.mover state.1) child.2 who) =
        ∏ who ∈ Finset.univ.erase (G.mover state.1), G.weight table who state.1 (state.2 who) := by
    refine Finset.prod_congr rfl fun who member => ?_
    have different := Finset.ne_of_mem_erase member
    rw [Function.update_of_ne different, weight_other table entered (parent ▸ different.symm),
      parent]
  rw [others]
  ring

theorem kernel_next {table : G.Table} (legal : G.Legal table) {state : G.State}
    (running : ¬ G.Leaf state.1)
    (holds : state.2 (G.mover state.1) ∈ G.held state.1 (G.mover state.1)) {action : G.Action}
    (offered : action ∈ G.menu state.1 (state.2 (G.mover state.1))) {child : G.Node × G.Record}
    (reached : child ∈ (G.move state.1 (state.2 (G.mover state.1)) action).support) :
    (G.kernel table state (G.next state child)).toReal =
      (table state.1 (state.2 (G.mover state.1)) action).toReal *
        (G.move state.1 (state.2 (G.mover state.1)) action child).toReal := by
  have indicator := expect_ite_eq (G.kernel table state) (G.next state child) 1
  rw [mul_one, expect_kernel, flow, ite_eq_right running] at indicator
  rw [← indicator, expect_eq_sum, Finset.sum_eq_single action]
  · congr 1
    rw [← mul_one (G.move _ _ _ child).toReal, ← expect_ite_eq]
    refine expect_congr_on_support fun other possible => ?_
    by_cases same : child = other
    · subst same
      simp
    · rw [ite_eq_right same, ite_eq_right]
      exact fun equal => same
        (next_injective running running holds holds offered offered reached possible equal).2.1
  · intro other _ different
    by_cases chosen : other ∈ (table state.1 (state.2 (G.mover state.1))).support
    · refine mul_eq_zero_of_right _ ?_
      refine (expect_congr_on_support fun value possible => ite_eq_right fun equal => ?_).trans
        (expect_constant (G.move state.1 (state.2 (G.mover state.1)) other) 0)
      exact different (next_injective running running holds holds offered (legal _ _ _ chosen)
        reached possible equal).2.2.symm
    · rw [(PMF.apply_eq_zero_iff _ _).mpr chosen, ENNReal.toReal_zero, zero_mul]
  · exact fun absent => absurd (Finset.mem_univ _) absent

theorem reachWeight {profile : G.Profiles} {table : G.Table} (agrees : Agrees profile table)
    (legal : G.Legal table) : ∀ {state : G.State} (trace : G.arena.Trace state),
      (G.model.historyReachWeight profile ⟨state, trace⟩).toReal = G.path table state
  | _, .start => by
      have one := G.model.historyReachWeight_initHistory profile
      change G.model.historyReachWeight profile ⟨_, .start⟩ = 1 at one
      rw [one, ENNReal.toReal_one]
      exact (path_root table).symm
  | target, .extend (source := source) prior joint rules reached => by
      have earlier := reachWeight agrees legal prior
      obtain ⟨action, child, offered, support, rfl, -⟩ := exists_move rules reached
      have positive : 0 < (⟨_, prior.extend joint rules reached⟩ :
          G.arena.History).trace.length := Nat.succ_pos _
      rw [G.model.historyReachWeight_eq_prior_mul profile _ positive, ENNReal.toReal_mul]
      change (G.model.historyReachWeight profile ⟨source, prior⟩).toReal *
        (G.model.runBehavioralFrom profile 1 ⟨source, prior⟩ _).toReal = _
      rw [earlier, ← pmf_map_apply_of_injective _ G.state_injective, run_map_state agrees,
        Function.iterate_one, PMF.pure_bind]
      change G.path table source * (G.kernel table source (G.next source child)).toReal = _
      rw [kernel_next legal rules.1 (trace_held prior _) offered support,
        path_next legal rules.1 (trace_held prior _) offered support]

/-! ## Reached states have positive weights -/

theorem Reached.path_pos {table : G.Table} (full : G.Full table) {state : G.State}
    (reached : G.Reached state) : 0 < G.path table state := by
  obtain ⟨⟨state, trace⟩, rfl⟩ := reached
  induction trace with
  | start => exact (path_root table).symm ▸ zero_lt_one
  | extend prior joint rules reached ih =>
      obtain ⟨action, child, offered, support, rfl, -⟩ := exists_move rules reached
      rw [path_next full.legal rules.1 (trace_held prior _) offered support]
      refine mul_pos ih (mul_pos ?_ ?_)
      · exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ((full _ _ _).mpr offered))
          (PMF.apply_ne_top _ _)
      · exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp support) (PMF.apply_ne_top _ _)

/-- Records with positive weights can be combined freely. -/
theorem reached_of_weights {table : G.Table} (legal : G.Legal table) (node : G.Node) :
    ∀ records : G.Player → G.Record, (∀ who, 0 < G.weight table who node (records who)) →
      G.Reached (node, records) := by
  refine parent_induction G (motive := fun node => ∀ records : G.Player → G.Record,
    (∀ who, 0 < G.weight table who node (records who)) → G.Reached (node, records))
    (fun records positive => ?_) (fun node entered ih records positive => ?_) node
  · have started : records = G.start := by
      funext who
      by_contra different
      have := positive who
      rw [weight_root, ite_eq_right different] at this
      exact lt_irrefl _ this
    exact started ▸ G.reached_root
  · obtain ⟨prior, action, earlier, chosen, support⟩ := exists_prior entered
      (positive (G.mover (G.parent node)))
    have running : ¬ G.Leaf (G.parent node) := running_iff.mpr ⟨node, entered, rfl⟩
    have before := ih (Function.update records (G.mover (G.parent node)) prior) fun who => by
      by_cases acts : who = G.mover (G.parent node)
      · subst acts
        rwa [Function.update_self]
      · rw [Function.update_of_ne acts, ← weight_other table entered (Ne.symm acts)]
        exact positive who
    have after := before.step running (action := action)
      (child := (node, records (G.mover (G.parent node))))
      (by simpa using legal _ _ _ chosen) (by simpa using support)
    simpa [next] using after

theorem reached_iff {table : G.Table} (full : G.Full table) (state : G.State) :
    G.Reached state ↔ ∀ who, 0 < G.weight table who state.1 (state.2 who) := by
  refine ⟨fun reached who => ?_, reached_of_weights full.legal state.1 state.2⟩
  refine lt_of_le_of_ne (weight_nonneg _ _ _ _) fun zero => ?_
  exact (reached.path_pos full).ne' (Finset.prod_eq_zero (Finset.mem_univ who) zero.symm)

variable (G) in
/-- The mover can hold this record at this node. -/
def Met (table : G.Table) (node : G.Node) (record : G.Record) : Prop :=
  0 < G.weight table (G.mover node) node record ∧ ∀ who, 0 < G.mass table who node

theorem exists_weight {table : G.Table} {who : G.Player} {node : G.Node}
    (positive : 0 < G.mass table who node) : ∃ record, 0 < G.weight table who node record := by
  obtain ⟨record, _, term⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ : G.Record => (0 : ℝ)) (by simpa [mass] using positive)
  exact ⟨record, term⟩

theorem Met.site {table : G.Table} (legal : G.Legal table) {node : G.Node} {record : G.Record}
    (met : G.Met table node record) (running : ¬ G.Leaf node) :
    ∃ site : G.model.InformationSite (G.mover node), site.1 = (node, record) := by
  choose others positive using fun who => exists_weight (met.2 who)
  have reached := reached_of_weights legal node
    (Function.update others (G.mover node) record) fun who => by
      by_cases acts : who = G.mover node
      · subst acts
        rw [Function.update_self]
        exact met.1
      · rw [Function.update_of_ne acts]
        exact positive who
  exact ⟨siteAt reached running, by simp [siteAt, view]⟩

theorem met_of_site {table : G.Table} (full : G.Full table) {who : G.Player}
    (site : G.model.InformationSite who) : G.Met table site.1.1 site.1.2 := by
  obtain ⟨_, acts⟩ := site_acts site
  obtain ⟨history, _⟩ := site.2
  have positive := (reached_iff full history.1.state).mp ⟨history.1, rfl⟩
  have node : history.1.state.1 = site.1.1 := congrArg Prod.fst (view_of_member history)
  have record : history.1.state.2 who = site.1.2 := congrArg Prod.snd (view_of_member history)
  rw [node] at positive
  refine ⟨?_, fun other => (positive other).trans_le (weight_le_mass _ _ _ _)⟩
  rw [acts, ← record]
  exact positive who

end RecordGame

end Vegas
