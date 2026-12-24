module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Passage

@[expose] public section

/-! # Adding a late turn preserves every sequential equilibrium result

Every sequential equilibrium of the game without late actions has a sequential
equilibrium of the game with them that gives the same law over final states
(`Vegas.RecordGame.LateTurn.exists_same_outcome`). The equilibrium may include intentional
failures.

The two equilibria can differ in what the others do after a failure that nobody
expected. Then the larger game forces a belief, and play after the failure has
to be chosen again.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

/-- Best choices of the smaller game, stated for the larger one. -/
def Best (L : G.LateTurn payoff) (early : ℕ → G.Table) (table : G.Table)
    (belief : G.Node → G.Law) (node : G.Node) : Prop :=
  ∀ record, (∀ n, G.Met (early n) node record) → ∀ action ∈ L.timely.menu node record,
    G.score table (belief node) (payoff (G.mover node)) node record action ≤
      expect (table node record) (G.score table (belief node) (payoff (G.mover node)) node record)

/-- The best choice of the first turn in the smaller game. -/
theorem Best.turn {early : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}
    (best : L.Best early table belief L.turn) {record : G.Record}
    (met : ∀ n, G.Met (early n) L.turn record) {action : G.Action}
    (offered : action ∈ G.menu L.turn record) :
    G.score table (belief L.turn) (payoff L.owner) L.turn record action ≤
      expect (table L.turn record)
        (G.score table (belief L.turn) (payoff L.owner) L.turn record) :=
  best record met action (by
    simp only [timely, turn_ne_wait, ite_false]
    exact offered)

/-- After a failure the owner has its exit payoff. -/
theorem owner_exit {table : G.Table} (legal : G.Legal table) {node : G.Node}
    (failed : L.Failed node) (records : G.Player → G.Record) :
    G.value table (payoff L.owner) (node, records) = L.exit (records L.owner) :=
  value_failed legal (fun _ failed stopped records => L.payoff_exit failed stopped records) node
    failed records

namespace Passage

variable {early late : ℕ → G.Table} {table limit : G.Table} {belief belief' : G.Node → G.Law}
  {rates : ℕ → ℝ} (passage : L.Passage early late table limit belief belief' rates)

include passage

/-! ## Reached information sets -/

theorem met_alive {node : G.Node} (alive : ¬ L.Failed node) (other : node ≠ L.wait) (n : ℕ)
    {record : G.Record} (met : G.Met (late n) node record) :
    G.Met (early n) (L.base node) record := by
  have same (who : G.Player) := weight_base (passage.delays n) who node alive fun equal =>
    absurd equal other
  refine ⟨?_, fun who => (same who).mass.mp (met.2 who)⟩
  rw [mover_base_of_alive alive]
  exact ((same _).positive record).mp met.1

theorem met_wait (n : ℕ) {record : G.Record} (met : G.Met (late n) L.wait record) :
    G.Met (early n) L.turn record := by
  have own : 0 < G.weight (early n) L.owner L.turn record := by
    have reached := met.1
    rw [L.mover_wait] at reached
    change 0 < G.weight (late n) L.owner L.wait record at reached
    rw [weight_passed (passage.delays n).legal_late, weight_turn_eq (passage.delays n)] at reached
    exact pos_of_mul_pos_left reached ENNReal.toReal_nonneg
  refine ⟨own, fun who => ?_⟩
  by_cases isOwner : who = L.owner
  · subst isOwner
    exact own.trans_le (weight_le_mass _ _ _ _)
  · have same := weight_base (passage.delays n) who L.wait not_failed_wait fun _ => isOwner
    rw [base_wait] at same
    have positive := same.mass.mp (met.2 who)
    have apart : G.mover (G.parent L.wait) ≠ who := by
      rw [L.parent_wait]
      exact Ne.symm isOwner
    simpa only [mass, weight_other _ L.wait_ne_root apart, L.parent_wait] using positive

theorem met_silent (same : L.SilentSame early late) {node : G.Node}
    (silent : L.place node = .silent) (running : ¬ G.Leaf node) (n : ℕ) {record : G.Record}
    (met : G.Met (late n) node record) : G.Met (early n) node record := by
  have others (who : G.Player) (other : who ≠ L.owner) :=
    weight_silent (passage.delays n) (same n) other node silent
  refine ⟨((others _ (L.owner_out (.inl silent) running)).positive record).mp met.1, fun who => ?_⟩
  by_cases isOwner : who = L.owner
  · subst isOwner
    have turnPositive : 0 < G.mass (early n) L.owner L.turn := by
      have positive := met.2 L.owner
      unfold mass at positive
      rw [weight_after_silence _ node silent] at positive
      obtain ⟨own, reached⟩ := exists_weight (node := L.silence) positive
      by_contra empty
      have zero := le_antisymm (not_lt.mp empty) (mass_nonneg _ _ _)
      obtain ⟨extra, _, small, sum⟩ := weight_silence_late (passage.delays n) own
      have none (prior : G.Record) : G.weight (early n) L.owner L.turn prior = 0 :=
        le_antisymm ((weight_le_mass _ _ _ _).trans_eq zero) (weight_nonneg _ _ _ _)
      rw [zero, mul_zero] at small
      rw [sum, weight_silence_early (passage.delays n)] at reached
      simp only [none, zero_mul, ite_self, Finset.sum_const_zero, zero_add] at reached
      linarith
    obtain ⟨own, reached⟩ := exists_weight turnPositive
    unfold mass
    rw [weight_after_silence _ node silent]
    refine lt_of_lt_of_le ?_ (weight_le_mass _ _ _ (L.quiet own))
    rw [weight_silence_early (passage.delays n)]
    refine Finset.sum_pos' (fun prior _ => ?_) ⟨own, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact mul_nonneg (weight_nonneg _ _ _ _) ENNReal.toReal_nonneg
      · exact le_rfl
    rw [ite_eq_left rfl]
    refine mul_pos reached (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp ?_)
      (PMF.apply_ne_top _ _))
    refine (passage.full n L.turn own L.pass).mpr ?_
    simp only [timely, turn_ne_wait, ite_false]
    exact L.pass_offered own
  · exact (others who isOwner).mass.mp (met.2 who)

/-! ## Best choices away from the two turns -/

theorem optimal_alive {node : G.Node} (alive : ¬ L.Failed node) (running : ¬ G.Leaf node)
    (notTurn : node ≠ L.turn) (notWait : node ≠ L.wait)
    (reason : (∀ records, G.value limit (payoff (G.mover node)) (L.silence, records) =
      G.value table (payoff (G.mover node)) (L.silence, records)) ∨
        (¬ L.Expected table belief ∧ G.mover node ≠ L.owner))
    (best : L.Best early table belief (L.base node)) :
    G.OptimalAt payoff late limit belief' node := by
  intro record met action offered
  have scores {action : G.Action} (offered : action ∈ G.menu node record) :=
    passage.score_alive (fun node late stopped => L.payoff_base late stopped (G.mover _)) alive
      running notWait reason offered fun same => absurd same notTurn
  have better := best record (fun n => passage.met_alive alive notWait n (met n)) action (by
    simp only [timely, base_ne_wait_of_ne notWait, ite_false, menu_base_of_any]
    exact offered)
  rw [mover_base_of_alive alive] at better
  rw [scores offered, passage.settles.elsewhere node alive notTurn notWait]
  refine better.trans_eq (expect_congr_on_support fun other used => ?_)
  have offered := passage.settles.legal _ _ _ used
  rw [menu_base_of_any] at offered
  exact (scores offered).symm

theorem optimal_silent (same : L.SilentSame early late) (expected : L.Expected table belief)
    {node : G.Node} (silent : L.place node = .silent) (running : ¬ G.Leaf node)
    (best : L.Best early table belief node) : G.OptimalAt payoff late limit belief' node := by
  intro record met action offered
  have scores {action : G.Action} (offered : action ∈ G.menu node record) :
      G.score limit (belief' node) (payoff (G.mover node)) node record action =
        G.score table (belief node) (payoff (G.mover node)) node record action := by
    unfold score
    rw [passage.belief_silent same expected silent]
    refine mean_congr fun records _ => expect_congr_on_support fun child reached => ?_
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
    exact value_silent passage.settles.legal passage.settles.legal_limit _
      (passage.limit_silent same) child.1
      ((Failed.child (.inl silent) entered parent).trans silent) _
  have notWait : node ≠ L.wait := fun equal => by simp [equal, L.place_wait] at silent
  have better := best record (fun n => passage.met_silent same silent running n (met n)) action (by
    simp only [timely, notWait, ite_false]
    exact offered)
  rw [scores offered, passage.limit_silent same node silent]
  exact better.trans_eq (expect_congr_on_support fun other used =>
    (scores (passage.settles.legal _ _ _ used)).symm)

/-! ## Best choices at the two turns -/

section Turns

variable {record : G.Record}

theorem turn_total (met : ∀ n, G.Met (early n) L.turn record) (who : G.Player) :
    ∑ value, focus (belief L.turn) L.owner record who value = 1 :=
  focus_total (fun other _ => passage.before.total fun n => (met n).2 other) record who

/-- In the smaller game, passing is worth the exit payoff. -/
theorem score_pass (met : ∀ n, G.Met (early n) L.turn record) :
    G.score table (belief L.turn) (payoff L.owner) L.turn record L.pass = L.exit record := by
  unfold score
  refine (mean_congr fun records positive => ?_).trans
    (mean_const (passage.turn_total met) (L.exit record))
  have own : records L.owner = record := focus_self positive
  rw [L.move_pass, expect_pure]
  have unchanged : G.next (L.turn, records) (L.wait, record) = (L.wait, records) := by
    refine Prod.ext rfl ?_
    change Function.update records L.owner record = records
    rw [← own, Function.update_eq_self]
  rw [unchanged, value_wait passage.settles.legal _ (passage.settles.silent _),
    owner_exit passage.settles.legal (.inl L.place_silence), Function.update_self, own,
    L.exit_quiet]

/-- Silence at the second turn is worth the exit payoff. -/
theorem score_silent (met : ∀ n, G.Met (early n) L.turn record) :
    G.score limit (belief' L.wait) (payoff L.owner) L.wait record L.pass = L.exit record := by
  unfold score
  rw [L.mover_wait]
  change mean (focus (belief' L.wait) L.owner record) _ = _
  rw [passage.focus_wait]
  refine (mean_congr fun records positive => ?_).trans
    (mean_const (passage.turn_total met) (L.exit record))
  rw [L.move_silent, expect_pure]
  refine (owner_exit passage.settles.legal_limit (.inl L.place_silence) _).trans ?_
  change L.exit (Function.update records (G.mover L.wait) (L.quiet record) L.owner) = _
  rw [L.mover_wait, ← L.exit_quiet record]
  exact congrArg L.exit (Function.update_self ..)

/-- A late action is a lottery between timely success and exit. -/
theorem score_late (met : ∀ n, G.Met (early n) L.turn record) {action : G.Action}
    (offered : action ∈ G.menu L.turn record) (acts : action ≠ L.pass) :
    G.score limit (belief' L.wait) (payoff L.owner) L.wait record action =
      L.inclusion * G.score table (belief L.turn) (payoff L.owner) L.turn record action +
        (1 - L.inclusion) * L.exit record := by
  have total := mean_const (passage.turn_total met) (L.exit record)
  unfold score
  rw [L.mover_wait]
  change mean (focus (belief' L.wait) L.owner record) _ = _ * mean (focus _ L.owner record) _ + _
  rw [passage.focus_wait, ← total, ← mean_mul, ← mean_mul, ← mean_add]
  refine mean_congr fun records positive => ?_
  rw [L.move_late offered acts, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _)]
  congr 1
  · congr 1
    rw [← L.sent_base offered acts, expect_map]
    refine expect_congr_on_support fun child reached => ?_
    refine (value_late passage.settles
      (fun node late stopped => L.payoff_base late stopped L.owner) child.1
      (L.sent_late offered acts reached) _).trans ?_
    simp only [next, Function.comp_apply, Prod.map, id, L.mover_wait]
  · congr 1
    refine (expect_congr_on_support fun child reached => ?_).trans
      (expect_constant (L.dropped record action) (L.exit record))
    refine (owner_exit passage.settles.legal_limit
      (L.dropped_failed offered acts reached) _).trans ?_
    rw [← L.dropped_exit offered acts reached]
    change L.exit (Function.update records (G.mover L.wait) child.2 L.owner) = _
    rw [L.mover_wait]
    exact congrArg L.exit (Function.update_self ..)

/-- Waiting is worth what the second turn is worth. -/
theorem score_waiting :
    G.score limit (belief' L.turn) (payoff L.owner) L.turn record L.pass =
      expect (limit L.wait record)
        (G.score limit (belief' L.wait) (payoff L.owner) L.wait record) := by
  rw [← mean_value passage.settles.legal_limit _ _ wait_running, L.mover_wait]
  change mean (focus (belief' L.turn) L.owner record) _ =
    mean (focus (belief' L.wait) L.owner record) _
  rw [passage.focus_wait, passage.belief_turn]
  refine mean_congr fun records positive => ?_
  have own : records L.owner = record := focus_self positive
  rw [L.move_pass, expect_pure]
  refine congrArg (G.value limit (payoff L.owner)) (Prod.ext rfl ?_)
  change Function.update records L.owner record = records
  rw [← own, Function.update_eq_self]

/-- Timely actions keep their scores. -/
theorem score_timely {action : G.Action} (offered : action ∈ G.menu L.turn record)
    (acts : action ≠ L.pass) :
    G.score limit (belief' L.turn) (payoff L.owner) L.turn record action =
      G.score table (belief L.turn) (payoff L.owner) L.turn record action := by
  have same := passage.score_alive (f := payoff L.owner) (record := record)
    (fun node late stopped => L.payoff_base late stopped L.owner) not_failed_turn turn_running
    turn_ne_wait (.inl fun records =>
      (owner_exit passage.settles.legal_limit (.inl L.place_silence) records).trans
        (owner_exit passage.settles.legal (.inl L.place_silence) records).symm)
    offered fun _ => acts
  rwa [base_turn] at same

/-- An owner that acts surely on time expects from the second turn a lottery
between its timely value and exit. -/
theorem second_value (met : ∀ n, G.Met (early n) L.turn record)
    (surely : L.pass ∉ (table L.turn record).support) :
    expect (limit L.wait record) (G.score limit (belief' L.wait) (payoff L.owner) L.wait record) =
      L.inclusion * expect (table L.turn record)
        (G.score table (belief L.turn) (payoff L.owner) L.turn record) +
          (1 - L.inclusion) * L.exit record := by
  rw [passage.settles.wait_act record surely, ← expect_affine]
  exact expect_congr_on_support fun action used => passage.score_late met
    (passage.settles.legal _ _ _ used) fun same => surely (same ▸ used)

theorem optimal_turn (best : L.Best early table belief L.turn) :
    G.OptimalAt payoff late limit belief' L.turn := by
  intro record metLate action offered
  have met (n : ℕ) : G.Met (early n) L.turn record := by
    have := passage.met_alive not_failed_turn turn_ne_wait n (metLate n)
    rwa [base_turn] at this
  change G.score limit (belief' L.turn) (payoff L.owner) L.turn record action ≤
    expect _ (G.score limit (belief' L.turn) (payoff L.owner) L.turn record)
  rw [passage.settles.turn]
  by_cases passes : L.pass ∈ (table L.turn record).support
  · have same {action : G.Action} (offered : action ∈ G.menu L.turn record) :
        G.score limit (belief' L.turn) (payoff L.owner) L.turn record action =
          G.score table (belief L.turn) (payoff L.owner) L.turn record action := by
      by_cases acts : action = L.pass
      · rw [acts, passage.score_waiting, passage.settles.wait_pass record passes, expect_pure,
          passage.score_silent met, passage.score_pass met]
      · exact passage.score_timely offered acts
    rw [same offered]
    exact (best.turn met offered).trans_eq (expect_congr_on_support fun _ used =>
      (same (passage.settles.legal _ _ _ used)).symm)
  · have average : expect (table L.turn record)
        (G.score limit (belief' L.turn) (payoff L.owner) L.turn record) =
          expect (table L.turn record)
            (G.score table (belief L.turn) (payoff L.owner) L.turn record) :=
      expect_congr_on_support fun action used => passage.score_timely
        (passage.settles.legal _ _ _ used) fun same => passes (same ▸ used)
    rw [average]
    by_cases acts : action = L.pass
    · rw [acts, passage.score_waiting, passage.second_value met passes]
      have exits := best.turn met (L.pass_offered record)
      rw [passage.score_pass met] at exits
      nlinarith [L.inclusion_le_one]
    · rw [passage.score_timely offered acts]
      exact best.turn met offered

theorem optimal_wait (best : L.Best early table belief L.turn) :
    G.OptimalAt payoff late limit belief' L.wait := by
  intro record metLate action offered
  have met (n : ℕ) := passage.met_wait n (metLate n)
  rw [L.menu_wait] at offered
  rw [L.mover_wait]
  change G.score limit (belief' L.wait) (payoff L.owner) L.wait record action ≤
    expect _ (G.score limit (belief' L.wait) (payoff L.owner) L.wait record)
  have exits := best.turn met (L.pass_offered record)
  rw [passage.score_pass met] at exits
  by_cases passes : L.pass ∈ (table L.turn record).support
  · have attained := eq_expect_of_le (fun other used => best.turn met
      (passage.settles.legal _ _ _ used)) passes
    rw [passage.score_pass met] at attained
    rw [passage.settles.wait_pass record passes, expect_pure, passage.score_silent met]
    by_cases acts : action = L.pass
    · rw [acts, passage.score_silent met]
    · rw [passage.score_late met offered acts]
      have := best.turn met offered
      rw [← attained] at this
      nlinarith [L.inclusion_pos]
  · rw [passage.second_value met passes]
    by_cases acts : action = L.pass
    · rw [acts, passage.score_silent met]
      nlinarith [L.inclusion_pos]
    · rw [passage.score_late met offered acts]
      have := best.turn met offered
      nlinarith [L.inclusion_pos]

end Turns

end Passage

/-! ## The preservation theorem -/

/-- **Adding a late turn preserves results.** Every sequential equilibrium of
the game that forbids late actions has a sequential equilibrium of the game
that allows them with the same law over final states. -/
theorem exists_same_outcome (L : G.LateTurn payoff)
    {assessment : L.timely.model.BehavioralAssessment}
    (equilibrium : L.timely.IsEquilibrium payoff assessment) :
    ∃ assessment' : G.model.BehavioralAssessment, G.IsEquilibrium payoff assessment' ∧
      G.outcome assessment'.strategy = L.timely.outcome assessment.strategy := by
  classical
  obtain ⟨tables, table, belief, limit, agrees, -, optimal⟩ := exists_tables equilibrium
  have passable (record : G.Record) : L.pass ∈ G.menu L.wait record :=
    L.menu_wait record ▸ L.pass_offered record
  have before : G.Approach tables table belief :=
    Limit.of_restrict (sub := forbid_sub passable) (nonempty := forbid_nonempty _ _) limit
  have best (node : G.Node) (running : ¬ G.Leaf node) (index : ℕ → ℕ) :
      Best L (fun n => tables (index n)) table belief node := by
    intro record met action offered
    refine optimal node running record (fun n => ?_) action offered
    refine (met_iff (limit.full n) (limit.full (index 0)) running).mpr ?_
    exact (restrict_met (sub := forbid_sub passable) (nonempty := forbid_nonempty _ _)).mpr (met 0)
  -- The delayed share vanishes more slowly than the errors of sure actors.
  obtain ⟨rate, positive, small, vanishes, slower⟩ :=
    exists_rate (α := {record // L.pass ∉ (table L.turn record).support})
      (errors := fun record n => (tables n L.turn record.1 L.pass).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) fun record => by
        have along := (limit.converges L.turn record.1).toReal L.pass
        rwa [(PMF.apply_eq_zero_iff _ _).mpr record.2, ENNReal.toReal_zero] at along
  let delayed (n : ℕ) : G.Table := L.delay (tables n) (rate n) (positive n) (small n)
  have delayedFull (n : ℕ) : G.Full (delayed n) := delay_full (limit.full n) _ _
  have delayedLimit := delay_converges (L := L) limit.converges positive small vanishes
    fun record surely => slower ⟨record, surely⟩
  let free : Set G.Node := {node | L.place node = .lost ∨
    (L.place node = .silent ∧ ¬ L.Expected table belief)}
  have outside {node : G.Node} (alive : ¬ L.Failed node) : node ∉ free := by
    rintro (lost | ⟨silent, -⟩)
    · exact alive (.inr lost)
    · exact alive (.inl silent)
  obtain ⟨assessment', final, _, _, _, isEquilibrium, agrees', -, final', -, -, same⟩ :=
    G.exists_equilibrium payoff free delayedFull delayedLimit (by
      intro index completed final belief' increasing isLimit prescribed node fixed running
      have finalSame (node : G.Node) (fixed : node ∉ free) : final node = L.settle table node := by
        funext record
        have along := isLimit.converges node record
        simp only [prescribed _ node fixed] at along
        exact along.unique ((delayedLimit node record).subseq increasing)
      have passage : L.Passage (fun n => tables (index n)) completed table final belief belief'
          fun n => rate (index n) :=
        { full := fun n => limit.full (index n)
          before := ⟨fun n => before.legal (index n),
            fun node record => (before.converges node record).subseq increasing,
            fun node who record => (before.shares node who record).comp increasing.tendsto_atTop⟩
          after := isLimit
          delays := fun n => delays_of_eq (limit.full (index n)) (isLimit.full n).legal
            (positive _) (small _) fun node alive => prescribed n node (outside alive)
          vanishes := vanishes.comp increasing.tendsto_atTop
          settles := settles_of_eq limit.legal isLimit.legal fun node alive =>
            finalSame node (outside alive) }
      have silentSame (expected : L.Expected table belief) :
          SilentSame L (fun n => tables (index n)) completed := by
        intro n node silent
        have fixed : node ∉ free := by
          rintro (lost | ⟨-, surprise⟩)
          · rw [silent] at lost
            exact Place.noConfusion lost
          · exact surprise expected
        have notTurn : node ≠ L.turn := fun equal => by simp [equal, place_turn] at silent
        have notWait : node ≠ L.wait := fun equal => by simp [equal, L.place_wait] at silent
        rw [prescribed n node fixed]
        funext record
        refine (ite_eq_right notTurn).trans ((ite_eq_right notWait).trans ?_)
        rw [L.base_eq (by simp [silent])]
      by_cases failed : L.Failed node
      · rcases failed with silent | lost
        · have expected : L.Expected table belief := by
            by_contra surprise
            exact fixed (.inr ⟨silent, surprise⟩)
          exact passage.optimal_silent (silentSame expected) expected silent running
            (best node running index)
        · exact absurd (.inl lost) fixed
      · by_cases first : node = L.turn
        · subst first
          exact passage.optimal_turn (best _ turn_running index)
        · by_cases second : node = L.wait
          · subst second
            exact passage.optimal_wait (best _ turn_running index)
          · have running' : ¬ G.Leaf (L.base node) := by
              rcases plain_or_late failed with plain | late
              · rwa [L.base_eq (by simp [plain])]
              · exact fun leaf => running ((L.leaf_base late).mp leaf)
            refine passage.optimal_alive failed running first second ?_ (best _ running' index)
            by_cases expected : L.Expected table belief
            · exact .inl (value_silent passage.settles.legal passage.settles.legal_limit _
                (passage.limit_silent (silentSame expected)) L.silence L.place_silence)
            · by_cases own : G.mover node = L.owner
              · rw [own]
                exact .inl fun records =>
                  (value_failed passage.settles.legal_limit (fun _ failed stopped records =>
                    L.payoff_exit failed stopped records) _ (.inl L.place_silence) records).trans
                  (value_failed passage.settles.legal (fun _ failed stopped records =>
                    L.payoff_exit failed stopped records) _ (.inl L.place_silence) records).symm
              · exact .inr ⟨expected, own⟩)
  refine ⟨assessment', isEquilibrium, law_ext fun f => ?_⟩
  have settles : L.Settles table final := settles_of_eq limit.legal final'.legal fun node alive =>
    same node (outside alive)
  rw [expect_outcome agrees' f]
  refine Eq.trans ?_ (expect_outcome agrees f).symm
  change G.value final f (G.root, G.start) = G.value table f (G.root, G.start)
  have rootNotWait : G.root ≠ L.wait := L.wait_ne_root.symm
  by_cases expected : L.Expected table belief
  · refine value_plain settles f (fun _ _ => True) (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ records => ?_) G.root L.place_root
      rootNotWait G.start trivial
    refine value_silent settles.legal settles.legal_limit f (fun node silent => ?_) L.silence
      L.place_silence records
    have fixed : node ∉ free := by
      rintro (lost | ⟨-, surprise⟩)
      · rw [silent] at lost
        exact Place.noConfusion lost
      · exact surprise expected
    have notTurn : node ≠ L.turn := fun equal => by simp [equal, place_turn] at silent
    have notWait : node ≠ L.wait := fun equal => by simp [equal, L.place_wait] at silent
    rw [same node fixed]
    funext record
    refine (ite_eq_right notTurn).trans ((ite_eq_right notWait).trans ?_)
    rw [L.base_eq (by simp [silent])]
  · refine value_plain settles f (fun node record => 0 < belief node L.owner record)
      (fun child entered apart record likely => ?_)
      (fun node record action child running acts used reached likely => ?_)
      (fun record likely used => absurd ⟨record, likely, used⟩ expected) G.root L.place_root
      rootNotWait G.start ?_
    · rwa [before.belief_other entered apart]
    · rw [← acts] at likely ⊢
      exact before.belief_own running likely used reached
    · rw [before.belief_root]
      exact one_pos

end LateTurn

end RecordGame

end Vegas
