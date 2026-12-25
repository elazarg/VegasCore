module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Network.Values

@[expose] public section

/-! # A network preserves every sequential equilibrium result

Every sequential equilibrium of a game with deadlines has a sequential equilibrium of the
game over the network with the same law over final states
(`Vegas.RecordGame.Network.exists_same_outcome`). Players may fail on purpose, there can be
any finite number of late chances, the sending time is private, and the others may see
pending messages.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

namespace Network

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {D : G.Deadlines payoff}
  {N : Network D}

/-- An average that depends on the records in the game only. -/
theorem mean_read {law' : N.game.Law} {law : G.Law}
    (same : ∀ who (g : G.Record → ℝ),
      ∑ record, law' who record * g record.own = ∑ record, law who record * g record)
    (h : (G.Player → G.Record) → ℝ) :
    mean law' (fun records => h fun who => (records who).own) = mean law h := by
  have point (who : G.Player) (record : G.Record) : law who record =
      ∑ record', law' who record' * if record'.own = record then 1 else 0 := by
    rw [same who fun other => if other = record then 1 else 0]
    simp
  simp only [mean]
  simp only [point, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun records' _ => ?_
  rw [Finset.sum_eq_single fun who => (records' who).own]
  · simp
  · intro records _ different
    obtain ⟨who, apart⟩ := Function.ne_iff.mp different
    rw [Finset.prod_eq_zero (Finset.mem_univ who) (by simp [Ne.symm apart]), zero_mul]
  · exact fun absent => absurd (Finset.mem_univ _) absent

namespace Passage

variable {early : ℕ → G.Table} {late : ℕ → N.game.Table} {table : G.Table} {limit : N.game.Table}
  {belief : G.Node → G.Law} {belief' : N.Node → N.game.Law} {rates : ℕ → ℝ}
  (passage : N.Passage early late table limit belief belief' rates)

include passage

section Choice

variable {node : G.Node} {records : G.Player → N.Record}

/-- What the mover expects from an action of the original game, given all records. -/
def merit (table : G.Table) (payoff : G.Player → G.State → ℝ) (node : G.Node)
    (action : G.Action) (records : G.Player → G.Record) : ℝ :=
  expect (G.move node (records (G.mover node)) action) fun child =>
    G.value table (payoff (G.mover node)) (G.next (node, records) child)

omit passage in
theorem lose_exit {play : N.game.Table} (legal : N.game.Legal play) (timed : node ∈ D.timed)
    (message : Option N.Message) (place : N.Node) (failed : place.1.1 = D.fail node) :
    reward play (payoff (G.mover node)) (place, lose node records message) =
      D.exit (G.mover node) (D.quiet node (records (G.mover node)).own) := by
  rw [reward_gone legal (failed ▸ D.gone_fail timed)]
  simp [lose]

theorem included_merit (running : ¬ G.Leaf node) {trail : N.Trail} (valid : N.Valid node trail)
    (path : ¬ N.Stray table belief node trail)
    (idle : ∀ who ≠ G.mover node, (records who).pending = none)
    (likely : Likely belief (· = G.mover node) node (fun who => (records who).own))
    {message : N.Message} (sends : D.Sends node (records (G.mover node)).own message.1) :
    included limit (payoff (G.mover node)) ⟨(node, trail), valid⟩ records message =
      merit table payoff node message.1 fun who => (records who).own :=
  passage.included_read running
    (fun child _ _ => passage.reads (fun _ same => same ▸ rfl) child) valid path idle likely sends
    (.inl rfl)

/-- Sending now is a lottery between the action and the exit payoff. -/
theorem onward_send (timed : node ∈ D.timed) {trail : N.Trail} (valid : N.Valid node trail)
    (path : ¬ N.Stray table belief node trail)
    (idle : ∀ who ≠ G.mover node, (records who).pending = none)
    (likely : Likely belief (· = G.mover node) node (fun who => (records who).own))
    {action : G.Action} (sends : D.Sends node (records (G.mover node)).own action) :
    onward limit (payoff (G.mover node)) ⟨(node, trail), valid⟩ records
        (some (action, now trail)) =
      N.arrival node (opening trail) (clock trail) *
          merit table payoff node action (fun who => (records who).own) +
        (1 - N.arrival node (opening trail) (clock trail)) *
          D.exit (G.mover node) (D.quiet node (records (G.mover node)).own) := by
  have short := clock_le valid
  have legal := passage.after.legal
  refine (onward_some legal timed sends (fun trail valid path =>
    passage.included_merit (D.running timed) valid path idle likely sends)
      (N.patience - clock trail) trail valid path (Nat.add_sub_cancel' short)
      (.inr (lose_exit legal timed _))).trans ?_
  rw [now_val valid, arrival, Nat.sub_add_comm short]

open Classical in
/-- Sending nothing now is worth the exit payoff for a player that means to fail, and the best of
the later chances for a player that surely acts. -/
theorem onward_hold (timed : node ∈ D.timed) {trail : N.Trail} (valid : N.Valid node trail)
    (path : ¬ N.Stray table belief node trail)
    (idle : ∀ who ≠ G.mover node, (records who).pending = none)
    (likely : Likely belief (· = G.mover node) node (fun who => (records who).own)) :
    onward limit (payoff (G.mover node)) ⟨(node, trail), valid⟩ records none =
      if D.pass ∈ (table node (records (G.mover node)).own).support then
        D.exit (G.mover node) (D.quiet node (records (G.mover node)).own)
      else N.prospect node (opening trail) (N.patience - clock trail) *
          expect (table node (records (G.mover node)).own)
            (fun action => merit table payoff node action fun who => (records who).own) +
        (1 - N.prospect node (opening trail) (N.patience - clock trail)) *
          D.exit (G.mover node) (D.quiet node (records (G.mover node)).own) := by
  have short := clock_le valid
  have legal := passage.after.legal
  split_ifs with passes
  · exact onward_none legal timed passage.settles passes
      (fun trail valid _ => lose_exit legal timed _ _ rfl) (N.patience - clock trail) trail
        valid path (Nat.add_sub_cancel' short)
  · refine onward_wait legal timed passage.settles passes (lose_exit legal timed _)
      (fun action used trail valid path => ?_) (N.patience - clock trail) trail valid path
        (Nat.add_sub_cancel' short)
    exact passage.onward_send timed valid path idle likely
      ⟨passage.before.legal _ _ _ used, fun _ same => passes (same ▸ used)⟩

end Choice

/-! ## Scores -/

section Score

variable {place : N.Node} (path : ¬ N.Stray table belief place.1.1 place.1.2)
  {record : N.Record} (met : ∀ n, N.game.Met (late n) place record)

include path met

/-- A score depends on the others' records in the game only. -/
theorem score_read {choice : Option G.Action} (h : (G.Player → G.Record) → ℝ)
    (same : ∀ records : G.Player → N.Record, records (G.mover place.1.1) = record →
      (∀ who ≠ G.mover place.1.1, (records who).pending = none) →
        Likely belief (· = G.mover place.1.1) place.1.1 (fun who => (records who).own) →
          expect (N.game.move place (records (G.mover place.1.1)) choice)
              (fun child => reward limit (payoff (G.mover place.1.1))
                (N.game.next (place, records) child)) =
            h fun who => (records who).own) :
    N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record choice =
      mean (focus (belief place.1.1) (G.mover place.1.1) record.own) h := by
  refine Eq.trans (mean_congr fun records positive => ?_) (mean_read (N := N)
    (law' := focus (G := N.game) (belief' place) (G.mover place.1.1) record) (fun who g => ?_) h)
  · have own : records (G.mover place.1.1) = record := focus_self (G := N.game) positive
    have others (who : G.Player) (other : who ≠ G.mover place.1.1) :
        0 < belief place.1.1 who (records who).own ∧ (records who).pending = none := by
      refine passage.likely_read path (fun acts => absurd acts other) (fun n => (met n).2 who) ?_
      have nonzero := positive who
      rw [focus_of_ne (G := N.game) other] at nonzero
      exact lt_of_le_of_ne (passage.after.approach.belief_nonneg _ _ _) nonzero.symm
    subst own
    exact same records rfl (fun who other => (others who other).2) fun who =>
      (Classical.em _).imp_right fun other => (others who other).1
  · by_cases acts : who = G.mover place.1.1
    · subst acts
      simp [focus, Pi.single_apply]
    · rw [focus_of_ne (G := N.game) acts, focus_of_ne (G := G) acts]
      exact passage.belief_own place.1.2 place.1.1 place.2 path who
        (fun same => absurd same acts) (fun n => (met n).2 who) g

/-- Without a deadline an action scores the same as in the original game. -/
theorem score_plain (running : ¬ G.Leaf place.1.1) (untimed : place.1.1 ∉ D.timed)
    {action : G.Action} (offered : action ∈ G.menu place.1.1 record.own) :
    N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record (some action) =
      G.score table (belief place.1.1) (payoff (G.mover place.1.1)) place.1.1 record.own
        action := by
  refine (passage.score_read path met (merit table payoff place.1.1 action)
    fun records own idle likely => ?_).trans (mean_congr fun records positive => ?_)
  · exact (move_plain untimed records action).trans (passage.included_merit running place.2 path
      idle likely ⟨own ▸ offered, fun timed => absurd timed untimed⟩)
  · rw [merit, focus_self positive]

omit path in
theorem met_total (who : G.Player) :
    ∑ value, focus (belief place.1.1) (G.mover place.1.1) record.own who value = 1 :=
  focus_total (fun other _ => passage.before.approach.total fun n =>
    (passage.met_read n (met n)).2 other) record.own who

section Timed

variable (timed : place.1.1 ∈ D.timed)

include timed

omit path in
/-- In the original game a failure is worth the exit payoff. -/
theorem score_pass :
    G.score table (belief place.1.1) (payoff (G.mover place.1.1)) place.1.1 record.own D.pass =
      D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own) := by
  refine (mean_congr fun records positive => ?_).trans
    (mean_const (passage.met_total met) _)
  rw [D.move_pass timed, expect_pure]
  refine (D.value_gone passage.before.legal (D.gone_fail timed) _).trans ?_
  simp

variable (unsent : carried place.1.1 record = none)

include unsent

theorem score_send {action : G.Action} (sends : D.Sends place.1.1 record.own action) :
    N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record (some action) =
      N.arrival place.1.1 (opening place.1.2) (clock place.1.2) *
          G.score table (belief place.1.1) (payoff (G.mover place.1.1)) place.1.1 record.own
            action +
        (1 - N.arrival place.1.1 (opening place.1.2) (clock place.1.2)) *
          D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own) := by
  refine (passage.score_read path met (fun records =>
    N.arrival place.1.1 (opening place.1.2) (clock place.1.2) *
        merit table payoff place.1.1 action records +
      (1 - N.arrival place.1.1 (opening place.1.2) (clock place.1.2)) *
        D.exit (G.mover place.1.1) (D.quiet place.1.1 (records (G.mover place.1.1))))
    fun records own idle likely => ?_).trans ?_
  · refine (move_timed timed records _).trans ?_
    rw [flight, own, unsent]
    subst own
    exact passage.onward_send timed place.2 path idle likely sends
  · rw [mean_add, mean_mul]
    congr 1
    · refine congrArg _ (mean_congr fun records positive => ?_)
      rw [merit, focus_self positive]
    · refine (mean_congr fun records positive => ?_).trans
        (mean_const (passage.met_total met) _)
      rw [focus_self positive]

open Classical in
theorem score_hold :
    N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record none =
      if D.pass ∈ (table place.1.1 record.own).support then
        D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own)
      else N.prospect place.1.1 (opening place.1.2) (N.patience - clock place.1.2) *
          expect (table place.1.1 record.own)
            (G.score table (belief place.1.1) (payoff (G.mover place.1.1)) place.1.1 record.own) +
        (1 - N.prospect place.1.1 (opening place.1.2) (N.patience - clock place.1.2)) *
          D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own) := by
  have total := passage.met_total met
  refine (passage.score_read path met (fun records =>
    if D.pass ∈ (table place.1.1 (records (G.mover place.1.1))).support then
      D.exit (G.mover place.1.1) (D.quiet place.1.1 (records (G.mover place.1.1)))
    else N.prospect place.1.1 (opening place.1.2) (N.patience - clock place.1.2) *
        expect (table place.1.1 (records (G.mover place.1.1)))
          (fun action => merit table payoff place.1.1 action records) +
      (1 - N.prospect place.1.1 (opening place.1.2) (N.patience - clock place.1.2)) *
        D.exit (G.mover place.1.1) (D.quiet place.1.1 (records (G.mover place.1.1))))
    fun records own idle likely => ?_).trans ?_
  · refine (move_timed timed records _).trans ?_
    rw [flight, own, unsent]
    exact passage.onward_hold timed place.2 path idle likely
  · split_ifs with passes
    · refine (mean_congr fun records positive => ?_).trans (mean_const total _)
      rw [focus_self positive, ite_eq_left passes]
    · refine (mean_congr (g := fun records =>
        N.prospect place.1.1 (opening place.1.2) (N.patience - clock place.1.2) *
            expect (table place.1.1 record.own)
              (fun action => merit table payoff place.1.1 action records) +
          (1 - N.prospect place.1.1 (opening place.1.2) (N.patience - clock place.1.2)) *
            D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own))
        fun records positive => ?_).trans ?_
      · rw [focus_self positive, ite_eq_right passes]
      · rw [mean_add, mean_mul, mean_const total, mean_expect]
        refine congrArg (_ * · + _) (expect_congr_on_support fun action _ =>
          mean_congr fun records positive => ?_)
        rw [merit, focus_self positive]

end Timed

end Score

/-! ## Best choices -/

theorem optimal {place : N.Node} (path : ¬ N.Stray table belief place.1.1 place.1.2)
    (running : ¬ G.Leaf place.1.1) (best : G.OptimalAt payoff early table belief place.1.1) :
    N.game.OptimalAt N.utility late limit belief' place := by
  classical
  intro record met choice offered
  have legal := passage.before.legal
  have best := best record.own fun n => passage.met_read n (met n)
  change N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record choice ≤
    expect (limit place record)
      (N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record)
  cases sent : carried place.1.1 record with
  | some message =>
      obtain rfl := (options_carried sent).mp offered
      refine le_of_eq (Eq.trans (expect_constant _ _).symm (expect_congr_on_support
        fun other used => ?_))
      rw [(options_carried sent).mp (passage.after.legal _ _ _ used)]
  | none =>
  by_cases timed : place.1.1 ∈ D.timed
  swap
  · have law : limit place record = (table place.1.1 record.own).map some := by
      rw [passage.settles place path, settle]
      simp only [sent, timed, ite_false]
    cases choice with
    | none => exact absurd ((options_none sent).mp offered) timed
    | some action =>
        have offered := ((options_some sent).mp offered).1
        rw [law, expect_map, passage.score_plain path met running timed offered]
        refine (best action offered).trans_eq (expect_congr_on_support fun other used => ?_)
        exact (passage.score_plain path met running timed (legal _ _ _ used)).symm
  have law : limit place record =
      if clock place.1.2 = 0 ∨ (D.pass ∉ (table place.1.1 record.own).support ∧
          N.Ripe place.1.1 (opening place.1.2) (clock place.1.2)) then
        (table place.1.1 record.own).map D.hold else PMF.pure none := by
    rw [passage.settles place path, settle]
    simp only [sent, timed, ite_true]
  have hold := passage.score_hold path met timed sent
  have send {action : G.Action} (sends : D.Sends place.1.1 record.own action) :=
    passage.score_send path met timed sent sends
  have exits := best D.pass (D.pass_offered timed _)
  rw [passage.score_pass met timed] at exits
  have short := clock_le place.2
  have chance := odds_mem (N := N) (node := place.1.1) (before := opening place.1.2)
    (clock place.1.2) (N.patience + 1 - clock place.1.2)
  have later := prospect_mem (N := N) (node := place.1.1) (before := opening place.1.2)
    (N.patience - clock place.1.2)
  change 0 ≤ N.arrival place.1.1 (opening place.1.2) (clock place.1.2) ∧
    N.arrival place.1.1 (opening place.1.2) (clock place.1.2) ≤ 1 at chance
  have acts {action : G.Action} (used : action ∈ (table place.1.1 record.own).support)
      (sends : action ≠ D.pass) : D.Sends place.1.1 record.own action :=
    ⟨legal _ _ _ used, fun _ => sends⟩
  by_cases passes : D.pass ∈ (table place.1.1 record.own).support
  · -- A player that may fail is content with the exit payoff at every chance.
    have attained := eq_expect_of_le (fun action used => best action (legal _ _ _ used)) passes
    rw [passage.score_pass met timed] at attained
    rw [ite_eq_left passes] at hold
    have current : expect (limit place record)
        (N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record) =
          D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own) := by
      rw [law]
      split_ifs with first
      · have first := first.resolve_right fun both => both.1 passes
        rw [expect_map, attained]
        refine expect_congr_on_support fun action used => ?_
        by_cases same : action = D.pass
        · subst same
          rw [Function.comp_apply, Deadlines.hold_eq_none.mpr rfl, hold,
            passage.score_pass met timed]
        · rw [Function.comp_apply, Deadlines.hold_eq_some.mpr ⟨rfl, same⟩, send (acts used same),
            first, arrival_zero]
          ring
      · rw [expect_pure, hold]
    rw [current]
    cases choice with
    | none => exact hold.le
    | some action =>
        have sends := (options_some sent).mp offered
        rw [send sends]
        have := best action sends.1
        rw [← attained] at this
        nlinarith
  · -- A player that surely acts sends at the best of the remaining chances.
    rw [ite_eq_right passes] at hold
    by_cases ripe : N.Ripe place.1.1 (opening place.1.2) (clock place.1.2)
    · have current : expect (limit place record)
          (N.game.score limit (belief' place) (N.utility (G.mover place.1.1)) place record) =
            N.arrival place.1.1 (opening place.1.2) (clock place.1.2) *
              expect (table place.1.1 record.own) (G.score table (belief place.1.1)
                (payoff (G.mover place.1.1)) place.1.1 record.own) +
              (1 - N.arrival place.1.1 (opening place.1.2) (clock place.1.2)) *
                D.exit (G.mover place.1.1) (D.quiet place.1.1 record.own) := by
        rw [law, ite_eq_left (.inr ⟨passes, ripe⟩), expect_map, ← expect_affine]
        refine expect_congr_on_support fun action used => ?_
        have same : action ≠ D.pass := fun same => passes (same ▸ used)
        rw [Function.comp_apply, Deadlines.hold_eq_some.mpr ⟨rfl, same⟩, send (acts used same)]
      rw [current]
      cases choice with
      | none =>
          rw [hold]
          have := prospect_le ripe (left := N.patience - clock place.1.2) (by omega)
          nlinarith
      | some action =>
          have sends := (options_some sent).mp offered
          rw [send sends]
          have := best action sends.1
          nlinarith
    · have wait : ¬ (clock place.1.2 = 0 ∨ (D.pass ∉ (table place.1.1 record.own).support ∧
          N.Ripe place.1.1 (opening place.1.2) (clock place.1.2))) := by
        rintro (first | both)
        · exact ripe (first ▸ ripe_zero)
        · exact ripe both.2
      rw [law, ite_eq_right wait, expect_pure]
      cases choice with
      | none => exact le_rfl
      | some action =>
          have sends := (options_some sent).mp offered
          rw [send sends, hold]
          have := best action sends.1
          simp only [Ripe, not_forall, not_le] at ripe
          obtain ⟨tick, after, inside, better⟩ := ripe
          have := prospect_ge (N := N) (node := place.1.1) (before := opening place.1.2)
            (left := N.patience - clock place.1.2) inside (by omega)
          nlinarith

end Passage

/-! ## The preservation theorem -/

/-- **A network preserves results.** Every sequential equilibrium of a game with deadlines has a
sequential equilibrium of the game over the network with the same law over final states of the
original game. -/
theorem exists_same_outcome (N : Network D) {assessment : G.model.BehavioralAssessment}
    (equilibrium : G.IsEquilibrium payoff assessment) :
    ∃ assessment' : N.game.model.BehavioralAssessment, N.game.IsEquilibrium N.utility assessment' ∧
      (N.game.outcome assessment'.strategy).map N.read = G.outcome assessment.strategy := by
  classical
  obtain ⟨tables, table, belief, limit, agrees, -, optimal⟩ := exists_tables equilibrium
  -- The delays vanish more slowly than the errors of players that surely act.
  obtain ⟨rate, positive, small, vanishes, slower⟩ := exists_slow_rate
    (α := {site : G.Node × G.Record // D.pass ∉ (table site.1 site.2).support}) N.patience
    (errors := fun site n => (tables n site.1.1 site.1.2 D.pass).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) fun site => by
      have along := (limit.converges site.1.1 site.1.2).toReal D.pass
      rwa [(PMF.apply_eq_zero_iff _ _).mpr site.2, ENNReal.toReal_zero] at along
  let delayed (n : ℕ) : N.game.Table := N.lag (tables n) (rate n) (positive n) (small n)
  have delayedLimit := lag_converges (N := N) limit.converges positive small vanishes
    fun node record surely => slower ⟨(node, record), surely⟩
  let free : Set N.Node := {place | N.Stray table belief place.1.1 place.1.2}
  have passages {index : ℕ → ℕ} {completed : ℕ → N.game.Table} {final : N.game.Table}
      {belief' : N.Node → N.game.Law} (increasing : StrictMono index)
      (isLimit : N.game.Limit completed final belief')
      (prescribed : ∀ n, ∀ place ∉ free, completed n place = delayed (index n) place) :
      N.Passage (fun n => tables (index n)) completed table final belief belief'
        fun n => rate (index n) :=
    { before := ⟨fun n => limit.full (index n),
        fun node record => (limit.converges node record).subseq increasing,
        fun node who record => (limit.shares node who record).comp increasing.tendsto_atTop⟩
      after := isLimit
      positive := fun n => positive (index n)
      small := fun n => small (index n)
      vanishes := vanishes.comp increasing.tendsto_atTop
      lags := prescribed
      settles := fun place path => funext fun record => by
        have along := isLimit.converges place record
        simp only [prescribed _ place path] at along
        exact along.unique ((delayedLimit place record).subseq increasing) }
  obtain ⟨assessment', final, belief', index, completed, isEquilibrium, agrees', -, isLimit,
      increasing, prescribed, -⟩ :=
    N.game.exists_equilibrium N.utility free (fun n => lag_full (limit.full n) _ _) delayedLimit (by
      intro index completed final belief' increasing isLimit prescribed place path running
      have running' : ¬ G.Leaf place.1.1 := fun leaf => running (leaf_iff.mpr leaf)
      refine (passages increasing isLimit prescribed).optimal path running' ?_
      intro record met
      exact optimal place.1.1 running' record fun n =>
        (met_iff (limit.full (index 0)) (limit.full n) running').mp (met 0))
  refine ⟨assessment', isEquilibrium, law_ext fun f => ?_⟩
  rw [expect_map]
  refine (expect_outcome agrees' _).trans (Eq.trans ?_ (expect_outcome agrees f).symm)
  exact (passages increasing isLimit prescribed).reads (spared := fun _ => False)
    (fun _ absurd => absurd.elim) G.root [] rfl (fun stray => stray) rfl _ (fun _ => rfl)
    fun who => .inr (by rw [limit.approach.belief_root]; exact one_pos)

/-- A network keeps every equilibrium result. -/
theorem results_subset (N : Network D) :
    G.Results payoff ⊆ PMF.map N.read '' N.game.Results N.utility := by
  rintro _ ⟨assessment, equilibrium, rfl⟩
  obtain ⟨assessment', equilibrium', same⟩ := N.exists_same_outcome equilibrium
  exact ⟨_, ⟨assessment', equilibrium', rfl⟩, same⟩

end Network

end RecordGame

end Vegas
