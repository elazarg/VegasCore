module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadlines
public import Vegas.Game.RecordGame.Restriction

@[expose] public section

/-! # Allowing players to fail

At a deadline a player may fail (`Vegas.RecordGame.Deadlines`). In the smaller game
(`Vegas.RecordGame.Deadlines.obliged`) everyone has to act.

An equilibrium of the smaller game survives with all its decisions and beliefs if at none
of its information sets the mover prefers to fail
(`Vegas.RecordGame.Deadlines.exists_same_play`). Only play after a failure has to be
chosen, and nobody expects to get there.

The reason is that a mistake that is equally likely for every record says nothing about
the record. So the beliefs before a failure do not change.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

variable (G : RecordGame)

/-- What the mover expects at an information set. -/
def worth (payoff : G.Player → G.State → ℝ) (assessment : G.model.BehavioralAssessment)
    {who : G.Player} (site : G.model.InformationSite who) : ℝ :=
  (assessment.continuationContext G.terminates site fun history =>
    payoff who history.state).value (assessment.strategy who)

variable {G} in
theorem worth_eq {payoff : G.Player → G.State → ℝ} {assessment : G.model.BehavioralAssessment}
    {table : G.Table} {belief : G.Node → G.Law} (agrees : Agrees assessment.strategy table)
    (legal : G.Legal table) (weighs : Weighs assessment belief) {who : G.Player}
    (site : G.model.InformationSite who) : G.worth payoff assessment site =
      expect (table site.1.1 site.1.2)
        (G.score table (belief site.1.1) (payoff who) site.1.1 site.1.2) := by
  have current := continuation_value agrees legal site (weighs _ site) (payoff who)
    (assessment.strategy who site.1)
  rw [InformationModel.BehavioralPolicy.withLaw_eq_self (M := G.model)
    (assessment.strategy who) site.1, agrees _ site] at current
  exact current

namespace Deadlines

variable {G} {payoff : G.Player → G.State → ℝ} (D : G.Deadlines payoff)

/-- Somebody failed before this node. -/
inductive Failed : G.Node → Prop
  | fail {node : G.Node} : node ∈ D.timed → Failed (D.fail node)
  | later {node : G.Node} : node ≠ G.root → Failed (G.parent node) → Failed node

/-- What the mover gets by failing here. -/
def leave (node : G.Node) (record : G.Record) : ℝ := D.exit (G.mover node) (D.quiet node record)

/-- The game in which nobody may fail. There has to be something else to do. -/
@[reducible] def obliged (acts : ∀ node record, ∃ action, D.Sends node record action) :
    RecordGame :=
  G.restrict (fun node record => {action | D.Sends node record action})
    (fun _ _ _ => And.left) acts

variable {D}

theorem legal_of_obliged {acts} {table : G.Table} (legal : (D.obliged acts).Legal table) :
    G.Legal table := fun node record action used => (legal node record action used).1

theorem Failed.ne_root : ∀ {node : G.Node}, D.Failed node → node ≠ G.root
  | _, .fail timed => (D.fail_child timed).1
  | _, .later entered _ => entered

theorem here_parent {node : G.Node} (entered : node ≠ G.root) (here : ¬ D.Failed node) :
    ¬ D.Failed (G.parent node) := fun failed => here (.later entered failed)

/-- As long as everyone acts, nobody has failed. -/
theorem stays {node : G.Node} {record : G.Record} {action : G.Action} {child : G.Node × G.Record}
    (here : ¬ D.Failed node) (running : ¬ G.Leaf node) (sends : D.Sends node record action)
    (reached : child ∈ (G.move node record action).support) : ¬ D.Failed child.1 := by
  obtain ⟨-, below⟩ := G.enters (running_iff.mp running) sends.1 reached
  generalize same : child.1 = next at below
  rintro (timed | ⟨-, before⟩)
  · obtain rfl := (D.fail_child timed).2.symm.trans below
    exact D.act_ne_fail timed sends.1 (sends.2 timed) reached same
  · exact here (below ▸ before)

/-- Failing ends the game for the mover. -/
theorem value_fail {table : G.Table} (legal : G.Legal table) {node : G.Node}
    (timed : node ∈ D.timed) (records : G.Player → G.Record) :
    G.value table (payoff (G.mover node))
        (G.next (node, records) (D.fail node, D.quiet node (records (G.mover node)))) =
      D.leave node (records (G.mover node)) :=
  (D.value_gone legal (D.gone_fail timed) _).trans
    (congrArg (D.exit _) (Function.update_self ..))

variable (D) in
/-- Every record fails by mistake equally often. -/
def slip (table : G.Table) (rate : ℝ) (positive : 0 < rate) (small : rate < 1) : G.Table := by
  classical
  exact fun node record =>
    if D.Failed node then G.spread node record
    else if node ∈ D.timed then mix rate positive.le small.le (PMF.pure D.pass) (table node record)
    else table node record

section Slip

variable {table : G.Table} {rate : ℝ} {positive : 0 < rate} {small : rate < 1}

theorem slip_timed {node : G.Node} (here : ¬ D.Failed node) (timed : node ∈ D.timed)
    (record : G.Record) : D.slip table rate positive small node record =
      mix rate positive.le small.le (PMF.pure D.pass) (table node record) := by
  rw [slip, ite_eq_right here, ite_eq_left timed]

theorem slip_failed {node : G.Node} (failed : D.Failed node) :
    D.slip table rate positive small node = G.spread node := by
  funext record
  rw [slip, ite_eq_left failed]

theorem slip_untimed {node : G.Node} (here : ¬ D.Failed node) (untimed : node ∉ D.timed) :
    D.slip table rate positive small node = table node := by
  funext record
  rw [slip, ite_eq_right here, ite_eq_right untimed]

theorem slip_full {acts} (full : (D.obliged acts).Full table) :
    G.Full (D.slip table rate positive small) := by
  intro node record action
  by_cases failed : D.Failed node
  · rw [slip_failed failed]
    exact spread_full node record action
  by_cases timed : node ∈ D.timed
  · rw [slip_timed failed timed, PMF.mem_support_iff, ← ENNReal.toReal_ne_zero.trans
      (and_iff_left (PMF.apply_ne_top _ _)), mix_apply_toReal]
    have below := ENNReal.toReal_nonneg (a := table node record action)
    have rest : 0 < 1 - rate := sub_pos.mpr small
    by_cases passes : action = D.pass
    · subst passes
      refine iff_of_true ?_ (D.pass_offered timed record)
      rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
      nlinarith
    · rw [PMF.pure_apply, ite_eq_right passes, ENNReal.toReal_zero, mul_zero, zero_add]
      refine (mul_ne_zero_iff_left rest.ne').trans ((ENNReal.toReal_ne_zero.trans
        (and_iff_left (PMF.apply_ne_top _ _))).trans (((PMF.mem_support_iff _ _).symm.trans
          (full node record action)).trans (and_iff_left fun _ => passes)))
  · rw [slip_untimed failed timed]
    exact (full node record action).trans (and_iff_left fun absurd => (timed absurd).elim)

/-- Before anybody failed, a mistake common to all records rescales the weights. -/
theorem weight_slip {late : G.Table}
    (same : ∀ node, ¬ D.Failed node → late node = D.slip table rate positive small node)
    (who : G.Player) (node : G.Node) :
    ¬ D.Failed node → Proportional (G.weight late who node) (G.weight table who node) := by
  have rest : 0 < 1 - rate := sub_pos.mpr small
  refine parent_induction G (motive := fun node => ¬ D.Failed node →
    Proportional (G.weight late who node) (G.weight table who node))
    (fun _ => ⟨1, one_pos, fun record => by rw [weight_root, weight_root, one_mul]⟩)
    (fun node entered ih here => ?_) node
  have before := here_parent entered here
  obtain ⟨factor, factorPositive, scaled⟩ := ih before
  by_cases own : G.mover (G.parent node) = who
  · subst own
    have running : ¬ G.Leaf (G.parent node) := running_iff.mpr ⟨node, entered, rfl⟩
    by_cases timed : G.parent node ∈ D.timed
    · have never (prior record : G.Record) :
          (node, record) ∉ (G.move (G.parent node) prior D.pass).support := by
        rw [D.move_pass timed, PMF.mem_support_pure_iff]
        exact fun same => here ((Prod.mk.inj same).1 ▸ .fail timed)
      refine ⟨factor * (1 - rate), mul_pos factorPositive rest, fun record => ?_⟩
      rw [weight_own _ entered, weight_own _ entered, Finset.mul_sum]
      refine Finset.sum_congr rfl fun prior _ => ?_
      rw [scaled, same _ before, slip_timed before timed, expect_mix _ _ _ _ _ _
        (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _), expect_pure,
        (PMF.apply_eq_zero_iff _ _).mpr (never _ record),
        ENNReal.toReal_zero]
      ring
    · refine ⟨factor, factorPositive, fun record => ?_⟩
      rw [weight_own _ entered, weight_own _ entered, Finset.mul_sum]
      refine Finset.sum_congr rfl fun prior _ => ?_
      rw [scaled, same _ before, slip_untimed before timed, mul_assoc]
  · rw [weight_other _ entered own, weight_other _ entered own]
    exact ⟨factor, factorPositive, scaled⟩

end Slip

variable {acts : ∀ node record, ∃ action, D.Sends node record action}

/-- As long as nobody may fail, values do not depend on play after a failure. -/
theorem value_here {table limit : G.Table} (legal : (D.obliged acts).Legal table)
    (legal' : G.Legal limit)
    (same : ∀ node, ¬ D.Failed node → limit node = table node) (f : G.State → ℝ) (node : G.Node) :
    ¬ D.Failed node → ∀ records,
      G.value limit f (node, records) = G.value table f (node, records) := by
  refine children_induction G (motive := fun node => ¬ D.Failed node → ∀ records,
    G.value limit f (node, records) = G.value table f (node, records))
    (fun node ih here records => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf _ f stopped, value_leaf _ f stopped]
  · rw [value_step legal' f stopped, value_step (legal_of_obliged legal) f stopped, same _ here]
    refine expect_congr_on_support fun action used => expect_congr_on_support
      fun child reached => ?_
    have offered := legal _ _ _ used
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) offered.1 reached
    exact ih child.1 entered parent (stays here stopped offered reached) _

/-- The mover does not prefer to fail if every state is worth at least as much as failing. -/
theorem leave_le_worth {assessment : (D.obliged acts).model.BehavioralAssessment}
    (equilibrium : (D.obliged acts).IsEquilibrium payoff assessment)
    (low : ∀ node ∈ D.timed, ¬ D.Failed node → ∀ table : G.Table,
      (D.obliged acts).Legal table → ∀ records,
      D.leave node (records (G.mover node)) ≤
        G.value table (payoff (G.mover node)) (node, records))
    (who : G.Player) (site : (D.obliged acts).model.InformationSite who)
    (timed : site.1.1 ∈ D.timed) (here : ¬ D.Failed site.1.1) :
    D.leave site.1.1 site.1.2 ≤ (D.obliged acts).worth payoff assessment site := by
  obtain ⟨tables, table, belief, limit, agrees, weighs, -⟩ := exists_tables equilibrium
  have before : G.Approach tables table belief := limit.of_restrict
  have acts : G.mover site.1.1 = who := (site_acts site).2
  have met (n : ℕ) : G.Met (tables n) site.1.1 site.1.2 :=
    restrict_met.mp (met_of_site (limit.full n) site)
  have total := focus_total (law := belief site.1.1) (who := G.mover site.1.1)
    (fun other _ => before.total fun n => (met n).2 other) site.1.2
  rw [worth_eq agrees limit.legal weighs site]
  refine ((mean_const total (D.leave site.1.1 site.1.2)).symm.trans_le ?_).trans_eq
    ((mean_value (legal_of_obliged limit.legal) (belief site.1.1) (payoff who)
      (D.running timed) site.1.2))
  refine mean_mono (fun other record => ?_) fun records likely => ?_
  · by_cases own : other = G.mover site.1.1
    · subst own
      by_cases same : record = site.1.2 <;> simp [focus, same]
    · rw [focus_of_ne own]
      exact before.belief_nonneg _ _ _
  · have own : records (G.mover site.1.1) = site.1.2 := focus_self likely
    have bound := low site.1.1 timed here table limit.legal records
    rwa [own, acts] at bound

variable (D) in
/-- **Offering to fail keeps an equilibrium** if at none of its information sets the mover
prefers to fail. The equilibrium of the larger game has the same decisions and the same
beliefs about records at every information set before anybody failed, and the same law over
final states. -/
theorem exists_same_play {assessment : (D.obliged acts).model.BehavioralAssessment}
    (equilibrium : (D.obliged acts).IsEquilibrium payoff assessment)
    (content : ∀ (who : G.Player) (site : (D.obliged acts).model.InformationSite who),
      site.1.1 ∈ D.timed → ¬ D.Failed site.1.1 →
        D.leave site.1.1 site.1.2 ≤ (D.obliged acts).worth payoff assessment site) :
    ∃ assessment' : G.model.BehavioralAssessment, G.IsEquilibrium payoff assessment' ∧
      G.outcome assessment'.strategy = (D.obliged acts).outcome assessment.strategy ∧
      ∀ (who : G.Player) (site : (D.obliged acts).model.InformationSite who)
        (site' : G.model.InformationSite who), site'.1 = site.1 → ¬ D.Failed site.1.1 →
          (assessment'.strategy who site'.1).map act = (assessment.strategy who site.1).map act ∧
          ∀ f : (G.Player → G.Record) → ℝ,
            expect (assessment'.belief who site') (fun history => f history.1.state.2) =
              expect (assessment.belief who site) (fun history => f history.1.state.2) := by
  classical
  obtain ⟨tables, table, belief, limit, agrees, weighs, optimal⟩ := exists_tables equilibrium
  have before : G.Approach tables table belief := limit.of_restrict
  let rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have positive (n : ℕ) : 0 < rate n := by dsimp [rate]; positivity
  have small (n : ℕ) : rate n < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have vanishes : Tendsto rate atTop (nhds 0) := by
    have shifted := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    refine shifted.congr fun n => ?_
    simp only [Function.comp_apply, rate, Nat.cast_add, Nat.cast_one]
    ring
  let slipped (n : ℕ) : G.Table := D.slip (tables n) (rate n) (positive n) (small n)
  let settled : G.Table := fun node => if D.Failed node then G.spread node else table node
  have settledHere {node : G.Node} (here : ¬ D.Failed node) : settled node = table node :=
    ite_eq_right here
  have converges (node : G.Node) (record : G.Record) :
      PMFConvergesPointwise (fun n => slipped n node record) (settled node record) := by
    by_cases failed : D.Failed node
    · simp only [slipped, slip_failed failed, settled, failed, ite_true]
      exact pmfConvergesPointwise_const _
    · rw [settledHere failed]
      by_cases timed : node ∈ D.timed
      · refine pmfConvergesPointwise_iff_toReal.mpr fun action => ?_
        simp only [slipped, slip_timed failed timed, mix_apply_toReal]
        simpa using (vanishes.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub
          vanishes).mul ((limit.converges node record).toReal action))
      · simp only [slipped, slip_untimed failed timed]
        exact limit.converges node record
  -- Beliefs and scores before anybody failed are those of the smaller game.
  have beliefs {index : ℕ → ℕ} {completed : ℕ → G.Table} {final : G.Table}
      {belief' : G.Node → G.Law} (increasing : StrictMono index)
      (isLimit : G.Limit completed final belief')
      (prescribed : ∀ n node, ¬ D.Failed node → completed n node = slipped (index n) node)
      {node : G.Node} (here : ¬ D.Failed node) : belief' node = belief node := by
    funext who record
    refine tendsto_nhds_unique (isLimit.shares node who record) ?_
    refine ((before.shares node who record).comp increasing.tendsto_atTop).congr fun n => ?_
    exact (congrFun (weight_slip (prescribed n) who node here).share record).symm
  obtain ⟨assessment', final, belief', index, completed, isEquilibrium, agrees', weighs', isLimit,
      increasing, prescribed, same⟩ :=
    G.exists_equilibrium payoff {node | D.Failed node} (fun n => slip_full (limit.full n))
      converges (by
      intro index completed final belief' increasing isLimit prescribed node here running record
        met action offered
      have finalHere (node : G.Node) (here : ¬ D.Failed node) : final node = table node := by
        funext record
        have along := isLimit.converges node record
        simp only [prescribed _ node here] at along
        rw [← settledHere here]
        exact along.unique ((converges node record).subseq increasing)
      have scores {action : G.Action} (duty : D.Sends node record action) :
          G.score final (belief' node) (payoff (G.mover node)) node record action =
            G.score table (belief node) (payoff (G.mover node)) node record action := by
        unfold score
        rw [beliefs increasing isLimit prescribed here]
        refine mean_congr fun records _ => expect_congr_on_support fun child reached => ?_
        exact value_here limit.legal isLimit.legal finalHere _ child.1
          (stays here running duty reached) _
      have metSmall (n : ℕ) : (D.obliged acts).Met (tables n) node record := by
        refine (met_iff (limit.full (index 0)) (limit.full n) running).mp (restrict_met.mpr ?_)
        exact ⟨((weight_slip (prescribed 0) _ node here).positive record).mp (met 0).1,
          fun who => (weight_slip (prescribed 0) who node here).mass.mp ((met 0).2 who)⟩
      have current : expect (final node record)
            (G.score final (belief' node) (payoff (G.mover node)) node record) =
          expect (table node record)
            (G.score table (belief node) (payoff (G.mover node)) node record) := by
        rw [finalHere node here]
        exact expect_congr_on_support fun action used => scores (limit.legal _ _ _ used)
      rw [current]
      by_cases passes : node ∈ D.timed ∧ action = D.pass
      · obtain ⟨timed, rfl⟩ := passes
        have exits : G.score final (belief' node) (payoff (G.mover node)) node record D.pass =
            D.leave node record := by
          have total := focus_total (law := belief' node) (who := G.mover node)
            (fun other _ => isLimit.approach.total fun n => (met n).2 other) record
          unfold score
          refine (mean_congr fun records likely => ?_).trans (mean_const total _)
          have own : records (G.mover node) = record := focus_self likely
          subst own
          rw [D.move_pass timed, expect_pure]
          exact value_fail isLimit.legal timed records
        obtain ⟨site, place⟩ := (metSmall 0).site (limit.full 0).legal running
        have stay := content _ site (by rwa [place]) (by rwa [place])
        rw [worth_eq agrees limit.legal weighs site, place] at stay
        exact exits.trans_le stay
      · have duty : D.Sends node record action := ⟨offered, fun timed same => passes ⟨timed, same⟩⟩
        rw [scores duty]
        exact optimal node running record metSmall action duty)
  have finalHere (node : G.Node) (here : ¬ D.Failed node) : final node = table node :=
    (same node here).trans (settledHere here)
  refine ⟨assessment', isEquilibrium, law_ext fun f => ?_, fun who site site' place here => ?_⟩
  · refine (expect_outcome agrees' f).trans (Eq.trans ?_ (expect_outcome agrees f).symm)
    exact value_here limit.legal isLimit.legal finalHere f G.root
      (fun failed => failed.ne_root rfl) G.start
  · refine ⟨?_, fun f => ?_⟩
    · rw [agrees' who site', agrees who site, place, finalHere _ here]
    · rw [weighs' who site', place, beliefs increasing isLimit prescribed here]
      exact (weighs who site f).symm

/-- **Offering to fail keeps equilibrium results** if failing never pays more than playing on. -/
theorem results_obliged_subset (low : ∀ node ∈ D.timed, ¬ D.Failed node → ∀ table : G.Table,
      (D.obliged acts).Legal table → ∀ records, D.leave node (records (G.mover node)) ≤
        G.value table (payoff (G.mover node)) (node, records)) :
    (D.obliged acts).Results payoff ⊆ G.Results payoff := by
  rintro _ ⟨assessment, equilibrium, rfl⟩
  obtain ⟨assessment', equilibrium', same, -⟩ :=
    D.exists_same_play equilibrium (leave_le_worth equilibrium low)
  exact ⟨assessment', equilibrium', same⟩

end Deadlines

end RecordGame

end Vegas
