module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Restriction

@[expose] public section

/-! # Offering to leave

The larger game lets the mover leave at some nodes, and leaving pays it an
amount that depends on its own record only. The smaller game does not offer this.

An equilibrium of the smaller game survives with all its decisions and beliefs
if at none of its information sets the mover prefers to leave
(`Vegas.RecordGame.Exit.exists_same_play`). Only play after somebody left has to
be chosen, and nobody expects to get there.

The reason is that a mistake that is equally likely for every record says
nothing about the record. So the beliefs before anybody left do not change.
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

/-- Nodes at which the mover may also leave. -/
structure Exit (payoff : G.Player → G.State → ℝ) where
  /-- The nodes where the larger game offers to leave. -/
  door : Set G.Node
  pass : G.Action
  /-- The nodes after somebody left. -/
  gone : Set G.Node
  /-- The payoff of leaving at a node. -/
  leave : G.Node → G.Record → ℝ
  /-- What the smaller game offers. After somebody left this can be anything. -/
  duties : G.Node → G.Record → Set G.Action
  duties_sub : ∀ node record, duties node record ⊆ G.menu node record
  duties_nonempty : ∀ node record, (duties node record).Nonempty
  duties_door : ∀ {node}, node ∈ door → ∀ record, duties node record = G.menu node record \ {pass}
  duties_other : ∀ {node}, node ∉ door → node ∉ gone → ∀ record,
    duties node record = G.menu node record
  root_here : G.root ∉ gone
  door_here : ∀ {node}, node ∈ door → node ∉ gone
  door_running : ∀ {node}, node ∈ door → ¬ G.Leaf node
  pass_offered : ∀ {node}, node ∈ door → ∀ record, pass ∈ G.menu node record
  gone_child : ∀ {node}, node ≠ G.root → G.parent node ∈ gone → node ∈ gone
  /-- Leaving leads outside. -/
  passes : ∀ {node record child}, node ∈ door →
    child ∈ (G.move node record pass).support → child.1 ∈ gone
  /-- Nothing else does. -/
  stays : ∀ {node record action child}, node ∉ gone → ¬ G.Leaf node →
    action ∈ duties node record → child ∈ (G.move node record action).support → child.1 ∉ gone
  pays : ∀ {node table records child}, node ∈ door → G.Legal table →
    child ∈ (G.move node (records (G.mover node)) pass).support →
      G.value table (payoff (G.mover node)) (G.next (node, records) child) =
        leave node (records (G.mover node))

namespace Exit

variable {G} {payoff : G.Player → G.State → ℝ} (E : G.Exit payoff)

/-- The smaller game, in which nobody may leave. -/
@[reducible] def obliged : RecordGame := G.restrict E.duties E.duties_sub E.duties_nonempty

variable {E}

theorem here_parent {node : G.Node} (entered : node ≠ G.root) (here : node ∉ E.gone) :
    G.parent node ∉ E.gone := fun left => here (E.gone_child entered left)

variable (E) in
/-- Every record leaves by mistake equally often. -/
def slip (table : G.Table) (rate : ℝ) (positive : 0 < rate) (small : rate < 1) : G.Table := by
  classical
  exact fun node record =>
    if node ∈ E.door then mix rate positive.le small.le (PMF.pure E.pass) (table node record)
    else if node ∈ E.gone then G.spread node record else table node record

section Slip

variable {table : G.Table} {rate : ℝ} {positive : 0 < rate} {small : rate < 1}

theorem slip_door {node : G.Node} (door : node ∈ E.door) (record : G.Record) :
    E.slip table rate positive small node record =
      mix rate positive.le small.le (PMF.pure E.pass) (table node record) := by
  rw [slip, ite_eq_left door]

theorem slip_gone {node : G.Node} (left : node ∈ E.gone) :
    E.slip table rate positive small node = G.spread node := by
  funext record
  rw [slip, ite_eq_right fun door => E.door_here door left, ite_eq_left left]

theorem slip_other {node : G.Node} (closed : node ∉ E.door) (here : node ∉ E.gone) :
    E.slip table rate positive small node = table node := by
  funext record
  rw [slip, ite_eq_right closed, ite_eq_right here]

theorem slip_full (full : E.obliged.Full table) : G.Full (E.slip table rate positive small) := by
  classical
  intro node record action
  by_cases door : node ∈ E.door
  · rw [slip_door door, PMF.mem_support_iff, ← ENNReal.toReal_ne_zero.trans
      (and_iff_left (PMF.apply_ne_top _ _)), mix_apply_toReal]
    have below := ENNReal.toReal_nonneg (a := table node record action)
    have rest : 0 < 1 - rate := sub_pos.mpr small
    have kept := (full node record action).trans
      (iff_of_eq (congrArg (action ∈ ·) (E.duties_door door record)))
    by_cases leaves : action = E.pass
    · subst leaves
      refine iff_of_true ?_ (E.pass_offered door record)
      rw [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
      nlinarith
    · rw [PMF.pure_apply, ite_eq_right leaves, ENNReal.toReal_zero, mul_zero, zero_add]
      refine (mul_ne_zero_iff_left rest.ne').trans ((ENNReal.toReal_ne_zero.trans
        (and_iff_left (PMF.apply_ne_top _ _))).trans (((PMF.mem_support_iff _ _).symm.trans
          kept).trans (and_iff_left leaves)))
  · by_cases left : node ∈ E.gone
    · rw [slip_gone left]
      exact spread_full node record action
    · rw [slip_other door left]
      exact (full node record action).trans
        (iff_of_eq (congrArg (action ∈ ·) (E.duties_other door left record)))

/-- Before anybody left, a mistake common to all records rescales the weights. -/
theorem weight_slip {late : G.Table}
    (same : ∀ node ∉ E.gone, late node = E.slip table rate positive small node) (who : G.Player)
    (node : G.Node) :
    node ∉ E.gone → Proportional (G.weight late who node) (G.weight table who node) := by
  have rest : 0 < 1 - rate := sub_pos.mpr small
  refine parent_induction G (motive := fun node => node ∉ E.gone →
    Proportional (G.weight late who node) (G.weight table who node))
    (fun _ => ⟨1, one_pos, fun record => by rw [weight_root, weight_root, one_mul]⟩)
    (fun node entered ih here => ?_) node
  have before := here_parent entered here
  obtain ⟨factor, factorPositive, scaled⟩ := ih before
  by_cases own : G.mover (G.parent node) = who
  · subst own
    have running : ¬ G.Leaf (G.parent node) := running_iff.mpr ⟨node, entered, rfl⟩
    by_cases door : G.parent node ∈ E.door
    · refine ⟨factor * (1 - rate), mul_pos factorPositive rest, fun record => ?_⟩
      rw [weight_own _ entered, weight_own _ entered, Finset.mul_sum]
      refine Finset.sum_congr rfl fun prior _ => ?_
      rw [scaled, same _ before, slip_door door, expect_mix _ _ _ _ _ _
        (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _), expect_pure,
        (PMF.apply_eq_zero_iff _ _).mpr fun reached => here (E.passes door reached),
        ENNReal.toReal_zero]
      ring
    · refine ⟨factor, factorPositive, fun record => ?_⟩
      rw [weight_own _ entered, weight_own _ entered, Finset.mul_sum]
      refine Finset.sum_congr rfl fun prior _ => ?_
      rw [scaled, same _ before, slip_other door before, mul_assoc]
  · rw [weight_other _ entered own, weight_other _ entered own]
    exact ⟨factor, factorPositive, scaled⟩

end Slip

/-- As long as nobody may leave, values do not depend on play after leaving. -/
theorem value_here {table limit : G.Table} (legal : E.obliged.Legal table) (legal' : G.Legal limit)
    (same : ∀ node ∉ E.gone, limit node = table node) (f : G.State → ℝ) (node : G.Node) :
    node ∉ E.gone → ∀ records,
      G.value limit f (node, records) = G.value table f (node, records) := by
  refine children_induction G (motive := fun node => node ∉ E.gone → ∀ records,
    G.value limit f (node, records) = G.value table f (node, records))
    (fun node ih here records => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf _ f stopped, value_leaf _ f stopped]
  · rw [value_step legal' f stopped, value_step (legal_of_restrict legal) f stopped, same _ here]
    refine expect_congr_on_support fun action used => expect_congr_on_support
      fun child reached => ?_
    have offered := legal _ _ _ used
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) (E.duties_sub _ _ offered) reached
    exact ih child.1 entered parent (E.stays here stopped offered reached) _

/-- The mover does not prefer to leave if every state is worth at least the
payoff of leaving. -/
theorem leave_le_worth {assessment : E.obliged.model.BehavioralAssessment}
    (equilibrium : E.obliged.IsEquilibrium payoff assessment)
    (low : ∀ node ∈ E.door, ∀ table : G.Table, E.obliged.Legal table → ∀ records,
      E.leave node (records (G.mover node)) ≤
        G.value table (payoff (G.mover node)) (node, records))
    (who : G.Player) (site : E.obliged.model.InformationSite who) (door : site.1.1 ∈ E.door) :
    E.leave site.1.1 site.1.2 ≤ E.obliged.worth payoff assessment site := by
  obtain ⟨tables, table, belief, limit, agrees, weighs, -⟩ := exists_tables equilibrium
  have before : G.Approach tables table belief := limit.of_restrict
  have acts : G.mover site.1.1 = who := (site_acts site).2
  have met (n : ℕ) : G.Met (tables n) site.1.1 site.1.2 :=
    restrict_met.mp (met_of_site (limit.full n) site)
  have total := focus_total (law := belief site.1.1) (who := G.mover site.1.1)
    (fun other _ => before.total fun n => (met n).2 other) site.1.2
  rw [worth_eq agrees limit.legal weighs site]
  refine ((mean_const total (E.leave site.1.1 site.1.2)).symm.trans_le ?_).trans_eq
    ((mean_value (legal_of_restrict limit.legal) (belief site.1.1) (payoff who)
      (E.door_running door) site.1.2))
  refine mean_mono (fun other record => ?_) fun records likely => ?_
  · by_cases own : other = G.mover site.1.1
    · subst own
      by_cases here : record = site.1.2 <;> simp [focus, here]
    · rw [focus_of_ne own]
      exact before.belief_nonneg _ _ _
  · have own : records (G.mover site.1.1) = site.1.2 := focus_self likely
    have bound := low site.1.1 door table limit.legal records
    rwa [own, acts] at bound

variable (E) in
/-- **Offering to leave keeps an equilibrium** if at none of its information sets
the mover prefers to leave. The equilibrium of the larger game has the same
decisions and the same beliefs about records at every information set before
anybody left, and the same law over final states. -/
theorem exists_same_play {assessment : E.obliged.model.BehavioralAssessment}
    (equilibrium : E.obliged.IsEquilibrium payoff assessment)
    (content : ∀ (who : G.Player) (site : E.obliged.model.InformationSite who),
      site.1.1 ∈ E.door → E.leave site.1.1 site.1.2 ≤ E.obliged.worth payoff assessment site) :
    ∃ assessment' : G.model.BehavioralAssessment, G.IsEquilibrium payoff assessment' ∧
      G.outcome assessment'.strategy = E.obliged.outcome assessment.strategy ∧
      ∀ (who : G.Player) (site : E.obliged.model.InformationSite who)
        (site' : G.model.InformationSite who), site'.1 = site.1 → site.1.1 ∉ E.gone →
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
  let slipped (n : ℕ) : G.Table := E.slip (tables n) (rate n) (positive n) (small n)
  let settled : G.Table := fun node => if node ∈ E.gone then G.spread node else table node
  have settledHere {node : G.Node} (here : node ∉ E.gone) : settled node = table node :=
    ite_eq_right here
  have converges (node : G.Node) (record : G.Record) :
      PMFConvergesPointwise (fun n => slipped n node record) (settled node record) := by
    by_cases left : node ∈ E.gone
    · simp only [slipped, slip_gone left, settled, left, ite_true]
      exact pmfConvergesPointwise_const _
    · rw [settledHere left]
      by_cases door : node ∈ E.door
      · refine pmfConvergesPointwise_iff_toReal.mpr fun action => ?_
        simp only [slipped, slip_door door, mix_apply_toReal]
        simpa using (vanishes.mul_const _).add (((tendsto_const_nhds (x := (1 : ℝ))).sub
          vanishes).mul ((limit.converges node record).toReal action))
      · simp only [slipped, slip_other door left]
        exact limit.converges node record
  -- Beliefs and scores before anybody left are those of the smaller game.
  have beliefs {index : ℕ → ℕ} {completed : ℕ → G.Table} {final : G.Table}
      {belief' : G.Node → G.Law} (increasing : StrictMono index)
      (isLimit : G.Limit completed final belief')
      (prescribed : ∀ n, ∀ node ∉ E.gone, completed n node = slipped (index n) node)
      {node : G.Node} (here : node ∉ E.gone) : belief' node = belief node := by
    funext who record
    refine tendsto_nhds_unique (isLimit.shares node who record) ?_
    refine ((before.shares node who record).comp increasing.tendsto_atTop).congr fun n => ?_
    exact (congrFun (weight_slip (prescribed n) who node here).share record).symm
  obtain ⟨assessment', final, belief', index, completed, isEquilibrium, agrees', weighs', isLimit,
      increasing, prescribed, same⟩ :=
    G.exists_equilibrium payoff E.gone (fun n => slip_full (limit.full n)) converges (by
      intro index completed final belief' increasing isLimit prescribed node here running record
        met action offered
      have finalHere (node : G.Node) (here : node ∉ E.gone) : final node = table node := by
        funext record
        have along := isLimit.converges node record
        simp only [prescribed _ node here] at along
        rw [← settledHere here]
        exact along.unique ((converges node record).subseq increasing)
      have scores {action : G.Action} (duty : action ∈ E.duties node record) :
          G.score final (belief' node) (payoff (G.mover node)) node record action =
            G.score table (belief node) (payoff (G.mover node)) node record action := by
        unfold score
        rw [beliefs increasing isLimit prescribed here]
        refine mean_congr fun records _ => expect_congr_on_support fun child reached => ?_
        exact value_here limit.legal isLimit.legal finalHere _ child.1
          (E.stays here running duty reached) _
      have metSmall (n : ℕ) : E.obliged.Met (tables n) node record := by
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
      by_cases leaves : node ∈ E.door ∧ action = E.pass
      · obtain ⟨door, rfl⟩ := leaves
        have exits : G.score final (belief' node) (payoff (G.mover node)) node record E.pass =
            E.leave node record := by
          have total := focus_total (law := belief' node) (who := G.mover node)
            (fun other _ => isLimit.approach.total fun n => (met n).2 other) record
          unfold score
          refine (mean_congr fun records likely => ?_).trans (mean_const total _)
          have own : records (G.mover node) = record := focus_self likely
          subst own
          exact (expect_congr_on_support fun child reached =>
            E.pays door isLimit.legal reached).trans (expect_constant _ _)
        obtain ⟨site, place⟩ := (metSmall 0).site (limit.full 0).legal running
        have stay := content _ site (by rw [place]; exact door)
        rw [worth_eq agrees limit.legal weighs site, place] at stay
        exact exits.trans_le stay
      · have duty : action ∈ E.duties node record := by
          by_cases door : node ∈ E.door
          · rw [E.duties_door door]
            exact ⟨offered, fun same => leaves ⟨door, same⟩⟩
          · rwa [E.duties_other door here]
        rw [scores duty]
        exact optimal node running record metSmall action duty)
  have finalHere (node : G.Node) (here : node ∉ E.gone) : final node = table node :=
    (same node here).trans (settledHere here)
  refine ⟨assessment', isEquilibrium, law_ext fun f => ?_, fun who site site' place here => ?_⟩
  · refine (expect_outcome agrees' f).trans (Eq.trans ?_ (expect_outcome agrees f).symm)
    exact value_here limit.legal isLimit.legal finalHere f G.root E.root_here G.start
  · refine ⟨?_, fun f => ?_⟩
    · rw [agrees' who site', agrees who site, place, finalHere _ here]
    · rw [weighs' who site', place, beliefs increasing isLimit prescribed here]
      exact (weighs who site f).symm

end Exit

end RecordGame

end Vegas
