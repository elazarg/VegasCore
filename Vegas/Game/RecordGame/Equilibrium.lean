module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Beliefs
public import GameTheory.Analysis.Protocol.AgentCompletion
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

/-! # Sequential equilibria of a record game as tables

A sequential equilibrium gives a sequence of tables that use every offered
action, their limit, and the limits of the players' record shares. At every
information set the limit table chooses best actions against these shares
(`exists_tables`).

Conversely, tables prescribed at some nodes extend to a sequential equilibrium
when the prescribed choices are best against every completion at the other
nodes (`Vegas.RecordGame.exists_equilibrium`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

variable (G : RecordGame)

/-- Sequential equilibrium for a payoff at the leaves. -/
def IsEquilibrium (payoff : G.Player → G.State → ℝ) (assessment : G.model.BehavioralAssessment) :
    Prop :=
  assessment.IsSequentialEquilibrium G.antichain G.terminates
    fun who history => payoff who history.state

/-- Tables that use every offered action, their limit, and the limit of the
players' record shares. -/
structure Limit (tables : ℕ → G.Table) (table : G.Table) (belief : G.Node → G.Law) : Prop where
  full : ∀ n, G.Full (tables n)
  converges : ∀ node record,
    PMFConvergesPointwise (fun n => tables n node record) (table node record)
  shares : ∀ node who record,
    Tendsto (fun n => G.share (tables n) who node record) atTop (nhds (belief node who record))

/-- The table chooses best actions at a node, for every record the mover can
hold there. -/
def OptimalAt (payoff : G.Player → G.State → ℝ) (tables : ℕ → G.Table) (table : G.Table)
    (belief : G.Node → G.Law) (node : G.Node) : Prop :=
  ∀ record, (∀ n, G.Met (tables n) node record) → ∀ action ∈ G.menu node record,
    G.score table (belief node) (payoff (G.mover node)) node record action ≤
      expect (table node record) (G.score table (belief node) (payoff (G.mover node)) node record)

variable {G}

theorem Limit.legal {tables : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}
    (limit : G.Limit tables table belief) : G.Legal table := by
  intro node record action chosen
  by_contra absent
  have zero (n : ℕ) : tables n node record action = 0 :=
    (PMF.apply_eq_zero_iff _ _).mpr fun used => absent ((limit.full n _ _ _).mp used)
  have converges := limit.converges node record action
  simp only [zero] at converges
  exact (PMF.mem_support_iff _ _).mp chosen (tendsto_nhds_unique converges tendsto_const_nhds)

/-- Reached information sets do not depend on the table. -/
theorem met_iff {table table' : G.Table} (full : G.Full table) (full' : G.Full table')
    {node : G.Node} (running : ¬ G.Leaf node) {record : G.Record} :
    G.Met table node record ↔ G.Met table' node record := by
  constructor
  · intro met
    obtain ⟨site, same⟩ := met.site full.legal running
    simpa [same] using met_of_site full' site
  · intro met
    obtain ⟨site, same⟩ := met.site full'.legal running
    simpa [same] using met_of_site full site

/-- The average of a function of a player's record tends to the average under the belief. -/
theorem Limit.average {tables : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}
    (limit : G.Limit tables table belief) (who : G.Player) (node : G.Node) (g : G.Record → ℝ) :
    Tendsto (fun n => G.tally (tables n) who node g / G.mass (tables n) who node) atTop
      (nhds (∑ record, belief node who record * g record)) := by
  refine (tendsto_finsetSum Finset.univ fun record _ =>
    (limit.shares node who record).mul_const (g record)).congr fun n => ?_
  simp only [tally, share, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Nobody expects a record that a player cannot have. -/
theorem Limit.held {tables : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}
    (limit : G.Limit tables table belief) {who : G.Player} {node : G.Node} {record : G.Record}
    (likely : 0 < belief node who record) : record ∈ G.held node who := by
  by_contra never
  refine likely.ne (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_)
    (limit.shares node who record))
  rw [RecordGame.share, weight_eq_zero (limit.full n).legal never, zero_div]

/-! ## Limit beliefs along the tree -/

section Limits

variable {tables : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}

theorem Limit.belief_nonneg (limit : G.Limit tables table belief) (node : G.Node)
    (who : G.Player) (record : G.Record) : 0 ≤ belief node who record :=
  ge_of_tendsto' (limit.shares node who record) fun _ => share_nonneg _ _ _ _

/-- Limit shares of a reachable node add up to one. -/
theorem Limit.total (limit : G.Limit tables table belief) {node : G.Node} {who : G.Player}
    (positive : ∀ n, 0 < G.mass (tables n) who node) : ∑ record, belief node who record = 1 :=
  tendsto_nhds_unique (tendsto_finsetSum _ fun record _ => limit.shares node who record)
    (tendsto_const_nhds.congr fun n => (sum_share _ (positive n)).symm)

theorem Limit.belief_root (limit : G.Limit tables table belief) (who : G.Player) :
    belief G.root who (G.start who) = 1 := by
  refine tendsto_nhds_unique (limit.shares G.root who (G.start who)) ?_
  refine tendsto_const_nhds.congr fun n => ?_
  simp [share, mass, weight_root]

/-- A move of another player says nothing about a player's record. -/
theorem Limit.belief_other (limit : G.Limit tables table belief) {who : G.Player}
    {node : G.Node} (entered : node ≠ G.root)
    (other : G.mover (G.parent node) ≠ who) : belief node who = belief (G.parent node) who := by
  funext record
  refine tendsto_nhds_unique (limit.shares node who record) ?_
  refine (limit.shares (G.parent node) who record).congr fun n => ?_
  simp only [share, mass, weight_other _ entered other]

/-- A record that is not ruled out stays so after its own likely moves. -/
theorem Limit.belief_own (limit : G.Limit tables table belief) {node : G.Node}
    (running : ¬ G.Leaf node) {record : G.Record} {action : G.Action} {child : G.Node × G.Record}
    (likely : 0 < belief node (G.mover node) record) (used : action ∈ (table node record).support)
    (reached : child ∈ (G.move node record action).support) :
    0 < belief child.1 (G.mover node) child.2 := by
  have offered := limit.legal _ _ _ used
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  have positive : 0 < belief node (G.mover node) record *
      ((table node record action).toReal * (G.move node record action child).toReal) :=
    mul_pos likely (mul_pos
      (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp used) (PMF.apply_ne_top _ _))
      (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp reached) (PMF.apply_ne_top _ _)))
  refine positive.trans_le (le_of_tendsto_of_tendsto
    ((limit.shares node _ record).mul (((limit.converges node record).toReal action).mul_const _))
    (limit.shares child.1 _ child.2) (Eventually.of_forall fun n => ?_))
  have grows := weight_child_ge (tables n) (record := record) (action := action) entered parent
  have shrinks := parent ▸ mass_child_le (tables n) (G.mover node) entered
  have nonneg := mul_nonneg (weight_nonneg (tables n) (G.mover node) node record)
    (mul_nonneg (ENNReal.toReal_nonneg (a := tables n node record action))
      (ENNReal.toReal_nonneg (a := G.move node record action child)))
  simp only [share]
  rw [div_mul_eq_mul_div]
  rcases (mass_nonneg (tables n) (G.mover node) child.1).eq_or_lt with zero | positive
  · have none := le_antisymm (grows.trans ((weight_le_mass (tables n) (G.mover node) child.1
      child.2).trans_eq zero.symm)) nonneg
    rw [none, zero_div]
    exact div_nonneg (weight_nonneg _ _ _ _) (mass_nonneg _ _ _)
  · exact div_le_div₀ (weight_nonneg _ _ _ _) grows positive shrinks

end Limits

/-! ## Profiles and tables -/

/-- The table that plays like a profile at information sets, and like `rest`
where the mover has no information set. -/
def tabulate (profile : G.Profiles) (rest : G.Table) : G.Table := by
  classical
  exact fun node record =>
    if G.model.IsDecisionInfo (G.mover node) (node, record) then
      (profile (G.mover node) (node, record)).map act else rest node record

theorem tabulate_agrees (profile : G.Profiles) (rest : G.Table) :
    Agrees profile (tabulate profile rest) := by
  rintro who ⟨⟨node, record⟩, decision⟩
  have acts : G.mover node = who := (site_acts ⟨(node, record), decision⟩).2
  subst acts
  exact (ite_eq_left (show G.model.IsDecisionInfo _ _ from decision)).symm

theorem tabulate_legal (profile : G.Profiles) {rest : G.Table} (legal : G.Legal rest) :
    G.Legal (tabulate profile rest) := by
  intro node record action chosen
  unfold tabulate at chosen
  split_ifs at chosen with decision
  · obtain ⟨choice, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
    exact act_mem_menu (site_acts ⟨_, decision⟩) choice
  · exact legal _ _ _ chosen

theorem tabulate_full {assessment : G.model.BehavioralAssessment} (mixed : assessment.IsFullyMixed)
    {rest : G.Table} (full : G.Full rest) : G.Full (tabulate assessment.strategy rest) := by
  refine fun node record action => ⟨tabulate_legal _ full.legal _ _ _, fun offered => ?_⟩
  unfold tabulate
  split_ifs with decision
  · exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨⟨some action, site_acts ⟨_, decision⟩, offered⟩, mixed _ ⟨_, decision⟩ _, rfl⟩
  · exact (full _ _ _).mpr offered

variable (G) in
/-- Every offered action, with equal probabilities. -/
def spread : G.Table := fun node record => by
  classical
  exact
    let _ : Nonempty {action // action ∈ G.menu node record} :=
      (G.menu_nonempty node record).to_subtype
    (uniformLaw {action // action ∈ G.menu node record}).map Subtype.val

theorem spread_full : G.Full G.spread := fun node record action => by
  classical
  have := (G.menu_nonempty node record).to_subtype
  refine (PMF.mem_support_map_iff _ _ _).trans ⟨?_, fun offered => ?_⟩
  · rintro ⟨⟨_, offered⟩, _, rfl⟩
    exact offered
  · exact ⟨⟨action, offered⟩, mem_support_uniformLaw _, rfl⟩

/-- A choice for an action. Actions that are not offered become an offered one. -/
def choose (who : G.Player) (info : G.Node × G.Record) (action : G.Action) :
    G.model.Choice who info := by
  classical
  exact if acts : G.Acts who info.1 then
    if offered : action ∈ G.menu info.1 info.2 then ⟨some action, acts, offered⟩
    else ⟨some (G.menu_nonempty info.1 info.2).some, acts, (G.menu_nonempty _ _).some_mem⟩
  else ⟨none, acts⟩

theorem act_choose {who : G.Player} {info : G.Node × G.Record} (acts : G.Acts who info.1)
    {action : G.Action} (offered : action ∈ G.menu info.1 info.2) :
    act (choose who info action) = action := by
  simp [choose, act, acts, offered]

theorem choose_act {who : G.Player} {info : G.Node × G.Record}
    (choice : G.model.Choice who info) : choose who info (act choice) = choice := by
  obtain ⟨choice, legal⟩ := choice
  cases choice with
  | none => simp [choose, show ¬ G.Acts who info.1 from legal]
  | some action =>
      simp [choose, act, show G.Acts who info.1 from legal.1,
        show action ∈ G.menu info.1 info.2 from legal.2]

/-! ## Limits of record shares -/

/-- Record shares converge along a subsequence. -/
theorem exists_shares (tables : ℕ → G.Table) :
    ∃ (belief : G.Node → G.Law) (index : ℕ → ℕ), StrictMono index ∧ ∀ node who record,
      Tendsto (fun n => G.share (tables (index n)) who node record) atTop
        (nhds (belief node who record)) := by
  let point (n : ℕ) : G.Node × G.Player × G.Record → ℝ :=
    fun entry => G.share (tables n) entry.2.1 entry.1 entry.2.2
  have compact : IsCompact (Set.pi Set.univ
      fun _ : G.Node × G.Player × G.Record => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨limit, _, index, increasing, converges⟩ := compact.tendsto_subseq (x := point)
    fun n entry _ => ⟨share_nonneg _ _ _ _, share_le_one _ _ _ _⟩
  exact ⟨fun node who record => limit (node, who, record), index, increasing,
    fun node who record => (tendsto_pi_nhds.mp converges) (node, who, record)⟩

theorem tendsto_mean {laws : ℕ → G.Law} {law : G.Law}
    (converges : ∀ who record, Tendsto (fun n => laws n who record) atTop (nhds (law who record)))
    (f : (G.Player → G.Record) → ℝ) :
    Tendsto (fun n => mean (laws n) f) atTop (nhds (mean law f)) :=
  tendsto_finsetSum _ fun _ _ =>
    (tendsto_finsetProd _ fun _ _ => converges _ _).mul_const _

/-- The beliefs of an assessment are products of record shares. -/
def Weighs (assessment : G.model.BehavioralAssessment) (belief : G.Node → G.Law) : Prop :=
  ∀ (who : G.Player) (site : G.model.InformationSite who) (f : (G.Player → G.Record) → ℝ),
    expect (assessment.belief who site) (fun history => f history.1.state.2) =
      mean (focus (belief site.1.1) who site.1.2) f

/-- The limit belief at an information set is the product of the limit shares. -/
theorem Limit.weighs {tables : ℕ → G.Table} {table : G.Table} {belief : G.Node → G.Law}
    (limit : G.Limit tables table belief) {sequence : ℕ → G.model.BehavioralAssessment}
    {assessment : G.model.BehavioralAssessment}
    (agrees : ∀ n, Agrees (sequence n).strategy (tables n))
    (mixed : ∀ n, (sequence n).IsFullyMixed)
    (bayes : ∀ n, InformationModel.BehavioralAssessment.IsBayesConsistent _ (sequence n)
      G.antichain)
    (converges : InformationModel.BehavioralAssessmentConvergesPointwise sequence assessment) :
    Weighs assessment belief := by
  intro who site f
  refine tendsto_nhds_unique ((converges.2 who site).expect_finite _) ?_
  simp only [fun n => expect_belief (agrees n) (limit.full n) (mixed n) (bayes n) site f]
  refine tendsto_mean (fun other record => ?_) f
  by_cases same : other = who
  · subst same
    simp only [focus, Function.update_self]
    exact tendsto_const_nhds
  · simp only [focus_of_ne same]
    exact limit.shares _ _ _

/-! ## From an equilibrium to tables -/

theorem exists_tables {payoff : G.Player → G.State → ℝ}
    {assessment : G.model.BehavioralAssessment} (equilibrium : G.IsEquilibrium payoff assessment) :
    ∃ (tables : ℕ → G.Table) (table : G.Table) (belief : G.Node → G.Law),
      G.Limit tables table belief ∧ Agrees assessment.strategy table ∧ Weighs assessment belief ∧
        ∀ node, ¬ G.Leaf node → G.OptimalAt payoff tables table belief node := by
  obtain ⟨⟨sequence, approximates, converges⟩, optimal⟩ :=
    (InformationModel.BehavioralAssessment.isSequentialEquilibrium_iff_locallyOptimal _
      G.decisionRecall assessment G.terminates _).mp equilibrium
  let tables (n : ℕ) := tabulate (sequence n).strategy G.spread
  let table := tabulate assessment.strategy G.spread
  obtain ⟨belief, index, increasing, shares⟩ := exists_shares tables
  have limit : G.Limit (fun n => tables (index n)) table belief := by
    refine ⟨fun n => tabulate_full (approximates _).1 spread_full, fun node record => ?_, shares⟩
    by_cases decision : G.model.IsDecisionInfo (G.mover node) (node, record)
    · simp only [tables, table, tabulate, decision, ite_true]
      exact ((converges.1 _ ⟨_, decision⟩).map act).subseq increasing
    · simp only [tables, table, tabulate, decision, ite_false]
      exact pmfConvergesPointwise_const _
  have weighs := limit.weighs (fun n => tabulate_agrees _ _) (fun n => (approximates _).1)
    (fun n => (approximates _).2)
    ⟨fun who site => (converges.1 who site).subseq increasing,
      fun who site => (converges.2 who site).subseq increasing⟩
  refine ⟨_, table, belief, limit, tabulate_agrees _ _, weighs,
    fun node running record met action offered => ?_⟩
  obtain ⟨site, same⟩ := (met 0).site (limit.full 0).legal running
  have agrees := tabulate_agrees assessment.strategy G.spread
  have acts := site_acts site
  have bound := optimal _ site (PMF.pure (choose _ site.1 action))
  have current := continuation_value agrees limit.legal site (weighs _ site) (payoff (G.mover node))
    (assessment.strategy (G.mover node) site.1)
  rw [InformationModel.BehavioralPolicy.withLaw_eq_self (M := G.model)
    (assessment.strategy (G.mover node)) site.1, agrees _ site] at current
  rw [continuation_value agrees limit.legal site (weighs _ site), current, PMF.pure_map,
    expect_pure, act_choose acts (by simpa [same] using offered)] at bound
  simpa [same] using bound

/-! ## From tables to an equilibrium -/

theorem choose_full {law : PMF G.Action} {who : G.Player} {info : G.Node × G.Record}
    (full : ∀ action, action ∈ G.menu info.1 info.2 → action ∈ law.support) :
    FullSupport (law.map (choose who info)) := by
  intro choice
  refine (PMF.mem_support_map_iff _ _ _).mpr ?_
  by_cases acts : G.Acts who info.1
  · exact ⟨act choice, full _ (act_mem_menu acts choice), choose_act choice⟩
  · obtain ⟨action, used⟩ := law.support_nonempty
    refine ⟨action, used, ?_⟩
    obtain ⟨choice, legal⟩ := choice
    cases choice with
    | none => simp [choose, acts]
    | some other => exact absurd legal.1 acts

theorem map_choose {law : PMF G.Action} {who : G.Player} {info : G.Node × G.Record}
    (acts : G.Acts who info.1) (legal : ∀ action ∈ law.support, action ∈ G.menu info.1 info.2) :
    (law.map (choose who info)).map act = law := by
  rw [PMF.map_comp]
  refine (?_ : _ = law.map id).trans law.map_id
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  refine bind_congr_on_support _ fun action used => ?_
  exact congrArg PMF.pure (act_choose acts (legal action used))

/-- Tables prescribed outside `free` extend to a sequential equilibrium if the
prescribed choices are best against every completion at the free nodes. -/
theorem exists_equilibrium (payoff : G.Player → G.State → ℝ) (free : Set G.Node)
    {tables : ℕ → G.Table} {table : G.Table} (full : ∀ n, G.Full (tables n))
    (converges : ∀ node record,
      PMFConvergesPointwise (fun n => tables n node record) (table node record))
    (optimal : ∀ (index : ℕ → ℕ) (completed : ℕ → G.Table) (limit : G.Table)
      (belief : G.Node → G.Law), StrictMono index → G.Limit completed limit belief →
        (∀ n, ∀ node ∉ free, completed n node = tables (index n) node) →
        ∀ node ∉ free, ¬ G.Leaf node → G.OptimalAt payoff completed limit belief node) :
    ∃ (assessment : G.model.BehavioralAssessment) (limit : G.Table) (belief : G.Node → G.Law)
      (index : ℕ → ℕ) (completed : ℕ → G.Table),
      G.IsEquilibrium payoff assessment ∧ Agrees assessment.strategy limit ∧
        Weighs assessment belief ∧ G.Limit completed limit belief ∧ StrictMono index ∧
          (∀ n, ∀ node ∉ free, completed n node = tables (index n) node) ∧
            ∀ node ∉ free, limit node = table node := by
  classical
  let _ := Fintype.ofFinite G.arena.History
  let fallback (who : G.Player) : G.model.Policy who := fun info => choose who info default
  let pinned (n : ℕ) : Profile (G.model.agentForm fallback G.terminates).sig.mixed :=
    fun agent => (tables n agent.2.1.1 agent.2.1.2).map (choose agent.1 agent.2.1)
  let reference : Profile (G.model.agentForm fallback G.terminates).sig.mixed :=
    fun agent => (G.spread agent.2.1.1 agent.2.1.2).map (choose agent.1 agent.2.1)
  let agents : Finset (G.model.InformationAgent G.model.playedInformation) :=
    Finset.univ.filter fun agent => agent.2.1.1 ∈ free
  let epsilon (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have positive (n : ℕ) : 0 < epsilon n := by dsimp [epsilon]; positivity
  have small (n : ℕ) : epsilon n < 1 := by
    apply (div_lt_one (by positivity : 0 < (n : ℝ) + 2)).mpr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have vanishes : Tendsto epsilon atTop (nhds 0) := by
    have shifted := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    refine shifted.congr fun n => ?_
    simp only [Function.comp_apply, epsilon, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨residual, sequence, assessment, index, played, mixed, bayes, increasing, approaches,
      consistent, best⟩ :=
    G.model.exists_consistent_free_agent_completion G.decisionRecall fallback G.terminates
      (fun who history => payoff who history.state) agents pinned reference
      (fun n agent _ => choose_full fun action => (full n _ _ _).mpr)
      (fun agent => choose_full fun action => (spread_full _ _ _).mpr) epsilon positive small
      vanishes
  let completed (n : ℕ) := tabulate (sequence (index n)).strategy (tables (index n))
  let limit := tabulate assessment.strategy table
  have prescribed (n : ℕ) (node : G.Node) (outside : node ∉ free) :
      completed n node = tables (index n) node := by
    funext record
    simp only [completed, tabulate]
    refine ite_eq_right_iff.mpr fun decision => ?_
    let site : G.model.InformationSite (G.mover node) := ⟨(node, record), decision⟩
    have inside : G.model.agentAt site ∉ agents := by
      simpa [agents, InformationModel.agentAt, site] using outside
    have law : (sequence (index n)).strategy (G.mover node) (node, record) =
        (tables (index n) node record).map (choose (G.mover node) (node, record)) :=
      (congrFun (congrFun (played (index n)) (G.mover node)) (node, record)).trans
        ((G.model.agentBehavior_at G.model.playedInformation fallback _
          (G.model.agentAt site)).trans (ite_eq_right inside))
    rw [law]
    exact map_choose (site_acts site) fun action => ((full _ _ _ _).mp ·)
  have pointwise (node : G.Node) (record : G.Record) :
      PMFConvergesPointwise (fun n => completed n node record) (limit node record) := by
    by_cases decision : G.model.IsDecisionInfo (G.mover node) (node, record)
    · simp only [completed, limit, tabulate, decision, ite_true]
      exact (approaches.1 _ ⟨_, decision⟩).map act
    · simp only [completed, limit, tabulate, decision, ite_false]
      exact (converges node record).subseq increasing
  obtain ⟨belief, inner, innerIncreasing, shares⟩ := exists_shares completed
  have isLimit : G.Limit (fun n => completed (inner n)) limit belief :=
    ⟨fun n => tabulate_full (mixed _) (full _),
      fun node record => (pointwise node record).subseq innerIncreasing, shares⟩
  have agrees : Agrees assessment.strategy limit := tabulate_agrees _ _
  have weighs := isLimit.weighs (fun n => tabulate_agrees _ _) (fun n => mixed _)
    (fun n => bayes _) ⟨fun who site => (approaches.1 who site).subseq innerIncreasing,
      fun who site => (approaches.2 who site).subseq innerIncreasing⟩
  refine ⟨assessment, limit, belief, _, _, ?_, agrees, weighs, isLimit,
    increasing.comp innerIncreasing, fun n => prescribed (inner n), fun node outside => ?_⟩
  · refine (InformationModel.BehavioralAssessment.isSequentialEquilibrium_iff_locallyOptimal _
      G.decisionRecall assessment G.terminates _).mpr ⟨consistent, fun who site law => ?_⟩
    by_cases inside : site.1.1 ∈ free
    · exact best who site (by simpa [agents, InformationModel.agentAt] using inside) law
    · have acts := site_acts site
      have current := continuation_value agrees isLimit.legal site (weighs _ site) (payoff who)
        (assessment.strategy who site.1)
      rw [InformationModel.BehavioralPolicy.withLaw_eq_self (M := G.model)
        (assessment.strategy who) site.1, agrees _ site] at current
      rw [continuation_value agrees isLimit.legal site (weighs _ site), current]
      have better := optimal (fun n => index (inner n)) _ limit belief
        (increasing.comp innerIncreasing) isLimit (fun n => prescribed (inner n)) site.1.1 inside
        acts.1 site.1.2 fun n => met_of_site (isLimit.full n) site
      rw [acts.2] at better
      refine (expect_mono (fun action used => ?_) (payoffIntegrable_of_finite _ _)
        (payoffIntegrable_of_finite _ _)).trans_eq (expect_constant (law.map act) _)
      obtain ⟨choice, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp used
      exact better _ (act_mem_menu acts choice)
  · funext record
    have along := pointwise node record
    simp only [prescribed _ node outside] at along
    exact along.unique ((converges node record).subseq increasing)

/-! ## Results -/

variable (G) in
/-- The laws over final states of the sequential equilibria of a game. -/
def Results (payoff : G.Player → G.State → ℝ) : Set (PMF G.State) :=
  {law | ∃ assessment : G.model.BehavioralAssessment,
    G.IsEquilibrium payoff assessment ∧ G.outcome assessment.strategy = law}

variable (G) in
/-- Every record game has a sequential equilibrium. -/
theorem results_nonempty (payoff : G.Player → G.State → ℝ) : (G.Results payoff).Nonempty := by
  obtain ⟨assessment, _, _, _, _, equilibrium, -⟩ := G.exists_equilibrium payoff Set.univ
    (tables := fun _ => G.spread) (table := G.spread) (fun _ => G.spread_full)
    (fun _ _ _ => tendsto_const_nhds)
    (fun _ _ _ _ _ _ _ node inside => absurd (Set.mem_univ node) inside)
  exact ⟨_, assessment, equilibrium, rfl⟩

end RecordGame

end Vegas
