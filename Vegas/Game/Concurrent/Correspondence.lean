module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Concurrent.Nash
public import Vegas.Game.Graph.PrefixCorrespondence

@[expose] public section

/-! # Nash correspondence for concurrent ledger clients

When failed reveals are unprofitable, an abstract profile and its effective-opening
clients have the same Nash error for the declared payoffs, against every raw ledger
policy and for every dependency choice that keeps the reveal barriers. The converse
and the joint terminal configuration/payoff law need no payoff condition: each abstract deviation
compiles to a ledger one with the same law.
-/

noncomputable section

namespace Vegas

open SourceProgram SourceProgram.Setup EventGraph Ledger Interaction GameTheory
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps)))
  {horizon : Nat} (builder : (ledgerApplication setup deps duration leaks).Builder)
  (bound : (compiledGraph setup deps).EventId → Nat)
  {delay : (compiledGraph setup deps).EventId → Nat}
  (timely : TimelyBuilder (ledgerDeadlines setup deps duration) leaks
    (ledgerInitialDistribution setup deps) horizon builder delay bound)

/-- The value of the initial state read from a completed configuration, zero before play
completes. -/
private def initialReading (value : State L setup.context → ℝ)
    (config : (compiledGraph setup deps).Config) : ℝ :=
  if terminal : config.cut.Terminal then
    value (initialState setup.program (setup.graphSourceConfig deps ⟨config, terminal⟩).state)
  else 0

include timely in
/-- The initial state read from a completed ledger play keeps its law under all raw policies. -/
private theorem expect_ledger_initialState
    (players : Player → (ledgerApplication setup deps duration leaks).Policy)
    (value : State L setup.context → ℝ) :
    expect ((ledgerGame setup deps duration leaks builder horizon).play players)
      (initialReading setup deps value) = expect setup.initialDistribution value := by
  let app := ledgerApplication setup deps duration leaks
  let start := fun initial : State L setup.context => Ledger.State.initial
    (graph := compiledGraph setup deps) (setup.eventInputs initial)
  let run := fun initial => app.runRounds builder players horizon
    (ReactiveApplication.Execution.initial app (start initial))
  have play : app.roundsFrom (ledgerInitialDistribution setup deps) builder players horizon =
      setup.initialDistribution.bind run := by
    unfold ReactiveApplication.roundsFrom ledgerInitialDistribution
    rw [PMF.bind_map, PMF.bind_map]
    rfl
  have reads (initial : State L setup.context) (drawn : initial ∈ setup.initialDistribution.support)
      (final : app.Execution) (reached : final ∈ (run initial).support) :
      initialReading setup deps value final.application.config = value initial := by
    have whole : final ∈ (app.roundsFrom (ledgerInitialDistribution setup deps) builder players
        horizon).support := by
      rw [play]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨initial, drawn, reached⟩
    obtain ⟨wholeTrace⟩ := app.raw_trace_roundsFrom (ledgerInitialDistribution setup deps) horizon
      builder players horizon le_rfl final whole
    rw [Nat.sub_self] at wholeTrace
    have terminal : final.application.config.cut.Terminal :=
      timely.completes ⟨0, none, final⟩ wholeTrace ⟨rfl, rfl⟩
    have single : final ∈ (app.roundsFrom ((PMF.pure (setup.eventInputs initial)).map
        (Ledger.State.initial (graph := compiledGraph setup deps))) builder players
          horizon).support := by
      unfold ReactiveApplication.roundsFrom
      rw [PMF.pure_map, PMF.pure_bind]
      exact reached
    obtain ⟨singleTrace⟩ := app.raw_trace_roundsFrom _ horizon builder players horizon le_rfl
      final single
    obtain ⟨inputs, member, valid⟩ := reactive_history_invariant
      (ledgerDeadlines setup deps duration) leaks (PMF.pure (setup.eventInputs initial)) horizon
      builder singleTrace
    have same := (PMF.mem_support_pure_iff _ _).mp member
    subst same
    unfold initialReading
    rw [dite_eq_left terminal]
    exact congrArg value (setup.initialState_graphSourceConfig deps initial
      ⟨final.application.config, terminal⟩ valid.reachable)
  have law : ((app.roundsFrom (ledgerInitialDistribution setup deps) builder players
      horizon).map fun final => final.application.config).map (initialReading setup deps value) =
      setup.initialDistribution.map value := by
    rw [PMF.map_comp, play, PMF.map_bind]
    refine Eq.trans (bind_congr_on_support _ fun initial drawn => ?_)
      (PMF.bind_pure_comp value setup.initialDistribution)
    exact (map_congr_on_support _ fun final reached => reads initial drawn final reached).trans
      (PMF.map_const _ _)
  have expected := congrArg (fun law => expect law id) law
  exact (expect_map _ _ _).symm.trans (expected.trans (expect_map _ _ _))

variable (relaxed : (compiledGraph setup deps).RevealRelaxedOrdered)
  (wellFormed : setup.WellFormed) [Finite Player]
  (meets : MeetsDeadlines (ledgerDeadlines setup deps duration) delay bound)
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (abstract : Profile setup.abstractModel.behavioralSignature)
  (target : Profile (setup.disqualificationModel
    (AdmissionRules.full setup.program)).behavioralSignature)
  (agrees : (setup.abstractRestriction
    (AdmissionRules.full setup.program)).ExtendsProfile abstract target)

/-- The effective-opening clients of a source profile, acting at their first turn. -/
abbrev prefixClients (turns : Nat) (source : Profile (setup.disqualificationModel
    (AdmissionRules.full setup.program)).behavioralSignature) :
    Player → (ledgerApplication setup deps duration leaks).Policy :=
  turnPolicy (ledgerDeadlines setup deps duration) leaks bound turns
    firstTurnTiming
    (effectiveOpening (compilePrescribedProfile setup.program deps
      (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) source)))

omit [Finite Player] in
private theorem prefixClients_congr (turns : Nat) {first last : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature} {who : Player}
    (same : first who = last who) :
    prefixClients setup deps duration leaks bound turns first who =
      prefixClients setup deps duration leaks bound turns last who := by
  have compiled := setup.compilePrescribedProfile_decode_congr deps _ same
  unfold prefixClients turnPolicy turnFamily referenceTurn referencePolicy effectiveOpening
  rw [compiled]

include relaxed wellFormed timely meets agrees in
/-- Supported play of the clients is terminal with neither disqualifications nor failed reveals, and
the ranked terminal configuration and declared payoffs have the abstract joint law. No payoff
condition is needed.
-/
theorem ledger_compileAbstractExtension_payoff_distribution (turns : Nat) :
    let app := ledgerApplication setup deps duration leaks
    let onLedger := app.roundsFrom (ledgerInitialDistribution setup deps) builder
      (prefixClients setup deps duration leaks bound turns target) horizon
    (∀ final ∈ onLedger.support,
      final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
        ∃ terminal, rankedSourceConfig? setup deps duration leaks (app.finished final) =
          some terminal ∧ ∀ who,
            failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      onLedger.map (fun final => (rankedSourceConfig? setup deps duration leaks
          (app.finished final),
        setup.graphConfigPayoff deps parameter utility final.application.config)) =
        setup.abstractConfigPayoffLaw parameter utility abstract := by
  intro app onLedger
  have distribution := ledger_compileAbstractExtension_distribution (turns := turns) setup deps
    relaxed wellFormed parameter utility (fun _ => 0) abstract target agrees duration leaks
    builder bound timely meets
  refine ⟨distribution.1, Eq.trans ?_ distribution.2⟩
  apply map_congr_on_support _
  intro final supported
  obtain ⟨terminal, clear, source, read, clean⟩ := distribution.1 final supported
  have sourceClear := (graphSourceConfig_of_ledger_clean setup deps duration leaks final terminal
      clear
    source read clean).1
  refine Prod.ext (graphObservation_read_eq_rankedSourceConfig setup deps duration leaks
    parameter utility (fun _ => 0) final).symm (funext fun who => ?_)
  refine (congrFun (setup.graphConfigPayoff_terminal deps parameter utility _ terminal)
    who).trans ?_
  change _ = setup.graphPayoff deps parameter utility (fun _ => 0) who final.application.config
  unfold graphPayoff
  rw [dite_eq_left terminal]
  exact (disqualificationUtility_of_not_disqualified setup.program (fun _ => 0) utility
    (outcome := setup.parameterOutcome parameter
      (setup.graphSourceConfig deps ⟨final.application.config, terminal⟩))
      (by change who ∉ (setup.graphSourceConfig deps
          ⟨final.application.config, terminal⟩).disqualified
          rw [sourceClear]
          exact Finset.notMem_empty _)).symm

variable (finite : setup.program.FiniteBindingTypes) [initialFinite : setup.FiniteInitialSupport]
  (bounded : ∀ who, ∃ bound, ∀ outcome, |utility outcome who| ≤ bound)

omit [Finite Player] initialFinite in
include bounded in
private theorem ledger_payoff_integrable (who : Player)
    (law : PMF (compiledGraph setup deps).Config) :
    PayoffIntegrable law (setup.graphConfigPayoff deps parameter utility · who) := by
  obtain ⟨limit, inside⟩ := bounded who
  exact payoffIntegrable_of_bounded law _ (setup.graphConfigPayoff_abs_le deps parameter utility who
    (le_max_right limit 0) fun outcome => (inside outcome).trans (le_max_left _ _))

include relaxed wellFormed timely meets agrees finite bounded in
/-- A Nash error of the clients is one of the abstract profile. Disqualifications may be profitable.
-/
theorem isεNash_of_ledger_compileAbstractExtension (turns : Nat) (ε : ℝ)
    (equilibrium : IsεNash (ledgerGame setup deps duration leaks builder horizon)
      (setup.graphConfigPayoff deps parameter utility) ε
      (prefixClients setup deps duration leaks bound turns target)) :
    IsεNash (setup.abstractModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε abstract := by
  classical
  let admission := AdmissionRules.full setup.program
  let game := ledgerGame setup deps duration leaks builder horizon
  let clients := prefixClients setup deps duration leaks bound turns
  have : Finite (setup.disqualificationProtocol admission).History := setup.finite_history finite _
  have : Finite setup.abstractProtocol.History :=
    Finite.of_injective _ (setup.abstractRestriction admission).history.injective
  have : Finite (setup.abstractModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  rw [isεNash_iff_expect_le_of_integrable _ fun who _ =>
    ledger_payoff_integrable setup deps parameter utility bounded who _] at equilibrium
  rw [isεNash_iff_expect_le_of_finite]
  have value (first : Profile setup.abstractModel.behavioralSignature)
      (last : Profile (setup.disqualificationModel admission).behavioralSignature)
      (extending : (setup.abstractRestriction admission).ExtendsProfile first last)
      (who : Player) :
      expect (game.play (clients last)) (setup.graphConfigPayoff deps parameter utility · who) =
        expect (setup.abstractModel.runBehavioral first (instructionCount setup.program + 1))
          (fun final => (setup.terminalConfig? final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) := by
    have law := congrArg (fun law => expect law (fun observed => observed.2 who))
      (ledger_compileAbstractExtension_payoff_distribution setup deps duration leaks builder bound
        timely relaxed wellFormed meets parameter utility first last extending turns).2
    simp only [Setup.abstractConfigPayoffLaw, expect_map, Function.comp_def] at law
    change expect (((ledgerApplication setup deps duration leaks).roundsFrom _ _ _ _).map _) _ = _
    rw [expect_map]
    exact law
  intro who replacement
  let extension := (setup.abstractRestriction admission).extendProfile
    (Function.update abstract who replacement) target who
  have clientsEq : clients (Function.update target who extension) =
      Function.update (clients target) who
        (clients (Function.update target who extension) who) := by
    funext other
    by_cases same : other = who
    · subst other
      rw [Function.update_self]
    · rw [Function.update_of_ne same]
      have kept : Function.update target who extension other = target other :=
        Function.update_of_ne same _ _
      exact prefixClients_congr setup deps duration leaks bound turns kept
  have compared := equilibrium who (clients (Function.update target who extension) who)
  change expect (game.play (Function.update (clients target) who _)) _ ≤
    expect (game.play (clients target)) _ + ε at compared
  rw [← clientsEq, value _ _ (agrees.update_extendProfile who replacement), value _ _ agrees]
    at compared
  exact compared

include relaxed wellFormed timely meets agrees finite bounded in
/-- **Nash correspondence on the concurrent ledger.** When failed reveals are unprofitable, an
abstract profile is an `ε`-Nash equilibrium exactly when its clients are one against every raw
ledger policy, for the same declared payoffs. -/
theorem ledger_compileAbstractExtension_isεNash_iff
    (unprofitable : setup.FailuresUnprofitable parameter utility) (turns : Nat) (ε : ℝ) :
    IsεNash (setup.abstractModel.toBehavioralGameForm (instructionCount setup.program + 1))
        (fun final who => (setup.terminalConfig? final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε abstract ↔
      IsεNash (ledgerGame setup deps duration leaks builder horizon)
        (setup.graphConfigPayoff deps parameter utility) ε
        (prefixClients setup deps duration leaks bound turns target) := by
  refine ⟨fun equilibrium => ?_, isεNash_of_ledger_compileAbstractExtension setup deps duration
    leaks builder bound timely relaxed wellFormed meets parameter utility abstract target
      agrees
    finite bounded turns ε⟩
  obtain ⟨value, valueBounded, charge⟩ := unprofitable.exists_charge setup bounded
  have netNash := ledger_compileAbstractExtension_isεNash_of_charge (turns := turns) setup deps
    relaxed finite wellFormed id charge abstract target agrees ε
    (charge.abstract_isεNash finite wellFormed equilibrium) duration leaks builder bound timely
    meets
  have reading (who : Player) (law : PMF (compiledGraph setup deps).Config) :
      PayoffIntegrable law (initialReading setup deps (value · who)) := by
    obtain ⟨limit, inside⟩ := valueBounded who
    refine payoffIntegrable_of_bounded law (C := max limit 0) _ fun config => ?_
    unfold initialReading
    split
    · exact (inside _).trans (le_max_left _ _)
    · exact abs_zero.trans_le (le_max_right _ _)
  refine (isεNash_iff_of_expect_sub (fun who => expect setup.initialDistribution (value · who))
    (fun _ who => ?_) (fun _ who =>
      ledger_payoff_integrable setup deps parameter utility bounded who _) ?_).mp netNash
  · obtain ⟨limit, _, inside⟩ := setup.graphConfigPayoff_abs_bound deps id charge who
    exact payoffIntegrable_of_bounded _ _ inside
  · intro players who
    rw [← expect_ledger_initialState setup deps duration leaks builder bound timely players
      (value · who)]
    refine Eq.trans ?_ (expect_sub
      (ledger_payoff_integrable setup deps parameter utility bounded who _) (reading who _))
    congr 1
    funext config
    unfold graphConfigPayoff initialReading
    split
    · rfl
    · exact (sub_zero 0).symm

omit initialFinite in
include wellFormed in
/-- The forfeit changes no abstract law of terminal configuration and payoffs. -/
theorem abstractConfigPayoffLaw_forfeit (forfeit : ℝ) :
    setup.abstractConfigPayoffLaw parameter (forfeitUtility setup.program forfeit utility)
        abstract = setup.abstractConfigPayoffLaw parameter utility abstract :=
  congrArg (fun payoff : setup.abstractProtocol.History → Player → ℝ =>
    (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
      (fun final : setup.abstractProtocol.History =>
        (setup.terminalConfig? final.state, payoff final)))
    (setup.forfeitUtility_of_abstract_terminalConfig wellFormed parameter utility forfeit)

include relaxed wellFormed timely meets agrees finite in
/-- With a forfeit covering the utility spread, the clients keep the abstract Nash error against all
raw ledger policies, finish without disqualifications or failed reveals, and keep the abstract joint
law of the ranked terminal configuration and payoffs. -/
theorem ledger_compileAbstractExtension_implements (turns : Nat) (forfeit : ℝ)
    (range : ∀ high low who, utility high who - utility low who ≤ forfeit) (ε : ℝ)
    (equilibrium : IsεNash (setup.abstractModel.toBehavioralGameForm
      (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε abstract) :
    let app := ledgerApplication setup deps duration leaks
    (ledgerNashProblem setup deps parameter (forfeitUtility setup.program forfeit utility) duration
      leaks builder horizon ε).Implements
        (setup.abstractConfigPayoffLaw parameter utility abstract)
        (fun candidate => candidate = prefixClients setup deps duration leaks bound turns target ∧
          ∀ final ∈ (app.roundsFrom (ledgerInitialDistribution setup deps) builder candidate
            horizon).support,
            final.application.config.cut.Terminal ∧ final.application.config.disqualified = ∅ ∧
              ∃ terminal, rankedSourceConfig? setup deps duration leaks (app.finished final) =
                some terminal ∧ ∀ who,
                  failedReveals setup.program who (publicOutcome setup.program terminal) = 0) := by
  intro app
  have same := setup.forfeitUtility_of_abstract_terminalConfig wellFormed parameter utility forfeit
  have distribution := ledger_compileAbstractExtension_payoff_distribution setup deps duration leaks
    builder bound timely relaxed wellFormed meets parameter
    (forfeitUtility setup.program forfeit utility) abstract target agrees turns
  exact ⟨_, ⟨rfl, distribution.1⟩, distribution.2.trans
      (abstractConfigPayoffLaw_forfeit setup wellFormed parameter utility abstract forfeit),
    (ledger_compileAbstractExtension_isεNash_iff setup deps duration leaks builder bound timely
      relaxed wellFormed meets parameter _ abstract target agrees finite
      (setup.forfeitUtility_bounded range) (setup.failuresUnprofitable_of_forfeit parameter range)
      turns ε).mp (same ▸ equilibrium)⟩

end Vegas
