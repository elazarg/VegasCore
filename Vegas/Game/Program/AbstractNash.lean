module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AbstractPreservation
public import Vegas.Game.Program.AbstractProfile
public import GameTheoryExtensions.Analysis.UtilityComparison
public import GameTheoryExtensions.Analysis.Protocol.Decisions.RetainedDeviation

@[expose] public section

/-! # Nash correspondence between abstract play and play with disqualifications

Disqualifications are unprofitable when a player that is disqualified receives no more than
it would in any completed abstract play from the same initial state. Under this
condition an abstract profile and each of its source extensions have the same
Nash error, for one utility on both sides. The condition concerns the declared
payoffs only: failure payouts, disqualification transfers, a forfeit and a fixed disqualification
utility are all ways to meet it. The source extension has the abstract joint terminal
configuration/payoff law, with no disqualification or failed reveal.

The retained-deviation theorem compares a source deviation with its law
conditioned on actions of the abstract game. Every reached history outside the abstract
game carries the deviator's owed failure. Actual trace provenance makes that
owner be disqualified at every terminal continuation. The initial draw has the
same law under every profile, so subtracting a value fixed by the draw changes no
gain from deviating, and payoffs are compared for each initial state separately.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable (setup : Setup (Player := Player) (L := L))

/-- The deviator's debt is absorbing in the source model. -/
theorem owesFailure_localStep (admission : AdmissionRules setup.program) (who : Player)
    (history : (setup.disqualificationProtocol admission).History)
    (choices : ∀ i, (setup.disqualificationModel admission).Choice i
      ((setup.disqualificationModel admission).infoOf i
        history.trace))
    (next : (setup.disqualificationProtocol admission).History)
    (indebted : setup.OwesFailureState who history.state)
    (reached : next ∈ ((setup.disqualificationModel
      admission).localStep history choices).support) :
    setup.OwesFailureState who next.state := by
  by_cases stopped : (setup.disqualificationProtocol
      admission).terminal history.state
  · simp only [InformationModel.localStep, dite_eq_left_of_eq_true (eq_true stopped),
      PMF.mem_support_pure_iff] at reached
    exact reached ▸ indebted
  · simp only [InformationModel.localStep, dite_eq_right_of_eq_false (eq_false stopped),
      PMF.mem_support_bindOnSupport_iff, PMF.mem_support_pure_iff] at reached
    obtain ⟨target, realized, rfl⟩ := reached
    exact setup.owesFailureState_step who _ history.state _ _ target indebted realized

/-- An additional choice of the deviator from an abstract history leaves it
indebted. -/
theorem owesFailure_of_extra (admission : AdmissionRules setup.program)
    (wellFormed : setup.WellFormed) (who : Player)
    (original : setup.abstractProtocol.History)
    (choices : ∀ i, (setup.disqualificationModel admission).Choice i
      ((setup.disqualificationModel admission).infoOf i
        ((setup.abstractRestriction admission).history
          original).trace))
    (next : (setup.disqualificationProtocol admission).History)
    (running : ¬ setup.abstractProtocol.terminal original.state)
    (extra : choices who ∉ Set.range ((setup.abstractRestriction admission).choiceAt who original))
    (reached : next ∈ ((setup.disqualificationModel
      admission).localStep
        ((setup.abstractRestriction admission).history
          original) choices).support) :
    setup.OwesFailureState who next.state := by
  obtain ⟨action, spelled, missing⟩ :=
    (setup.disqualificationModel admission).menuRestriction_extraAt
      setup.abstractMenu (setup.offeredMenu_adequate false admission)
      (setup.offeredMenu_subset false
        admission) who original
      (choices who) extra
  have running' : ¬ (setup.disqualificationProtocol admission).terminal
      ((setup.abstractRestriction admission).history
        original).state := running
  simp only [InformationModel.localStep, dite_eq_right_of_eq_false (eq_false running'),
    PMF.mem_support_bindOnSupport_iff, PMF.mem_support_pure_iff] at reached
  obtain ⟨target, realized, rfl⟩ := reached
  have view : (setup.disqualificationModel admission).infoOf who
      (restrictAvailable.trace (E := setup.disqualificationProtocol admission)
        (included := setup.offeredAvailable_subset false admission)
        (progress := setup.offeredProgress false admission) original.trace) =
          setup.protocolObserve who original.state := setup.protocol_info admission who _
  rw [view] at missing
  exact setup.owesFailureState_of_deviation admission who
    (setup.regularState_trace wellFormed original.trace)
    _ _ spelled missing target realized

/-- A player that is disqualified, and so failed a reveal, receives at most its payoff in
every completed abstract play from the same initial state. -/
def DisqualificationUnprofitable (admission : AdmissionRules setup.program) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) : Prop :=
  ∀ (failing : (setup.disqualificationProtocol admission).History)
    (completing : setup.abstractProtocol.History) failed completed,
    setup.terminalConfig? failing.state = some failed →
    setup.terminalConfig? completing.state = some completed →
    initialState setup.program failed.state = initialState setup.program completed.state →
    ∀ who ∈ failed.disqualified,
      1 ≤ failedReveals setup.program who (publicOutcome setup.program failed) →
      utility (setup.parameterOutcome parameter failed) who ≤
        utility (setup.parameterOutcome parameter completed) who

private theorem exists_separating {lower upper : Set ℝ} (finiteLower : lower.Finite)
    (finiteUpper : upper.Finite) (ordered : ∀ low ∈ lower, ∀ high ∈ upper, low ≤ high) :
    ∃ value, (∀ low ∈ lower, low ≤ value) ∧ ∀ high ∈ upper, value ≤ high := by
  by_cases nonempty : lower.Nonempty
  · exact ⟨sSup lower, fun _ member => le_csSup finiteLower.bddAbove member,
      fun high member => csSup_le nonempty fun low below => ordered low below high member⟩
  · exact ⟨sInf upper, fun low member => (nonempty ⟨low, member⟩).elim,
      fun _ member => csInf_le finiteUpper.bddBelow member⟩

/-- The terminal utility of a history, zero before play completes. -/
private def configUtility {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (state : setup.ProtocolState) (who : Player) : ℝ :=
  (setup.terminalConfig? state).elim 0
    (fun terminal => utility (setup.parameterOutcome parameter terminal) who)

/-- A value fixed by the initial draw, zero before play completes. -/
def drawValue (value : State L setup.context → Player → ℝ) (state : setup.ProtocolState)
    (who : Player) : ℝ :=
  (setup.terminalConfig? state).elim 0
    (fun terminal => value (initialState setup.program terminal.state) who)

/-- The initial draw keeps its law under every source profile. -/
theorem expect_drawValue [Finite Player] (admission : AdmissionRules setup.program)
    (value : State L setup.context → Player → ℝ) (who : Player)
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature) :
    expect ((setup.disqualificationModel admission).runBehavioral profile
        (instructionCount setup.program + 1))
      (fun final => setup.drawValue value final.state who) =
      expect setup.initialDistribution (value · who) := by
  let draw := fun output : Option (Config Player L setup.program.terminalCtx) =>
    output.elim 0 (fun terminal => value (initialState setup.program terminal.state) who)
  have read : ((setup.disqualificationModel admission).runBehavioral profile
      (instructionCount setup.program + 1)).map
        (fun final => setup.terminalConfig? final.state) =
      (setup.run (setup.decodeBehavioralProfile admission profile)).map some :=
    setup.runBehavioralFrom_terminalConfig admission profile (instructionCount setup.program + 1)
      (setup.disqualificationProtocol admission).initHistory (Nat.le_refl _)
  have drawn : (setup.run (setup.decodeBehavioralProfile admission profile)).map
      (fun terminal => initialState setup.program terminal.state) = setup.initialDistribution := by
    rw [run, PMF.map_bind]
    calc
      _ = setup.initialDistribution.bind PMF.pure := by
        apply bind_congr_on_support _
        intro initial _
        exact (map_congr_on_support _ fun terminal reached =>
          initialState_runFrom setup.program _ (Config.initial initial) terminal reached).trans
            (PMF.map_const _ _)
      _ = _ := PMF.bind_pure _
  calc
    _ = expect (((setup.disqualificationModel admission).runBehavioral profile
          (instructionCount setup.program + 1)).map
            (fun final => setup.terminalConfig? final.state)) draw := (expect_map _ _ _).symm
    _ = expect ((setup.run (setup.decodeBehavioralProfile admission profile)).map
          (fun terminal => initialState setup.program terminal.state)) (value · who) := by
        rw [read, expect_map, expect_map]
        rfl
    _ = _ := by rw [drawn]

/-- The initial draw keeps its law under every abstract profile. -/
theorem expect_abstract_drawValue [Finite Player]
    (value : State L setup.context → Player → ℝ) (who : Player)
    (profile : Profile setup.abstractModel.behavioralSignature) :
    expect (setup.abstractModel.runBehavioral profile (instructionCount setup.program + 1))
      (fun final => setup.drawValue value final.state who) =
      expect setup.initialDistribution (value · who) := by
  let admission := AdmissionRules.full setup.program
  have law := (setup.abstractRestriction admission).initialized_law profile _
    (setup.abstractSourceProfile_extends admission profile) (instructionCount setup.program + 1)
  have drawn := setup.expect_drawValue admission value who
    (setup.abstractSourceProfile admission profile)
  rw [← law, expect_map] at drawn
  exact drawn

/-- A Nash error of a source extension is one of the abstract profile. Disqualifications may be
profitable. -/
theorem isεNash_of_abstract_extension [Finite Player]
    (admission : AdmissionRules setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) (ε : ℝ)
    (equilibrium : IsεNash ((setup.disqualificationModel admission).toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε target) :
    IsεNash (setup.abstractModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε abstract := by
  classical
  have : Finite (setup.disqualificationProtocol admission).History := setup.finite_history finite _
  have : Finite setup.abstractProtocol.History :=
    Finite.of_injective _ (setup.abstractRestriction admission).history.injective
  have : Finite (setup.abstractModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  have : Finite ((setup.disqualificationModel admission).toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome :=
    setup.finite_history finite _
  exact (setup.abstractRestriction admission).isεNash_of_extension abstract target agrees _ _ ε
    equilibrium

/-- **Nash correspondence for unprofitable disqualifications.** In a well-formed setup whose
disqualifications are unprofitable, an abstract profile is an `ε`-Nash equilibrium exactly when
its source extension is one, for the same utility and under any admission rule. -/
theorem abstract_isεNash_iff_of_disqualificationUnprofitable [Finite Player]
    (admission : AdmissionRules setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (unprofitable : setup.DisqualificationUnprofitable admission parameter utility)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) (ε : ℝ) :
    IsεNash (setup.abstractModel.toBehavioralGameForm (instructionCount setup.program + 1))
        (fun final who => (setup.terminalConfig? final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε abstract ↔
      IsεNash ((setup.disqualificationModel admission).toBehavioralGameForm
          (instructionCount setup.program + 1))
        (fun final who => (setup.terminalConfig? final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε target := by
  classical
  have : Finite (setup.disqualificationProtocol admission).History := setup.finite_history finite _
  have : Finite setup.abstractProtocol.History :=
    Finite.of_injective _ (setup.abstractRestriction admission).history.injective
  have : Finite (setup.abstractModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  have : Finite ((setup.disqualificationModel admission).toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome :=
    setup.finite_history finite _
  constructor
  · intro equilibrium
    have separated : ∀ initial who, ∃ value : ℝ,
        (∀ (failing : (setup.disqualificationProtocol admission).History) failed,
          setup.terminalConfig? failing.state = some failed →
          initialState setup.program failed.state = initial → who ∈ failed.disqualified →
          1 ≤ failedReveals setup.program who (publicOutcome setup.program failed) →
          utility (setup.parameterOutcome parameter failed) who ≤ value) ∧
        ∀ (completing : setup.abstractProtocol.History) completed,
          setup.terminalConfig? completing.state = some completed →
          initialState setup.program completed.state = initial →
          value ≤ utility (setup.parameterOutcome parameter completed) who := by
      intro initial who
      let lower := {payoff | ∃ (failing : (setup.disqualificationProtocol admission).History)
        (failed : _), setup.terminalConfig? failing.state = some failed ∧
        initialState setup.program failed.state = initial ∧ who ∈ failed.disqualified ∧
        1 ≤ failedReveals setup.program who (publicOutcome setup.program failed) ∧
        setup.configUtility parameter utility failing.state who = payoff}
      let upper := {payoff | ∃ (completing : setup.abstractProtocol.History) (completed : _),
        setup.terminalConfig? completing.state = some completed ∧
        initialState setup.program completed.state = initial ∧
        setup.configUtility parameter utility completing.state who = payoff}
      have finiteLower : lower.Finite :=
        (Set.finite_range fun final : (setup.disqualificationProtocol admission).History =>
          setup.configUtility parameter utility final.state who).subset (by
            rintro _ ⟨failing, _, _, _, _, _, rfl⟩
            exact ⟨failing, rfl⟩)
      have finiteUpper : upper.Finite :=
        (Set.finite_range fun final : setup.abstractProtocol.History =>
          setup.configUtility parameter utility final.state who).subset (by
            rintro _ ⟨completing, _, _, _, rfl⟩
            exact ⟨completing, rfl⟩)
      obtain ⟨value, above, below⟩ := exists_separating finiteLower finiteUpper (by
        rintro _ ⟨failing, failed, read, start, disqualified, count, rfl⟩ _
          ⟨completing, completed, readCompleted, startCompleted, rfl⟩
        simp only [configUtility, read, readCompleted, Option.elim_some]
        exact unprofitable failing completing failed completed read readCompleted
          (start.trans startCompleted.symm) who disqualified count)
      refine ⟨value, fun failing failed read start disqualified count => ?_,
        fun completing completed read start => ?_⟩
      · have bound := above _ ⟨failing, failed, read, start, disqualified, count, rfl⟩
        simpa only [configUtility, read, Option.elim_some] using bound
      · have bound := below _ ⟨completing, completed, read, start, rfl⟩
        simpa only [configUtility, read, Option.elim_some] using bound
    choose value above below using separated
    let net := fun (state : setup.ProtocolState) (who : Player) =>
      setup.configUtility parameter utility state who - setup.drawValue value state who
    have netAbstract : IsεNash (setup.abstractModel.toBehavioralGameForm
        (instructionCount setup.program + 1)) (fun final who => net final.state who) ε
          abstract := by
      refine (isεNash_iff_of_expect_sub
        (fun who => expect setup.initialDistribution (value · who))
        (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
        ?_).mpr equilibrium
      intro profile who
      rw [← setup.expect_abstract_drawValue value who profile]
      exact expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    have netTarget : IsεNash ((setup.disqualificationModel admission).toBehavioralGameForm
        (instructionCount setup.program + 1)) (fun final who => net final.state who) ε target := by
      apply (setup.abstractRestriction admission).isεNash_extends_of_debt
        (setup.protocol_bounded _)
        ((setup.disqualificationModel admission).menuRestriction_reflecting setup.abstractMenu
          (setup.offeredMenu_adequate false admission) (setup.offeredMenu_subset false admission))
        abstract target agrees (fun who => setup.OwesFailureState who)
        (fun who => setup.owesFailure_localStep admission who)
        (fun who original choices next running _ extra reached =>
          setup.owesFailure_of_extra admission wellFormed who original choices next running extra
            reached)
        (fun final who => net final.state who) (fun final who => net final.state who)
        (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
        (fun _ _ => rfl) ?_ ε netAbstract
      intro who indebted history owing stopped abstractStopped
      obtain ⟨completed, completedRead⟩ :=
        setup.exists_terminalConfig_of_terminal admission abstractStopped
      have upper : 0 ≤ net history.state who := by
        simp only [net, configUtility, drawValue, completedRead, Option.elim_some]
        exact sub_nonneg.mpr (below _ who history completed completedRead rfl)
      refine le_trans ?_ upper
      cases finalState : indebted.state with
      | none =>
          rw [finalState] at owing
          exact owing.elim
      | some state =>
          rw [finalState] at owing stopped
          obtain ⟨failed, read⟩ :=
            ProtocolState.exists_terminalConfig_of_terminal setup.program state stopped
          have trace := indebted.trace
          rw [finalState] at trace
          have disqualified := setup.disqualified_of_owesFailure_trace admission trace who owing
              read
          have failedRead : setup.terminalConfig? indebted.state = some failed := by
            rw [finalState]
            exact read
          rw [← finalState]
          simp only [net, configUtility, drawValue, failedRead, Option.elim_some]
          exact sub_nonpos.mpr (above _ who indebted failed failedRead rfl disqualified
            (ProtocolState.failedReveals_pos_of_owesFailure who setup.program state owing read))
    refine (isεNash_iff_of_expect_sub
      (fun who => expect setup.initialDistribution (value · who))
      (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
      ?_).mp netTarget
    intro profile who
    rw [← setup.expect_drawValue admission value who profile]
    exact expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  · exact setup.isεNash_of_abstract_extension admission finite parameter utility abstract target
      agrees ε

/-- A source extension keeps the joint law of terminal configuration and payoff of the
abstract profile. No equilibrium or payoff condition is needed. -/
theorem abstract_extension_distribution [Finite Player]
    (admission : AdmissionRules setup.program) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) :
    ((setup.disqualificationModel admission).runBehavioral target
        (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state,
          fun who => (setup.terminalConfig? final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) =
      (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state,
          fun who => (setup.terminalConfig? final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  rw [← (setup.abstractRestriction admission).initialized_law abstract target agrees
    (instructionCount setup.program + 1), PMF.map_comp]
  rfl

/-- No player is disqualified and no reveal fails when a source extension of abstract play is
followed. -/
theorem abstract_extension_clean [Finite Player] (admission : AdmissionRules setup.program)
    (wellFormed : setup.WellFormed)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) :
    ∀ final ∈ ((setup.disqualificationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).support,
      ∀ terminal, setup.terminalConfig? final.state = some terminal →
        terminal.disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  intro final reached terminal read
  rw [← (setup.abstractRestriction admission).initialized_law abstract target agrees
    (instructionCount setup.program + 1), PMF.support_map] at reached
  obtain ⟨abstractFinal, _, rfl⟩ := reached
  have known := setup.regularState_trace wellFormed abstractFinal.trace
  exact ⟨Finset.eq_empty_iff_forall_notMem.mpr fun who =>
      setup.not_disqualified_of_regularState known who read,
    fun who => setup.failedReveals_eq_zero_of_regularState known who read⟩

/-- The forfeit is zero on completed abstract play. -/
theorem forfeitUtility_of_abstract (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (completing : setup.abstractProtocol.History) {completed}
    (read : setup.terminalConfig? completing.state = some completed) (who : Player) :
    forfeitUtility setup.program forfeit utility (setup.parameterOutcome parameter completed) who =
      utility (setup.parameterOutcome parameter completed) who := by
  have zero := setup.failedReveals_eq_zero_of_regularState
    (setup.regularState_trace wellFormed completing.trace) who read
  simp only [forfeitUtility, parameterOutcome] at zero ⊢
  simp [zero]

/-- The forfeit changes no abstract payoff. -/
theorem forfeitUtility_of_abstract_terminalConfig (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ) :
    (fun (final : setup.abstractProtocol.History) (who : Player) =>
      (setup.terminalConfig? final.state).elim 0 (fun state => forfeitUtility setup.program
        forfeit utility (setup.parameterOutcome parameter state) who)) =
      fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who) := by
  funext final who
  cases read : setup.terminalConfig? final.state with
  | none => rfl
  | some completed =>
      exact setup.forfeitUtility_of_abstract wellFormed parameter utility forfeit final read who

/-- A forfeit covering the spread of terminal payoffs makes disqualifications unprofitable. -/
theorem disqualificationUnprofitable_of_spread (admission : AdmissionRules setup.program)
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (range : ∀ (failing : (setup.disqualificationProtocol admission).History)
      (completing : setup.abstractProtocol.History) failed completed,
      setup.terminalConfig? failing.state = some failed →
      setup.terminalConfig? completing.state = some completed →
      initialState setup.program failed.state = initialState setup.program completed.state →
      ∀ who ∈ failed.disqualified, utility (setup.parameterOutcome parameter failed) who -
        utility (setup.parameterOutcome parameter completed) who ≤ forfeit)
    (nonnegative : Player → 0 ≤ forfeit) :
    setup.DisqualificationUnprofitable admission parameter
      (forfeitUtility setup.program forfeit utility) := by
  intro failing completing failed completed read readCompleted start who disqualified count
  rw [setup.forfeitUtility_of_abstract wellFormed parameter utility forfeit completing
    readCompleted who]
  have spread := range failing completing failed completed read readCompleted start who disqualified
  have one : (1 : ℝ) ≤ failedReveals setup.program who
      (setup.parameterOutcome parameter failed).2 := Nat.one_le_cast.mpr count
  have := nonnegative who
  simp only [forfeitUtility]
  nlinarith

/-- A fixed disqualification utility no larger than any completed abstract payoff makes
disqualifications unprofitable. -/
theorem disqualificationUnprofitable_of_disqualifiedPayoff (admission : AdmissionRules
    setup.program) (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (below : ∀ (completing : setup.abstractProtocol.History) completed,
      setup.terminalConfig? completing.state = some completed →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter completed) who) :
    setup.DisqualificationUnprofitable admission parameter
      (disqualificationUtility setup.program disqualifiedPayoff utility) := by
  intro _ completing failed completed _ readCompleted _ who disqualified _
  rw [disqualificationUtility_of_disqualified (outcome := setup.parameterOutcome parameter failed)
      setup.program disqualifiedPayoff utility disqualified,
    disqualificationUtility_of_not_disqualified
      (outcome := setup.parameterOutcome parameter completed)
      setup.program disqualifiedPayoff utility (setup.not_disqualified_of_regularState
        (setup.regularState_trace wellFormed completing.trace) who readCompleted)]
  exact below completing completed readCompleted who

/-- **Approximate Nash preservation for the abstract game.** For a well-formed
setup with any admission rule, finite commitment payload types
and a finite initial law, and a
forfeit no smaller than the payoff range, every source profile that extends an
`ε`-Nash equilibrium of the abstract game is an `ε`-Nash equilibrium of the
game with disqualification under the forfeit pass, with the same `ε`. It has the abstract joint
law of terminal store and payoff, and no reveal fails on any history it
reaches. -/
theorem abstract_forfeit_isεNash_preserved [Finite Player]
    (admission : AdmissionRules setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (forfeit : ℝ)
    (range : setup.TerminalPayoffSpread admission
      parameter utility forfeit)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile
      (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) (ε : ℝ)
    (equilibrium : IsεNash (setup.abstractModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε abstract) :
    IsεNash ((setup.disqualificationModel
        admission).toBehavioralGameForm
          (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => forfeitUtility setup.program forfeit utility
          (setup.parameterOutcome parameter state) who)) ε target ∧
    (∀ final ∈ ((setup.disqualificationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).support,
      ∀ terminal, setup.terminalConfig? final.state = some terminal →
        ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
    ((setup.disqualificationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state,
          fun who => (setup.terminalConfig? final.state).elim 0
            (fun state => forfeitUtility setup.program forfeit utility
              (setup.parameterOutcome parameter state) who))) =
      (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state,
          fun who => (setup.terminalConfig? final.state).elim 0
            (fun state => utility (setup.parameterOutcome parameter state) who))) := by
  have same := setup.forfeitUtility_of_abstract_terminalConfig wellFormed parameter utility forfeit
  have unprofitable : setup.DisqualificationUnprofitable admission parameter
      (forfeitUtility setup.program forfeit utility) := by
    intro failing completing failed completed read readCompleted
    have stopped {state : setup.ProtocolState} {terminal}
        (read : setup.terminalConfig? state = some terminal) :
        (setup.disqualificationProtocol admission).terminal state :=
      setup.terminal_of_terminalConfig admission read
    have nonnegative := range failing failing (stopped read) (stopped read)
    refine setup.disqualificationUnprofitable_of_spread admission wellFormed parameter utility
      forfeit
      (fun first last final ending readFinal readEnding _ who _ => ?_)
      (fun who => ?_) failing completing failed completed read readCompleted
    · have spread := range first ((setup.abstractRestriction admission).history last)
        (stopped readFinal) (stopped readEnding) who
      have readLast : setup.terminalConfig?
          ((setup.abstractRestriction admission).history last).state = some ending := readEnding
      simpa only [readFinal, readLast, Option.elim_some] using spread
    · simpa only [sub_self] using nonnegative who
  have correspondence := setup.abstract_isεNash_iff_of_disqualificationUnprofitable admission finite
    wellFormed parameter _ unprofitable abstract target agrees ε
  have law := setup.abstract_extension_distribution admission parameter
    (forfeitUtility setup.program forfeit utility) abstract target agrees
  refine ⟨correspondence.mp (same ▸ equilibrium), fun final reached terminal read who =>
    (setup.abstract_extension_clean admission wellFormed abstract target agrees final reached
      terminal read).2 who, law.trans ?_⟩
  exact congrArg (fun payoff : setup.abstractProtocol.History → Player → ℝ =>
    (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
      (fun final => (setup.terminalConfig? final.state, payoff final))) same

/-- Every source profile extending an abstract ε-Nash equilibrium is an ε-Nash
source profile with fixed disqualification utility, under any admission rule.
The disqualification utility is compared only with abstract terminal configurations; equilibrium
paths preserve the joint terminal configuration/payoff law and have no disqualifications
or failed reveals. -/
theorem abstract_isεNash_preserved [Finite Player]
    (admission : AdmissionRules setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (below : ∀ (final : setup.abstractProtocol.History) terminal,
      setup.terminalConfig? final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile
      (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target) (ε : ℝ)
    (equilibrium : IsεNash (setup.abstractModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε abstract) :
    IsεNash ((setup.disqualificationModel
        admission).toBehavioralGameForm
          (instructionCount setup.program + 1))
      (fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => disqualificationUtility setup.program disqualifiedPayoff utility
          (setup.parameterOutcome parameter state) who)) ε target ∧
    (∀ final ∈ ((setup.disqualificationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).support,
      ∀ terminal, setup.terminalConfig? final.state = some terminal →
        terminal.disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
    ((setup.disqualificationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state,
          fun who => (setup.terminalConfig? final.state).elim 0
            (fun state => disqualificationUtility setup.program disqualifiedPayoff utility
              (setup.parameterOutcome parameter state) who))) =
      (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
        (fun final => (setup.terminalConfig? final.state,
          fun who => (setup.terminalConfig? final.state).elim 0
            (fun state => utility (setup.parameterOutcome parameter state) who))) := by
  have same : (fun (final : setup.abstractProtocol.History) (who : Player) =>
      (setup.terminalConfig? final.state).elim 0 (fun state => disqualificationUtility setup.program
        disqualifiedPayoff utility (setup.parameterOutcome parameter state) who)) =
      fun final who => (setup.terminalConfig? final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who) := by
    funext final who
    cases read : setup.terminalConfig? final.state with
    | none => rfl
    | some completed =>
        exact disqualificationUtility_of_not_disqualified setup.program disqualifiedPayoff utility
          (setup.not_disqualified_of_regularState
            (setup.regularState_trace wellFormed final.trace) who read)
  have correspondence := setup.abstract_isεNash_iff_of_disqualificationUnprofitable admission finite
    wellFormed parameter _ (setup.disqualificationUnprofitable_of_disqualifiedPayoff admission
      wellFormed parameter
      utility disqualifiedPayoff below) abstract target agrees ε
  have law := setup.abstract_extension_distribution admission parameter
    (disqualificationUtility setup.program disqualifiedPayoff utility) abstract target agrees
  refine ⟨correspondence.mp (same ▸ equilibrium),
    setup.abstract_extension_clean admission wellFormed abstract target agrees, law.trans ?_⟩
  exact congrArg (fun payoff : setup.abstractProtocol.History → Player → ℝ =>
    (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
      (fun final => (setup.terminalConfig? final.state, payoff final))) same

end Vegas.SourceProgram.Setup
