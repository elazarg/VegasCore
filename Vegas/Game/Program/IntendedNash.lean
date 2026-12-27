module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.IntendedPreservation
public import Vegas.Game.Program.IntendedProfile
public import GameTheoryExtensions.Analysis.UtilityComparison
public import GameTheoryExtensions.Analysis.Protocol.Decisions.RetainedDeviation

@[expose] public section

/-! # Nash correspondence between intended play and play with disqualifications

Disqualifications are unprofitable when a player that is disqualified receives no more than
it would in any completed intended play from the same initial state. Under this
condition an intended profile and each of its source extensions have the same
Nash error, for one utility on both sides. The condition concerns the declared
payoffs only: failure payouts, exit transfers, a forfeit and a fixed exit utility
are all ways to meet it. The source extension has the intended joint
readout/payoff law, with no disqualification or failed reveal.

The retained-deviation theorem compares a source deviation with its law
conditioned on intended actions. Every reached history outside the intended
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
theorem owesFailure_localStep (admission : CommitmentInterface setup.program) (who : Player)
    (history : (setup.executionProtocol admission).History)
    (choices : ∀ i, (setup.informationModel admission).Choice i
      ((setup.informationModel admission).infoOf i
        history.trace))
    (next : (setup.executionProtocol admission).History)
    (indebted : setup.OwesFailureState who history.state)
    (reached : next ∈ ((setup.informationModel
      admission).localStep history choices).support) :
    setup.OwesFailureState who next.state := by
  by_cases stopped : (setup.executionProtocol
      admission).terminal history.state
  · simp only [InformationModel.localStep, dite_eq_left_of_eq_true (eq_true stopped),
      PMF.mem_support_pure_iff] at reached
    exact reached ▸ indebted
  · simp only [InformationModel.localStep, dite_eq_right_of_eq_false (eq_false stopped),
      PMF.mem_support_bindOnSupport_iff, PMF.mem_support_pure_iff] at reached
    obtain ⟨target, realized, rfl⟩ := reached
    exact setup.owesFailureState_step who _ history.state _ _ target indebted realized

/-- An additional choice of the deviator from an intended history leaves it
indebted. -/
theorem owesFailure_of_extra (admission : CommitmentInterface setup.program)
    (wellFormed : setup.WellFormed) (who : Player)
    (original : setup.intendedProtocol.History)
    (choices : ∀ i, (setup.informationModel admission).Choice i
      ((setup.informationModel admission).infoOf i
        ((setup.intendedRestriction admission).history
          original).trace))
    (next : (setup.executionProtocol admission).History)
    (running : ¬ setup.intendedProtocol.terminal original.state)
    (extra : choices who ∉ Set.range ((setup.intendedRestriction admission).choiceAt who original))
    (reached : next ∈ ((setup.informationModel
      admission).localStep
        ((setup.intendedRestriction admission).history
          original) choices).support) :
    setup.OwesFailureState who next.state := by
  obtain ⟨action, spelled, missing⟩ :=
    (setup.informationModel admission).menuRestriction_extraAt
      setup.intendedMenu (setup.offeredMenu_adequate false admission)
      (setup.offeredMenu_subset false
        admission) who original
      (choices who) extra
  have running' : ¬ (setup.executionProtocol admission).terminal
      ((setup.intendedRestriction admission).history
        original).state := running
  simp only [InformationModel.localStep, dite_eq_right_of_eq_false (eq_false running'),
    PMF.mem_support_bindOnSupport_iff, PMF.mem_support_pure_iff] at reached
  obtain ⟨target, realized, rfl⟩ := reached
  have view : (setup.informationModel admission).infoOf who
      (restrictAvailable.trace (E := setup.executionProtocol admission)
        (included := setup.offeredAvailable_subset false admission)
        (progress := setup.offeredProgress false admission) original.trace) =
          setup.protocolObserve who original.state := setup.protocol_info admission who _
  rw [view] at missing
  exact setup.owesFailureState_of_deviation admission who
    (setup.intendedState_trace wellFormed original.trace)
    _ _ spelled missing target realized

/-- A player that is disqualified, and so failed a reveal, receives at most its payoff in
every completed intended play from the same initial state. -/
def DisqualificationUnprofitable (admission : CommitmentInterface setup.program) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) : Prop :=
  ∀ (failing : (setup.executionProtocol admission).History)
    (completing : setup.intendedProtocol.History) failed completed,
    setup.protocolReadout failing.state = some failed →
    setup.protocolReadout completing.state = some completed →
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
private def readoutUtility {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (state : setup.ProtocolState) (who : Player) : ℝ :=
  (setup.protocolReadout state).elim 0
    (fun terminal => utility (setup.parameterOutcome parameter terminal) who)

/-- A value fixed by the initial draw, zero before play completes. -/
def drawValue (value : State L setup.context → Player → ℝ) (state : setup.ProtocolState)
    (who : Player) : ℝ :=
  (setup.protocolReadout state).elim 0
    (fun terminal => value (initialState setup.program terminal.state) who)

/-- The initial draw keeps its law under every source profile. -/
theorem expect_drawValue [Finite Player] (admission : CommitmentInterface setup.program)
    (value : State L setup.context → Player → ℝ) (who : Player)
    (profile : Profile (setup.informationModel admission).behavioralSignature) :
    expect ((setup.informationModel admission).runBehavioral profile
        (instructionCount setup.program + 1))
      (fun final => setup.drawValue value final.state who) =
      expect setup.initialDistribution (value · who) := by
  let draw := fun output : Option (Config Player L setup.program.terminalCtx) =>
    output.elim 0 (fun terminal => value (initialState setup.program terminal.state) who)
  have readout : ((setup.informationModel admission).runBehavioral profile
      (instructionCount setup.program + 1)).map
        (fun final => setup.protocolReadout final.state) =
      (setup.run (setup.decodeBehavioralProfile admission profile)).map some :=
    setup.runBehavioralFrom_readout admission profile (instructionCount setup.program + 1)
      (setup.executionProtocol admission).initHistory (Nat.le_refl _)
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
    _ = expect (((setup.informationModel admission).runBehavioral profile
          (instructionCount setup.program + 1)).map
            (fun final => setup.protocolReadout final.state)) draw := (expect_map _ _ _).symm
    _ = expect ((setup.run (setup.decodeBehavioralProfile admission profile)).map
          (fun terminal => initialState setup.program terminal.state)) (value · who) := by
        rw [readout, expect_map, expect_map]
        rfl
    _ = _ := by rw [drawn]

/-- The initial draw keeps its law under every intended profile. -/
theorem expect_intended_drawValue [Finite Player]
    (value : State L setup.context → Player → ℝ) (who : Player)
    (profile : Profile setup.intendedModel.behavioralSignature) :
    expect (setup.intendedModel.runBehavioral profile (instructionCount setup.program + 1))
      (fun final => setup.drawValue value final.state who) =
      expect setup.initialDistribution (value · who) := by
  let admission := CommitmentInterface.forfeiture setup.program
  have law := (setup.intendedRestriction admission).initialized_law profile _
    (setup.intendedSourceProfile_extends admission profile) (instructionCount setup.program + 1)
  have drawn := setup.expect_drawValue admission value who
    (setup.intendedSourceProfile admission profile)
  rw [← law, expect_map] at drawn
  exact drawn

/-- A Nash error of a source extension is one of the intended profile. Disqualifications may be
profitable. -/
theorem isεNash_of_intended_extension [Finite Player]
    (admission : CommitmentInterface setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) (ε : ℝ)
    (equilibrium : IsεNash ((setup.informationModel admission).toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε target) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended := by
  classical
  have : Finite (setup.executionProtocol admission).History := setup.finite_history finite _
  have : Finite setup.intendedProtocol.History :=
    Finite.of_injective _ (setup.intendedRestriction admission).history.injective
  have : Finite (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  have : Finite ((setup.informationModel admission).toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome :=
    setup.finite_history finite _
  exact (setup.intendedRestriction admission).isεNash_of_extension intended target agrees _ _ ε
    equilibrium

/-- **Nash correspondence for unprofitable disqualifications.** In a well-formed setup whose
disqualifications are unprofitable, an intended profile is an `ε`-Nash equilibrium exactly when
its source extension is one, for the same utility and under any admission rule. -/
theorem intended_isεNash_iff_of_disqualificationUnprofitable [Finite Player]
    (admission : CommitmentInterface setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (unprofitable : setup.DisqualificationUnprofitable admission parameter utility)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) (ε : ℝ) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
        (fun final who => (setup.protocolReadout final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε intended ↔
      IsεNash ((setup.informationModel admission).toBehavioralGameForm
          (instructionCount setup.program + 1))
        (fun final who => (setup.protocolReadout final.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who)) ε target := by
  classical
  have : Finite (setup.executionProtocol admission).History := setup.finite_history finite _
  have : Finite setup.intendedProtocol.History :=
    Finite.of_injective _ (setup.intendedRestriction admission).history.injective
  have : Finite (setup.intendedModel.toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome := this
  have : Finite ((setup.informationModel admission).toBehavioralGameForm
      (instructionCount setup.program + 1)).sig.Outcome :=
    setup.finite_history finite _
  constructor
  · intro equilibrium
    have separated : ∀ initial who, ∃ value : ℝ,
        (∀ (failing : (setup.executionProtocol admission).History) failed,
          setup.protocolReadout failing.state = some failed →
          initialState setup.program failed.state = initial → who ∈ failed.disqualified →
          1 ≤ failedReveals setup.program who (publicOutcome setup.program failed) →
          utility (setup.parameterOutcome parameter failed) who ≤ value) ∧
        ∀ (completing : setup.intendedProtocol.History) completed,
          setup.protocolReadout completing.state = some completed →
          initialState setup.program completed.state = initial →
          value ≤ utility (setup.parameterOutcome parameter completed) who := by
      intro initial who
      let lower := {payoff | ∃ (failing : (setup.executionProtocol admission).History) (failed : _),
        setup.protocolReadout failing.state = some failed ∧
        initialState setup.program failed.state = initial ∧ who ∈ failed.disqualified ∧
        1 ≤ failedReveals setup.program who (publicOutcome setup.program failed) ∧
        setup.readoutUtility parameter utility failing.state who = payoff}
      let upper := {payoff | ∃ (completing : setup.intendedProtocol.History) (completed : _),
        setup.protocolReadout completing.state = some completed ∧
        initialState setup.program completed.state = initial ∧
        setup.readoutUtility parameter utility completing.state who = payoff}
      have finiteLower : lower.Finite :=
        (Set.finite_range fun final : (setup.executionProtocol admission).History =>
          setup.readoutUtility parameter utility final.state who).subset (by
            rintro _ ⟨failing, _, _, _, _, _, rfl⟩
            exact ⟨failing, rfl⟩)
      have finiteUpper : upper.Finite :=
        (Set.finite_range fun final : setup.intendedProtocol.History =>
          setup.readoutUtility parameter utility final.state who).subset (by
            rintro _ ⟨completing, _, _, _, rfl⟩
            exact ⟨completing, rfl⟩)
      obtain ⟨value, above, below⟩ := exists_separating finiteLower finiteUpper (by
        rintro _ ⟨failing, failed, read, start, disqualified, count, rfl⟩ _
          ⟨completing, completed, readCompleted, startCompleted, rfl⟩
        simp only [readoutUtility, read, readCompleted, Option.elim_some]
        exact unprofitable failing completing failed completed read readCompleted
          (start.trans startCompleted.symm) who disqualified count)
      refine ⟨value, fun failing failed read start disqualified count => ?_,
        fun completing completed read start => ?_⟩
      · have bound := above _ ⟨failing, failed, read, start, disqualified, count, rfl⟩
        simpa only [readoutUtility, read, Option.elim_some] using bound
      · have bound := below _ ⟨completing, completed, read, start, rfl⟩
        simpa only [readoutUtility, read, Option.elim_some] using bound
    choose value above below using separated
    let net := fun (state : setup.ProtocolState) (who : Player) =>
      setup.readoutUtility parameter utility state who - setup.drawValue value state who
    have netIntended : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1)) (fun final who => net final.state who) ε
          intended := by
      refine (isεNash_iff_of_expect_sub
        (fun who => expect setup.initialDistribution (value · who))
        (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
        ?_).mpr equilibrium
      intro profile who
      rw [← setup.expect_intended_drawValue value who profile]
      exact expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
    have netTarget : IsεNash ((setup.informationModel admission).toBehavioralGameForm
        (instructionCount setup.program + 1)) (fun final who => net final.state who) ε target := by
      apply (setup.intendedRestriction admission).isεNash_extends_of_debt
        (setup.protocol_bounded _)
        ((setup.informationModel admission).menuRestriction_reflecting setup.intendedMenu
          (setup.offeredMenu_adequate false admission) (setup.offeredMenu_subset false admission))
        intended target agrees (fun who => setup.OwesFailureState who)
        (fun who => setup.owesFailure_localStep admission who)
        (fun who original choices next running _ extra reached =>
          setup.owesFailure_of_extra admission wellFormed who original choices next running extra
            reached)
        (fun final who => net final.state who) (fun final who => net final.state who)
        (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
        (fun _ _ => rfl) ?_ ε netIntended
      intro who indebted history owing stopped intendedStopped
      obtain ⟨completed, completedRead⟩ :=
        setup.exists_protocolReadout_of_terminal admission intendedStopped
      have upper : 0 ≤ net history.state who := by
        simp only [net, readoutUtility, drawValue, completedRead, Option.elim_some]
        exact sub_nonneg.mpr (below _ who history completed completedRead rfl)
      refine le_trans ?_ upper
      cases finalState : indebted.state with
      | none =>
          rw [finalState] at owing
          exact owing.elim
      | some state =>
          rw [finalState] at owing stopped
          obtain ⟨failed, read⟩ :=
            ProtocolState.exists_readout_of_terminal setup.program state stopped
          have trace := indebted.trace
          rw [finalState] at trace
          have disqualified := setup.disqualified_of_owesFailure_trace admission trace who owing
              read
          have failedRead : setup.protocolReadout indebted.state = some failed := by
            rw [finalState]
            exact read
          rw [← finalState]
          simp only [net, readoutUtility, drawValue, failedRead, Option.elim_some]
          exact sub_nonpos.mpr (above _ who indebted failed failedRead rfl disqualified
            (ProtocolState.failedReveals_pos_of_owesFailure who setup.program state owing read))
    refine (isεNash_iff_of_expect_sub
      (fun who => expect setup.initialDistribution (value · who))
      (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
      ?_).mp netTarget
    intro profile who
    rw [← setup.expect_drawValue admission value who profile]
    exact expect_sub (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)
  · exact setup.isεNash_of_intended_extension admission finite parameter utility intended target
      agrees ε

/-- A source extension keeps the joint law of terminal configuration and payoff of the
intended profile. No equilibrium or payoff condition is needed. -/
theorem intended_extension_distribution [Finite Player]
    (admission : CommitmentInterface setup.program) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) :
    ((setup.informationModel admission).runBehavioral target
        (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state,
          fun who => (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state,
          fun who => (setup.protocolReadout final.state).elim 0
            (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  rw [← (setup.intendedRestriction admission).initialized_law intended target agrees
    (instructionCount setup.program + 1), PMF.map_comp]
  rfl

/-- No player is disqualified and no reveal fails when a source extension of intended play is
followed. -/
theorem intended_extension_clean [Finite Player] (admission : CommitmentInterface setup.program)
    (wellFormed : setup.WellFormed)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) :
    ∀ final ∈ ((setup.informationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).support,
      ∀ terminal, setup.protocolReadout final.state = some terminal →
        terminal.disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  intro final reached terminal read
  rw [← (setup.intendedRestriction admission).initialized_law intended target agrees
    (instructionCount setup.program + 1), PMF.support_map] at reached
  obtain ⟨intendedFinal, _, rfl⟩ := reached
  have known := setup.intendedState_trace wellFormed intendedFinal.trace
  exact ⟨Finset.eq_empty_iff_forall_notMem.mpr fun who =>
      setup.not_disqualified_of_intendedState known who read,
    fun who => setup.failedReveals_eq_zero_of_intendedState known who read⟩

/-- The forfeit is zero on completed intended play. -/
theorem forfeitUtility_of_intended (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (completing : setup.intendedProtocol.History) {completed}
    (read : setup.protocolReadout completing.state = some completed) (who : Player) :
    forfeitUtility setup.program forfeit utility (setup.parameterOutcome parameter completed) who =
      utility (setup.parameterOutcome parameter completed) who := by
  have zero := setup.failedReveals_eq_zero_of_intendedState
    (setup.intendedState_trace wellFormed completing.trace) who read
  simp only [forfeitUtility, parameterOutcome] at zero ⊢
  simp [zero]

/-- The forfeit changes no intended payoff. -/
theorem forfeitUtility_of_intended_readout (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ) :
    (fun (final : setup.intendedProtocol.History) (who : Player) =>
      (setup.protocolReadout final.state).elim 0 (fun state => forfeitUtility setup.program
        forfeit utility (setup.parameterOutcome parameter state) who)) =
      fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who) := by
  funext final who
  cases read : setup.protocolReadout final.state with
  | none => rfl
  | some completed =>
      exact setup.forfeitUtility_of_intended wellFormed parameter utility forfeit final read who

/-- A forfeit covering the spread of terminal payoffs makes disqualifications unprofitable. -/
theorem disqualificationUnprofitable_of_spread (admission : CommitmentInterface setup.program)
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)
    (range : ∀ (failing : (setup.executionProtocol admission).History)
      (completing : setup.intendedProtocol.History) failed completed,
      setup.protocolReadout failing.state = some failed →
      setup.protocolReadout completing.state = some completed →
      initialState setup.program failed.state = initialState setup.program completed.state →
      ∀ who ∈ failed.disqualified, utility (setup.parameterOutcome parameter failed) who -
        utility (setup.parameterOutcome parameter completed) who ≤ forfeit)
    (nonnegative : Player → 0 ≤ forfeit) :
    setup.DisqualificationUnprofitable admission parameter
      (forfeitUtility setup.program forfeit utility) := by
  intro failing completing failed completed read readCompleted start who disqualified count
  rw [setup.forfeitUtility_of_intended wellFormed parameter utility forfeit completing
    readCompleted who]
  have spread := range failing completing failed completed read readCompleted start who disqualified
  have one : (1 : ℝ) ≤ failedReveals setup.program who
      (setup.parameterOutcome parameter failed).2 := Nat.one_le_cast.mpr count
  have := nonnegative who
  simp only [forfeitUtility]
  nlinarith

/-- A fixed exit utility no larger than any completed intended payoff makes disqualifications
unprofitable. -/
theorem disqualificationUnprofitable_of_exit (admission : CommitmentInterface setup.program)
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (exit : Player → ℝ)
    (below : ∀ (completing : setup.intendedProtocol.History) completed,
      setup.protocolReadout completing.state = some completed →
        ∀ who, exit who ≤ utility (setup.parameterOutcome parameter completed) who) :
    setup.DisqualificationUnprofitable admission parameter
      (disqualificationUtility setup.program exit utility) := by
  intro _ completing failed completed _ readCompleted _ who disqualified _
  rw [disqualificationUtility_of_disqualified (outcome := setup.parameterOutcome parameter failed)
      setup.program exit utility disqualified,
    disqualificationUtility_of_not_disqualified
      (outcome := setup.parameterOutcome parameter completed)
      setup.program exit utility (setup.not_disqualified_of_intendedState
        (setup.intendedState_trace wellFormed completing.trace) who readCompleted)]
  exact below completing completed readCompleted who

/-- **Approximate Nash preservation for the intended game.** For a well-formed
setup with any commitment admission interface, finite commitment payload types
and a finite initial law, and a
forfeit no smaller than the payoff range, every source profile that extends an
`ε`-Nash equilibrium of the intended game is an `ε`-Nash equilibrium of the
source game under the forfeit pass, with the same `ε`. It has the intended joint
law of terminal store and payoff, and no reveal fails on any history it
reaches. -/
theorem intended_forfeit_isεNash_preserved [Finite Player]
    (admission : CommitmentInterface setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (forfeit : ℝ)
    (range : setup.TerminalPayoffSpread admission
      parameter utility forfeit)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile
      (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash ((setup.informationModel
        admission).toBehavioralGameForm
          (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => forfeitUtility setup.program forfeit utility
          (setup.parameterOutcome parameter state) who)) ε target ∧
    (∀ final ∈ ((setup.informationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).support,
      ∀ terminal, setup.protocolReadout final.state = some terminal →
        ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
    ((setup.informationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state,
          fun who => (setup.protocolReadout final.state).elim 0
            (fun state => forfeitUtility setup.program forfeit utility
              (setup.parameterOutcome parameter state) who))) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state,
          fun who => (setup.protocolReadout final.state).elim 0
            (fun state => utility (setup.parameterOutcome parameter state) who))) := by
  have same := setup.forfeitUtility_of_intended_readout wellFormed parameter utility forfeit
  have unprofitable : setup.DisqualificationUnprofitable admission parameter
      (forfeitUtility setup.program forfeit utility) := by
    intro failing completing failed completed read readCompleted
    have stopped {state : setup.ProtocolState} {terminal}
        (read : setup.protocolReadout state = some terminal) :
        (setup.executionProtocol admission).terminal state :=
      setup.terminal_of_protocolReadout admission read
    have nonnegative := range failing failing (stopped read) (stopped read)
    refine setup.disqualificationUnprofitable_of_spread admission wellFormed parameter utility
      forfeit
      (fun first last final ending readFinal readEnding _ who _ => ?_)
      (fun who => ?_) failing completing failed completed read readCompleted
    · have spread := range first ((setup.intendedRestriction admission).history last)
        (stopped readFinal) (stopped readEnding) who
      have readLast : setup.protocolReadout
          ((setup.intendedRestriction admission).history last).state = some ending := readEnding
      simpa only [readFinal, readLast, Option.elim_some] using spread
    · simpa only [sub_self] using nonnegative who
  have correspondence := setup.intended_isεNash_iff_of_disqualificationUnprofitable admission finite
    wellFormed parameter _ unprofitable intended target agrees ε
  have law := setup.intended_extension_distribution admission parameter
    (forfeitUtility setup.program forfeit utility) intended target agrees
  refine ⟨correspondence.mp (same ▸ equilibrium), fun final reached terminal read who =>
    (setup.intended_extension_clean admission wellFormed intended target agrees final reached
      terminal read).2 who, law.trans ?_⟩
  exact congrArg (fun payoff : setup.intendedProtocol.History → Player → ℝ =>
    (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
      (fun final => (setup.protocolReadout final.state, payoff final))) same

/-- Every source profile extending an intended ε-Nash equilibrium is an ε-Nash
source profile with fixed exit utility, under any binding admission interface.
The exit payoff is compared only with intended terminal readouts; equilibrium
paths preserve the joint typed-readout/payoff law and have no disqualifications
or failed reveals. -/
theorem intended_isεNash_preserved [Finite Player]
    (admission : CommitmentInterface setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile
      (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target) (ε : ℝ)
    (equilibrium : IsεNash (setup.intendedModel.toBehavioralGameForm
        (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who)) ε intended) :
    IsεNash ((setup.informationModel
        admission).toBehavioralGameForm
          (instructionCount setup.program + 1))
      (fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => disqualificationUtility setup.program disqualifiedPayoff utility
          (setup.parameterOutcome parameter state) who)) ε target ∧
    (∀ final ∈ ((setup.informationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).support,
      ∀ terminal, setup.protocolReadout final.state = some terminal →
        terminal.disqualified = ∅ ∧
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
    ((setup.informationModel admission).runBehavioral
        target (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state,
          fun who => (setup.protocolReadout final.state).elim 0
            (fun state => disqualificationUtility setup.program disqualifiedPayoff utility
              (setup.parameterOutcome parameter state) who))) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun final => (setup.protocolReadout final.state,
          fun who => (setup.protocolReadout final.state).elim 0
            (fun state => utility (setup.parameterOutcome parameter state) who))) := by
  have same : (fun (final : setup.intendedProtocol.History) (who : Player) =>
      (setup.protocolReadout final.state).elim 0 (fun state => disqualificationUtility setup.program
        disqualifiedPayoff utility (setup.parameterOutcome parameter state) who)) =
      fun final who => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who) := by
    funext final who
    cases read : setup.protocolReadout final.state with
    | none => rfl
    | some completed =>
        exact disqualificationUtility_of_not_disqualified setup.program disqualifiedPayoff utility
          (setup.not_disqualified_of_intendedState
            (setup.intendedState_trace wellFormed final.trace) who read)
  have correspondence := setup.intended_isεNash_iff_of_disqualificationUnprofitable admission finite
    wellFormed parameter _ (setup.disqualificationUnprofitable_of_exit admission wellFormed
      parameter
      utility disqualifiedPayoff below) intended target agrees ε
  have law := setup.intended_extension_distribution admission parameter
    (disqualificationUtility setup.program disqualifiedPayoff utility) intended target agrees
  refine ⟨correspondence.mp (same ▸ equilibrium),
    setup.intended_extension_clean admission wellFormed intended target agrees, law.trans ?_⟩
  exact congrArg (fun payoff : setup.intendedProtocol.History → Player → ℝ =>
    (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
      (fun final => (setup.protocolReadout final.state, payoff final))) same

end Vegas.SourceProgram.Setup
