module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Exclusion
public import Vegas.Source.SetupProtocolRecall
public import Vegas.Game.SourceInformation
public import Vegas.Game.SourceContinuation
public import GameTheoryExtensions.Analysis.Protocol.PassageRestrictionExtension
public import GameTheoryExtensions.Protocol.ContinuationHorizon
public import GameTheoryExtensions.Protocol.JointDistribution

@[expose] public section

/-! # Intended-game preservation

The intended game offers predicted bindings and authentic opening. Every
sequential equilibrium extends to the source game with its authoritative
public-default control and fixed exit utility, provided each declared exit
payoff is below every intended terminal payoff. The extension preserves the
intended strategy at retained sites and the joint law of typed readout and
payoff, with no public default or failed reveal on its equilibrium paths.

One departure argument proves that every terminal continuation of an extra
action retains an owed failure. Actual trace provenance turns that debt into
public default, so the deviator receives its declared exit payoff. The optional
count-penalty utility also admits preservation when its forfeit dominates the
payoff spread over terminal legal source histories.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable (setup : Setup (Player := Player) (L := L))

/-- A setup protocol state the intended game can be in. -/
def IntendedState : setup.ProtocolState → Prop
  | none => True
  | some state => ProtocolState.Intended setup.program state

/-- A source position whose continuation necessarily fails an own reveal,
through guard rejection, withholding or irrevocable failed binding. -/
def OwesFailureState (who : Player) : setup.ProtocolState → Prop
  | none => False
  | some state => ProtocolState.OwesFailure who setup.program state

theorem owesFailureState_step (who : Player) (admission : CommitmentInterface setup.program)
    (state : setup.ProtocolState) (joint : Player → Option (OwnAction Player L))
    (legal : (setup.executionProtocol admission).Legal state joint)
    (target : setup.ProtocolState) (owed : setup.OwesFailureState who state)
    (reached : target ∈ ((setup.executionProtocol admission).step state ⟨joint, legal⟩).support) :
    setup.OwesFailureState who target := by
  cases state with
  | none => exact owed.elim
  | some state =>
      change target ∈ ((ProtocolState.step setup.program state joint).map some).support at reached
      rw [PMF.support_map] at reached
      obtain ⟨after, supported, rfl⟩ := reached
      exact ProtocolState.owesFailure_step who setup.program state joint after owed supported

theorem owesFailureState_of_deviation (admission : CommitmentInterface setup.program)
    (who : Player) {state : setup.ProtocolState} (intended : setup.IntendedState state)
    (joint : Player → Option (OwnAction Player L))
    (legal : (setup.executionProtocol admission).Legal state joint)
    {action : OwnAction Player L} (chosen : joint who = some action)
    (new : some action ∉ setup.intendedMenu who (setup.protocolObserve who state))
    (target : setup.ProtocolState)
    (reached : target ∈ ((setup.executionProtocol admission).step state ⟨joint, legal⟩).support) :
    setup.OwesFailureState who target := by
  have permitted := legal.2 who
  rw [chosen] at permitted
  cases state with
  | none => exact permitted.1.elim
  | some state =>
      change target ∈ ((ProtocolState.step setup.program state joint).map some).support at reached
      rw [PMF.support_map] at reached
      obtain ⟨after, supported, rfl⟩ := reached
      exact ProtocolState.owesFailure_of_deviation who setup.program admission state intended
        joint action chosen permitted.1 permitted.2
        (fun offered => new ⟨permitted.1, offered⟩) after supported

theorem initialConfig_intended (wellFormed : setup.WellFormed) {initial : State L setup.context}
    (supported : initial ∈ setup.initialDistribution.support) :
    (Config.initial initial).Intended setup.obligations where
  clear := rfl
  unique := setup.namesNodup
  accounted := by
    rw [setup.accounts]
    exact Accounted.initial setup.context
  bound := wellFormed.initialValues initial supported
  publishes _ _ _ _ revealed := by
    simp [Config.initial, Revelations.initial, Revelation.isRevealed] at revealed
  predicted _ member := by simp [Config.initial] at member

/-- Every history of the intended game ends in a state of the intended game. -/
theorem intendedState_trace (wellFormed : setup.WellFormed) :
    ∀ {state} (_ : setup.intendedProtocol.Trace state), setup.IntendedState state
  | _, .start => trivial
  | _, .extend (source := before) prior joint legal realized => by
      have earlier := intendedState_trace wellFormed prior
      cases before with
      | none =>
          change _ ∈ (setup.initialDistribution.map fun initial =>
            some (ProtocolState.entry setup.program (Config.initial initial))).support
              at realized
          rw [PMF.support_map] at realized
          obtain ⟨initial, supported, rfl⟩ := realized
          exact ProtocolState.intended_entry setup.program _
            (setup.initialConfig_intended wellFormed supported)
            (wellFormed.guardsSatisfiable initial supported)
      | some before =>
          change _ ∈ ((ProtocolState.step setup.program before joint).map some).support
            at realized
          rw [PMF.support_map] at realized
          obtain ⟨after, reached, rfl⟩ := realized
          refine ProtocolState.intended_step setup.program before joint after earlier
            (fun who => ?_) reached
          have permitted := legal.2 who
          revert permitted
          cases joint who <;> exact id

/-- Every point that a history of the intended game reaches is intended. -/
theorem intended_of_history (wellFormed : setup.WellFormed) {state : setup.ProtocolState}
    (trace : setup.intendedProtocol.Trace state) (point : SourceProgram.ProtocolState setup.program)
    (same : state = some point) : SourceProgram.ProtocolState.Intended setup.program point := by
  simpa only [same, IntendedState] using setup.intendedState_trace wellFormed trace

/-- No reveal of the intended game fails. -/
theorem failedReveals_eq_zero_of_intendedState {state : setup.ProtocolState}
    (intended : setup.IntendedState state) (who : Player)
    {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout state = some terminal) :
    failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  cases state with
  | none => cases read
  | some state =>
      exact ProtocolState.failedReveals_eq_zero_of_intended who setup.program state intended read

/-- Every terminal readout of an intended history has no failed reveal. -/
theorem intended_no_failed_reveals (wellFormed : setup.WellFormed)
    (history : setup.intendedProtocol.History)
    {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout history.state = some terminal) :
    ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  intro who
  exact setup.failedReveals_eq_zero_of_intendedState
    (setup.intendedState_trace wellFormed history.trace) who read

/-- The terminal public result of intended play has no defaulted player. -/
theorem not_defaulted_of_intendedState {state : setup.ProtocolState}
    (intended : setup.IntendedState state) (who : Player)
    {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout state = some terminal) : who ∉ terminal.defaulted := by
  cases state with
  | none => cases read
  | some state =>
      have active := ProtocolState.not_excluded_of_intended who setup.program state intended
      change who ∉ ProtocolState.defaulted setup.program state at active
      rw [ProtocolState.defaulted_eq_of_readout setup.program state read] at active
      exact active

theorem exists_protocolReadout_of_terminal (admission : CommitmentInterface setup.program)
    {state : setup.ProtocolState} (stopped : (setup.executionProtocol admission).terminal state) :
    ∃ terminal, setup.protocolReadout state = some terminal := by
  cases state with
  | none => exact stopped.elim
  | some state => exact ProtocolState.exists_readout_of_terminal setup.program state stopped

private theorem terminal_of_readout : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : SourceProgram.ProtocolState program) →
    {terminal : Config Player L program.terminalCtx} →
    ProtocolState.readout program state = some terminal → ProtocolState.terminal program state
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, state, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest => exact terminal_of_readout next rest read
  | _, _, .commit _ _ _ _ next, state, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest => exact terminal_of_readout next rest read
  | _, _, .reveal _ _ _ _ _ _ next, state, _, read => by
      cases state with
      | inl _ => cases read
      | inr rest => exact terminal_of_readout next rest read

/-- A state with a terminal readout is terminal. -/
theorem terminal_of_protocolReadout (admission : CommitmentInterface setup.program)
    {state : setup.ProtocolState} {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout state = some terminal) :
    (setup.executionProtocol admission).terminal state := by
  cases state with
  | none => cases read
  | some state => exact terminal_of_readout setup.program state read

theorem not_terminal_of_active (admission : CommitmentInterface setup.program)
    {state : setup.ProtocolState} {who : Player}
    (active : (setup.executionProtocol admission).active state who) :
    ¬ (setup.executionProtocol admission).terminal state := by
  cases state with
  | none => exact active.elim
  | some state =>
      intro stopped
      have inactive := ProtocolState.terminal_actor_none who setup.program state stopped
      change ProtocolView.actor who setup.program (ProtocolState.observe who setup.program state) =
        some who at active
      rw [inactive] at active
      cases active

theorem intended_info (who : Player) {state : setup.ProtocolState}
    (trace : setup.intendedProtocol.Trace state) :
    setup.intendedModel.infoOf who trace = setup.protocolObserve who state :=
  ((setup.informationModel _).restrictMenu_infoOf _ _ who trace).trans
    (setup.protocol_info _ who _)

theorem intended_decision_antichain : setup.intendedModel.DecisionInformationAntichain :=
  (setup.informationModel _).restrictMenu_decisionInformationAntichain _ _
    (setup.protocol_perfectRecall _)

theorem intended_bounded :
    setup.intendedProtocol.BoundedHorizon (instructionCount setup.program + 1) :=
  restrictAvailable.boundedHorizon (setup.protocol_bounded _)

/-- Sequential equilibrium of the intended commit–reveal model, with utility
read from the terminal state's initial parameter and public outcome. Terminal
continuations use the canonical bounded source horizon. -/
abbrev IntendedSequentialEquilibrium [Finite Player] {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (intended : setup.intendedModel.BehavioralAssessment) : Prop :=
  intended.IsSequentialEquilibrium setup.intended_decision_antichain
    setup.intended_bounded.wellFoundedHistories
    (fun who final => (setup.protocolReadout final.state).elim 0
      (fun terminal => utility (setup.parameterOutcome parameter terminal) who))

/-- Every terminal continuation of a new action at an intended decision site
retains the deviating owner's owed failure, independently of later choices. -/
theorem deviation_owesFailure [Finite Player]
    (admission : CommitmentInterface setup.program) (wellFormed : setup.WellFormed)
    (certificate :
      (setup.executionProtocol admission).WellFoundedHistories)
    [∀ who, DecidableEq
      ((setup.informationModel admission).InfoState who)]
    (profile : ∀ who,
      (setup.informationModel admission).BehavioralPolicy who)
    (who : Player) (site : setup.intendedModel.InformationSite who)
    (action : (setup.informationModel admission).Choice who
      ((setup.intendedRestriction admission).site who site).1)
    (extra : action ∉ Set.range ((setup.intendedRestriction admission).choice who site.1))
    (history : setup.intendedModel.InformationHistory who site.1) :
    ∀ final ∈ ((setup.informationModel
        admission).runBehavioralTerminalFrom certificate
        (Profile.update
          (sig := (setup.informationModel
            admission).behavioralSignature) profile who
          ((profile who).commit
            ((setup.intendedRestriction admission).site who site).1 action))
        ((setup.intendedRestriction admission).history history.1)).support,
      setup.OwesFailureState who final.state ∧
        (setup.executionProtocol admission).terminal final.state := by
  intro final supported
  let model := setup.informationModel admission
  let deviating := Profile.update (sig := model.behavioralSignature) profile who
    ((profile who).commit ((setup.intendedRestriction admission).site who site).1 action)
  have active : (setup.executionProtocol
      admission).active history.1.state who :=
    InformationModel.InformationSite.active (M := setup.intendedModel) site history
  have running := setup.not_terminal_of_active _ active
  change final ∈ (model.runBehavioralTerminalFrom certificate deviating
    ((setup.intendedRestriction admission).history history.1)).support at supported
  rw [InformationModel.runBehavioralTerminalFrom_of_not_terminal _ _ _ running,
    PMF.support_bind] at supported
  obtain ⟨draw, drawn, continued⟩ := Set.mem_iUnion₂.mp supported
  rw [PMF.mem_support_bindOnSupport_iff] at continued
  obtain ⟨target, realized, child⟩ := continued
  have chosen : draw.1 who = action.1 := by
    let : Fintype Player := Fintype.ofFinite Player
    have marginal : draw.1 ∈ ((model.behavioralJoint deviating
        ((setup.intendedRestriction admission).history history.1).trace running).map
          Subtype.val).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨draw, drawn, rfl⟩
    rw [model.behavioralJoint_map_val_eq_product, independentProduct_support_iff] at marginal
    have own := marginal who
    have info : model.infoOf who
        ((setup.intendedRestriction admission).history history.1).trace =
        ((setup.intendedRestriction admission).site who site).1 :=
      ((setup.intendedRestriction admission).observed who history.1).trans
        (congrArg ((setup.intendedRestriction admission).information who) history.2)
    rw [info] at own
    simpa [deviating, Profile.update_same, InformationModel.BehavioralPolicy.commit_self,
      PMF.pure_map] using own
  have siteView : site.1 = setup.protocolObserve who history.1.state :=
    history.2.symm.trans (setup.intended_info who history.1.trace)
  have notIntended : action.1 ∉ setup.intendedMenu who site.1 := by
    intro permitted
    apply extra
    exact ⟨⟨action.1, permitted⟩, Subtype.ext rfl⟩
  rw [siteView] at notIntended
  have permitted := draw.2.2 who
  rw [chosen] at permitted
  cases offered : action.1 with
  | none =>
      rw [offered] at permitted
      exact (permitted active).elim
  | some chosenAction =>
      rw [offered] at notIntended
      have indebted := setup.owesFailureState_of_deviation admission who
        (setup.intendedState_trace wellFormed history.1.trace) draw.1 draw.2
        (chosen.trans offered) notIntended target realized
      have finalIndebted := model.runBehavioralTerminalFrom_support_closed certificate deviating
        (setup.OwesFailureState who) (fun state joint legal target indebted reached =>
          setup.owesFailureState_step who _ state joint legal target indebted reached)
        _ indebted final child
      have stopped := model.runBehavioralTerminalFrom_support_terminal certificate deviating _
        final child
      exact ⟨finalIndebted, stopped⟩

/-- Every terminal continuation of an extra action records an own failed reveal. -/
theorem deviation_failedReveals_pos [Finite Player]
    (admission : CommitmentInterface setup.program) (wellFormed : setup.WellFormed)
    (certificate :
      (setup.executionProtocol admission).WellFoundedHistories)
    [∀ who, DecidableEq
      ((setup.informationModel admission).InfoState who)]
    (profile : ∀ who,
      (setup.informationModel admission).BehavioralPolicy who)
    (who : Player) (site : setup.intendedModel.InformationSite who)
    (action : (setup.informationModel admission).Choice who
      ((setup.intendedRestriction admission).site who site).1)
    (extra : action ∉ Set.range ((setup.intendedRestriction admission).choice who site.1))
    (history : setup.intendedModel.InformationHistory who site.1) :
    ∀ final ∈ ((setup.informationModel
        admission).runBehavioralTerminalFrom certificate
        (Profile.update
          (sig := (setup.informationModel
            admission).behavioralSignature) profile who
          ((profile who).commit
            ((setup.intendedRestriction admission).site who site).1 action))
        ((setup.intendedRestriction admission).history history.1)).support,
      ∃ terminal, setup.protocolReadout final.state = some terminal ∧
        1 ≤ failedReveals setup.program who (publicOutcome setup.program terminal) := by
  intro final supported
  obtain ⟨owed, stopped⟩ := setup.deviation_owesFailure admission wellFormed certificate
    profile who site action extra history final supported
  cases finalState : final.state with
  | none =>
      rw [finalState] at owed
      exact owed.elim
  | some state =>
      rw [finalState] at owed stopped
      obtain ⟨terminal, read⟩ :=
        ProtocolState.exists_readout_of_terminal setup.program state stopped
      exact ⟨terminal, read,
        ProtocolState.failedReveals_pos_of_owesFailure who setup.program state owed read⟩

/-- Every terminal continuation of an extra action publicly defaults its owner,
using actual trace provenance rather than arbitrary failed cells. -/
theorem deviation_defaulted [Finite Player]
    (admission : CommitmentInterface setup.program) (wellFormed : setup.WellFormed)
    (certificate :
      (setup.executionProtocol admission).WellFoundedHistories)
    [∀ who, DecidableEq
      ((setup.informationModel admission).InfoState who)]
    (profile : ∀ who,
      (setup.informationModel admission).BehavioralPolicy who)
    (who : Player) (site : setup.intendedModel.InformationSite who)
    (action : (setup.informationModel admission).Choice who
      ((setup.intendedRestriction admission).site who site).1)
    (extra : action ∉ Set.range ((setup.intendedRestriction admission).choice who site.1))
    (history : setup.intendedModel.InformationHistory who site.1) :
    ∀ final ∈ ((setup.informationModel
        admission).runBehavioralTerminalFrom certificate
        (Profile.update
          (sig := (setup.informationModel
            admission).behavioralSignature) profile who
          ((profile who).commit
            ((setup.intendedRestriction admission).site who site).1 action))
        ((setup.intendedRestriction admission).history history.1)).support,
      ∃ terminal, setup.protocolReadout final.state = some terminal ∧
        who ∈ terminal.defaulted := by
  intro final supported
  obtain ⟨owed, stopped⟩ := setup.deviation_owesFailure admission wellFormed certificate
    profile who site action extra history final supported
  cases finalState : final.state with
  | none =>
      rw [finalState] at owed
      exact owed.elim
  | some state =>
      rw [finalState] at owed stopped
      obtain ⟨terminal, read⟩ :=
        ProtocolState.exists_readout_of_terminal setup.program state stopped
      have trace := final.trace
      rw [finalState] at trace
      exact ⟨terminal, read,
        setup.defaulted_of_owesFailure_trace admission trace who owed read⟩

/-- **Intended-game preservation.** For a well-formed setup with finite
commitment payload types and a finite initial law, every sequential equilibrium
of the intended game has a sequential equilibrium of the source game under any
sitewise commitment admission and the forfeit pass, with a forfeit no smaller
than the payoff range. The source
equilibrium extends the intended strategy and transports the intended belief at
every intended information set, reached or not. It has the intended joint law of
terminal store and payoff, and no reveal fails on any history it reaches. -/
theorem intended_forfeit_sequentialEquilibrium_preserved [Finite Player]
    (admission : CommitmentInterface setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (forfeit : ℝ) (range : setup.TerminalPayoffSpread admission parameter utility forfeit)
    (intendedTerminates : setup.intendedProtocol.WellFoundedHistories)
    (sourceTerminates :
      (setup.executionProtocol admission).WellFoundedHistories)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : intended.IsSequentialEquilibrium setup.intended_decision_antichain
      intendedTerminates
      (fun who final => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who))) :
    ∃ target : (setup.informationModel
        admission).BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain _) sourceTerminates
        (fun who final => (setup.protocolReadout final.state).elim 0
          (fun state => forfeitUtility setup.program forfeit utility
            (setup.parameterOutcome parameter state) who)) ∧
      (setup.intendedRestriction admission).ExtendsProfile intended.strategy target.strategy ∧
      (∀ who site, target.belief who ((setup.intendedRestriction admission).site who site) =
        (intended.belief who site).map
          ((setup.intendedRestriction admission).informationHistory who site)) ∧
      (∀ final ∈ ((setup.informationModel
          admission).runBehavioralTerminalFrom sourceTerminates
            target.strategy
            (setup.executionProtocol
              admission).initHistory).support,
        ∀ terminal, setup.protocolReadout final.state = some terminal →
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      ((setup.informationModel
          admission).runBehavioralTerminalFrom sourceTerminates
            target.strategy
            (setup.executionProtocol admission).initHistory).map
          (fun final => (setup.protocolReadout final.state,
            fun who => (setup.protocolReadout final.state).elim 0
              (fun state => forfeitUtility setup.program forfeit utility
                (setup.parameterOutcome parameter state) who))) =
        (setup.intendedModel.runBehavioralTerminalFrom intendedTerminates intended.strategy
            setup.intendedProtocol.initHistory).map
          (fun final => (setup.protocolReadout final.state,
            fun who => (setup.protocolReadout final.state).elim 0
              (fun state => utility (setup.parameterOutcome parameter state) who))) := by
  classical
  let restriction := setup.intendedRestriction admission
  have : Finite (setup.executionProtocol admission).History :=
    setup.finite_history finite _
  have : Finite setup.intendedProtocol.History :=
    Finite.of_injective restriction.history
      restriction.history.injective
  let intendedPayoff : Player → setup.intendedProtocol.History → ℝ :=
    fun who final => (setup.protocolReadout final.state).elim 0
      (fun state => utility (setup.parameterOutcome parameter state) who)
  let sourcePayoff : Player →
      (setup.executionProtocol admission).History → ℝ :=
    fun who final => (setup.protocolReadout final.state).elim 0
      (fun state => forfeitUtility setup.program forfeit utility
        (setup.parameterOutcome parameter state) who)
  have matching : ∀ who (history : setup.intendedProtocol.History),
      sourcePayoff who (restriction.history history) =
        intendedPayoff who history := by
    intro who history
    change (setup.protocolReadout history.state).elim 0 _ =
      (setup.protocolReadout history.state).elim 0 _
    cases read : setup.protocolReadout history.state with
    | none => rfl
    | some terminal =>
        have zero := setup.failedReveals_eq_zero_of_intendedState
          (setup.intendedState_trace wellFormed history.trace) who read
        change forfeitUtility setup.program forfeit utility
          (setup.parameterOutcome parameter terminal) who =
            utility (setup.parameterOutcome parameter terminal) who
        simp only [forfeitUtility, parameterOutcome] at zero ⊢
        simp [zero]
  let comparator : ∀ who (site : setup.intendedModel.InformationSite who),
      (setup.informationModel admission).Choice who
        (restriction.site who site).1 →
        PMF (setup.intendedModel.Choice who site.1) :=
    fun _ _ _ => PMF.pure (Classical.arbitrary _)
  obtain ⟨target, sequential, agrees, beliefs, historyLaw, jointDistribution⟩ :=
    restriction.sequentialEquilibrium_extends_of_comparator_unclocked
      setup.intended_decision_antichain intendedTerminates sourceTerminates
      (setup.uniformReference finite _) (setup.uniformReference_fullyMixed finite _)
      (setup.protocol_decisionRecall _) intendedPayoff sourcePayoff matching comparator
      (by
        intro sourceProfile targetProfile _ who site action extra history
        have deviation := setup.deviation_failedReveals_pos admission wellFormed sourceTerminates
          targetProfile who site action extra history
        calc _ = expect (setup.intendedModel.runBehavioralTerminalFrom intendedTerminates
                (Profile.update (sig := setup.intendedModel.behavioralSignature) sourceProfile who
                  ((sourceProfile who).withLaw site.1 (comparator who site action)))
                history.1)
              (fun _ => expect ((setup.informationModel
                admission).runBehavioralTerminalFrom
                  sourceTerminates
                  (Profile.update (sig := (setup.informationModel
                    admission).behavioralSignature)
                    targetProfile who
                    ((targetProfile who).commit
                      (restriction.site who site).1
                      action))
                  (restriction.history history.1))
                  (sourcePayoff who)) :=
              (expect_constant _ _).symm
          _ ≤ _ := by
            refine expect_mono (fun reached supported => ?_) (payoffIntegrable_constant _ _)
              (payoffIntegrable_of_finite _ _)
            obtain ⟨intendedTerminal, intendedRead⟩ :=
              setup.exists_protocolReadout_of_terminal admission
                (setup.intendedModel.runBehavioralTerminalFrom_support_terminal intendedTerminates
                  _ _ reached supported)
            refine expect_le_const _ _ (payoffIntegrable_of_finite _ _) _ (fun final deviated => ?_)
            obtain ⟨terminal, read, positive⟩ := deviation final deviated
            change (setup.protocolReadout final.state).elim 0 _ ≤
              (setup.protocolReadout reached.state).elim 0 _
            rw [read, intendedRead]
            change forfeitUtility setup.program forfeit utility
              (setup.parameterOutcome parameter terminal) who ≤
                utility (setup.parameterOutcome parameter intendedTerminal) who
            have finalStopped := InformationModel.runBehavioralTerminalFrom_support_terminal
              (setup.informationModel admission) sourceTerminates _ _ final deviated
            have reachedStopped := InformationModel.runBehavioralTerminalFrom_support_terminal
              setup.intendedModel intendedTerminates _ _ reached supported
            have spread := range final (restriction.history reached)
              finalStopped reachedStopped who
            have nonnegative := range final final finalStopped finalStopped who
            have lowerRead : setup.protocolReadout (restriction.history reached).state =
                some intendedTerminal := intendedRead
            simp only [read, lowerRead, Option.elim_some] at spread
            simp only [read, Option.elim_some, sub_self] at nonnegative
            have count : (1 : ℝ) ≤ (failedReveals setup.program who
                (setup.parameterOutcome parameter terminal).2 : ℝ) :=
              Nat.one_le_cast.mpr positive
            simp only [forfeitUtility]
            nlinarith)
      intended equilibrium
  refine ⟨target, sequential, agrees, beliefs, ?_, ?_⟩
  · intro final reached terminal read who
    rw [← historyLaw, PMF.support_map] at reached
    obtain ⟨intendedFinal, _, rfl⟩ := reached
    exact setup.failedReveals_eq_zero_of_intendedState
      (setup.intendedState_trace wellFormed intendedFinal.trace) who read
  · have readouts := congrArg (PMF.map fun pair => (setup.protocolReadout pair.1.state, pair.2))
      jointDistribution
    simp only [PMF.map_comp] at readouts
    exact readouts.symm

/-- Every intended sequential equilibrium extends to the source game with
fixed exit utility under any sitewise binding admission. The declared exit
payoff is compared only with actual intended terminal readouts. The target
retains the intended strategy, the intended belief at every intended information
set, and the joint typed-readout/payoff law, and its
equilibrium paths have neither a public default nor a failed reveal. -/
theorem intended_sequentialEquilibrium_preserved [Finite Player]
    (admission : CommitmentInterface setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ∃ target : (setup.informationModel admission).BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain admission)
        (setup.protocol_bounded admission).wellFoundedHistories
        (fun who final => (setup.protocolReadout final.state).elim 0
          (fun terminal => exclusionUtility setup.program excludedPayoff utility
            (setup.parameterOutcome parameter terminal) who)) ∧
      (setup.intendedRestriction admission).ExtendsProfile intended.strategy target.strategy ∧
      (∀ who site, target.belief who ((setup.intendedRestriction admission).site who site) =
        (intended.belief who site).map
          ((setup.intendedRestriction admission).informationHistory who site)) ∧
      (∀ final ∈ ((setup.informationModel admission).runBehavioralTerminalFrom
          (setup.protocol_bounded admission).wellFoundedHistories target.strategy
          (setup.executionProtocol admission).initHistory).support,
        ∀ terminal, setup.protocolReadout final.state = some terminal →
          terminal.defaulted = ∅ ∧
            ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      ((setup.informationModel admission).runBehavioralTerminalFrom
          (setup.protocol_bounded admission).wellFoundedHistories target.strategy
          (setup.executionProtocol admission).initHistory).map
          (fun final => (setup.protocolReadout final.state,
            fun who => (setup.protocolReadout final.state).elim 0
              (fun terminal => exclusionUtility setup.program excludedPayoff utility
                (setup.parameterOutcome parameter terminal) who))) =
        (setup.intendedModel.runBehavioralTerminalFrom
          setup.intended_bounded.wellFoundedHistories intended.strategy
          setup.intendedProtocol.initHistory).map
          (fun final => (setup.protocolReadout final.state,
            fun who => (setup.protocolReadout final.state).elim 0
              (fun terminal => utility (setup.parameterOutcome parameter terminal) who))) := by
  classical
  let restriction := setup.intendedRestriction admission
  let intendedTerminates := setup.intended_bounded.wellFoundedHistories
  let sourceTerminates := (setup.protocol_bounded admission).wellFoundedHistories
  have : Finite (setup.executionProtocol admission).History := setup.finite_history finite _
  have : Finite setup.intendedProtocol.History :=
    Finite.of_injective restriction.history restriction.history.injective
  let intendedPayoff : Player → setup.intendedProtocol.History → ℝ :=
    fun who final => (setup.protocolReadout final.state).elim 0
      (fun terminal => utility (setup.parameterOutcome parameter terminal) who)
  let sourcePayoff : Player → (setup.executionProtocol admission).History → ℝ :=
    fun who final => (setup.protocolReadout final.state).elim 0
      (fun terminal => exclusionUtility setup.program excludedPayoff utility
        (setup.parameterOutcome parameter terminal) who)
  have matching : ∀ who (history : setup.intendedProtocol.History),
      sourcePayoff who (restriction.history history) = intendedPayoff who history := by
    intro who history
    change (setup.protocolReadout history.state).elim 0 _ =
      (setup.protocolReadout history.state).elim 0 _
    cases read : setup.protocolReadout history.state with
    | none => rfl
    | some terminal =>
        exact exclusionUtility_of_not_defaulted setup.program excludedPayoff utility
          (setup.not_defaulted_of_intendedState
            (setup.intendedState_trace wellFormed history.trace) who read)
  let comparator : ∀ who (site : setup.intendedModel.InformationSite who),
      (setup.informationModel admission).Choice who (restriction.site who site).1 →
        PMF (setup.intendedModel.Choice who site.1) :=
    fun _ _ _ => PMF.pure (Classical.arbitrary _)
  obtain ⟨target, sequential, agrees, beliefs, historyLaw, jointDistribution⟩ :=
    restriction.sequentialEquilibrium_extends_of_comparator_unclocked
      setup.intended_decision_antichain intendedTerminates sourceTerminates
      (setup.uniformReference finite _) (setup.uniformReference_fullyMixed finite _)
      (setup.protocol_decisionRecall _) intendedPayoff sourcePayoff matching comparator
      (by
        intro sourceProfile targetProfile _ who site action extra history
        let deviationLaw := (setup.informationModel admission).runBehavioralTerminalFrom
          sourceTerminates
          (Profile.update (sig := (setup.informationModel admission).behavioralSignature)
            targetProfile who
            ((targetProfile who).commit (restriction.site who site).1 action))
          (restriction.history history.1)
        let comparatorLaw := setup.intendedModel.runBehavioralTerminalFrom intendedTerminates
          (Profile.update (sig := setup.intendedModel.behavioralSignature) sourceProfile who
            ((sourceProfile who).withLaw site.1 (comparator who site action))) history.1
        have deviation := setup.deviation_defaulted admission wellFormed sourceTerminates
          targetProfile who site action extra history
        have exitValue : expect deviationLaw (sourcePayoff who) = excludedPayoff who := by
          calc _ = expect deviationLaw (fun _ => excludedPayoff who) := by
                apply expect_congr_on_support
                intro final supported
                obtain ⟨terminal, read, defaulted⟩ := deviation final supported
                change (setup.protocolReadout final.state).elim 0 _ = excludedPayoff who
                rw [read]
                exact exclusionUtility_of_defaulted setup.program excludedPayoff utility defaulted
            _ = excludedPayoff who := expect_constant _ _
        change expect deviationLaw (sourcePayoff who) ≤
          expect comparatorLaw (intendedPayoff who)
        rw [exitValue]
        calc _ = expect comparatorLaw (fun _ => excludedPayoff who) :=
              (expect_constant _ _).symm
          _ ≤ _ := by
            refine expect_mono (fun final supported => ?_) (payoffIntegrable_constant _ _)
              (payoffIntegrable_of_finite _ _)
            obtain ⟨terminal, read⟩ := setup.exists_protocolReadout_of_terminal admission
              (setup.intendedModel.runBehavioralTerminalFrom_support_terminal intendedTerminates
                _ _ final supported)
            change excludedPayoff who ≤ (setup.protocolReadout final.state).elim 0 _
            rw [read]
            exact below final terminal read who)
      intended equilibrium
  refine ⟨target, sequential, agrees, beliefs, ?_, ?_⟩
  · intro final reached terminal read
    rw [← historyLaw, PMF.support_map] at reached
    obtain ⟨intendedFinal, _, rfl⟩ := reached
    have known := setup.intendedState_trace wellFormed intendedFinal.trace
    refine ⟨Finset.eq_empty_iff_forall_notMem.mpr (fun who =>
      setup.not_defaulted_of_intendedState known who read), ?_⟩
    intro who
    exact setup.failedReveals_eq_zero_of_intendedState known who read
  · have readouts := congrArg (PMF.map fun pair => (setup.protocolReadout pair.1.state, pair.2))
      jointDistribution
    simp only [PMF.map_comp] at readouts
    exact readouts.symm

end Vegas.SourceProgram.Setup

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- At a genuine intended history, a debt-free legal successor used an intended local option. -/
theorem intended_option_of_not_owesFailure
    (setup : Setup (Player := Player) (L := L))
    (admission : CommitmentInterface setup.program) (wellFormed : setup.WellFormed)
    (history : setup.intendedProtocol.History) (joint : Player → Option (OwnAction Player L))
    (legal : (setup.executionProtocol admission).Legal history.state joint)
    (who : Player) (after : setup.ProtocolState)
    (selected : after ∈ ((setup.executionProtocol admission).step history.state
      ⟨joint, legal⟩).support) (debtFree : ¬ setup.OwesFailureState who after) :
    joint who ∈ setup.intendedMenu who (setup.protocolObserve who history.state) := by
  cases chosen : joint who with
  | none =>
      have option := (setup.executionProtocol admission).legalOption_of_legal legal who
      rw [chosen] at option
      have intendedOption : LegalOption setup.intendedProtocol history.state who none := option
      have menu := (setup.intendedModel.menu_adequate who history.trace none).mpr intendedOption
      rw [setup.intended_info who history.trace] at menu
      exact menu
  | some action =>
      by_contra new
      exact debtFree (setup.owesFailureState_of_deviation admission who
        (setup.intendedState_trace wellFormed history.trace) joint legal chosen new after selected)

end Vegas.SourceProgram.Setup
