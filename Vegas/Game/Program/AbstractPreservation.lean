module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.FailureChoice
public import Vegas.Source.Protocol.SetupRecall
public import Vegas.Game.Program.Information
public import Vegas.Game.Program.Continuation
public import GameTheoryExtensions.Analysis.Protocol.Transfer.PassageRestrictionExtension
public import GameTheoryExtensions.Protocol.ContinuationHorizon
public import GameTheoryExtensions.Protocol.JointDistribution

@[expose] public section

/-! # Preserving the abstract game with a forfeit

The abstract game offers predicted bindings and authentic opening. Every
sequential equilibrium extends to the game with disqualification, in which a player can also
bind a value that its guard rejects, or withhold. Every failed reveal costs a
forfeit, which must be as large as the payoff spread over terminal legal source
histories. The extension preserves the abstract strategy at retained sites and
the joint law of typed readout and payoff, with no failed reveal on its
equilibrium paths.

The departure argument proves that every terminal continuation of an extra
action retains an owed failure, so its player pays the forfeit at least once.

`Vegas.SourceProgram.Setup.withholding_sequentialEquilibrium_preserved` is the
corresponding theorem for a fixed payoff after a failure.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable (setup : Setup (Player := Player) (L := L))

/-- A setup protocol state the abstract game can be in. -/
def RegularState : setup.ProtocolState → Prop
  | none => True
  | some state => ProtocolState.Regular setup.program state

/-- A source position whose continuation necessarily fails an own reveal,
through guard rejection, withholding or irrevocable failed binding. -/
def OwesFailureState (who : Player) : setup.ProtocolState → Prop
  | none => False
  | some state => ProtocolState.OwesFailure who setup.program state

theorem owesFailureState_step (who : Player) (admission : AdmissionRules setup.program)
    (state : setup.ProtocolState) (joint : Player → Option (OwnAction Player L))
    (legal : (setup.disqualificationProtocol admission).Legal state joint)
    (target : setup.ProtocolState) (owed : setup.OwesFailureState who state)
    (reached : target ∈ ((setup.disqualificationProtocol admission).step state
      ⟨joint, legal⟩).support) :
    setup.OwesFailureState who target := by
  cases state with
  | none => exact owed.elim
  | some state =>
      change target ∈ ((ProtocolState.step setup.program state joint).map some).support at reached
      rw [PMF.support_map] at reached
      obtain ⟨after, supported, rfl⟩ := reached
      exact ProtocolState.owesFailure_step who setup.program state joint after owed supported

theorem owesFailureState_of_deviation (admission : AdmissionRules setup.program)
    (who : Player) {state : setup.ProtocolState} (regular : setup.RegularState state)
    (joint : Player → Option (OwnAction Player L))
    (legal : (setup.disqualificationProtocol admission).Legal state joint)
    {action : OwnAction Player L} (chosen : joint who = some action)
    (new : some action ∉ setup.abstractMenu who (setup.protocolObserve who state))
    (target : setup.ProtocolState)
    (reached : target ∈ ((setup.disqualificationProtocol admission).step state
      ⟨joint, legal⟩).support) :
    setup.OwesFailureState who target := by
  have permitted := legal.2 who
  rw [chosen] at permitted
  cases state with
  | none => exact permitted.1.elim
  | some state =>
      change target ∈ ((ProtocolState.step setup.program state joint).map some).support at reached
      rw [PMF.support_map] at reached
      obtain ⟨after, supported, rfl⟩ := reached
      exact ProtocolState.owesFailure_of_deviation who setup.program admission state regular
        joint action chosen permitted.1 permitted.2
        (fun offered => new ⟨permitted.1, offered⟩) after supported

theorem initialConfig_regular (wellFormed : setup.WellFormed) {initial : State L setup.context}
    (supported : initial ∈ setup.initialDistribution.support) :
    (Config.initial initial).Regular setup.sealedInputs where
  clear := rfl
  unique := setup.namesNodup
  accounted := by
    rw [setup.sealedInputs_eq]
    exact Accounted.initial setup.context
  bound := wellFormed.initialValues initial supported
  publishes _ _ _ _ revealed := by
    simp [Config.initial, Revelations.initial, Revelation.isRevealed] at revealed
  predicted _ member := by simp [Config.initial] at member

/-- Every history of the abstract game ends in a state of the abstract game. -/
theorem regularState_trace (wellFormed : setup.WellFormed) :
    ∀ {state} (_ : setup.abstractProtocol.Trace state), setup.RegularState state
  | _, .start => trivial
  | _, .extend (source := before) prior joint legal realized => by
      have earlier := regularState_trace wellFormed prior
      cases before with
      | none =>
          change _ ∈ (setup.initialDistribution.map fun initial =>
            some (ProtocolState.entry setup.program (Config.initial initial))).support
              at realized
          rw [PMF.support_map] at realized
          obtain ⟨initial, supported, rfl⟩ := realized
          exact ProtocolState.regular_entry setup.program _
            (setup.initialConfig_regular wellFormed supported)
            (wellFormed.guardsSatisfiable initial supported)
      | some before =>
          change _ ∈ ((ProtocolState.step setup.program before joint).map some).support
            at realized
          rw [PMF.support_map] at realized
          obtain ⟨after, reached, rfl⟩ := realized
          refine ProtocolState.regular_step setup.program before joint after earlier
            (fun who => ?_) reached
          have permitted := legal.2 who
          revert permitted
          cases joint who <;> exact id

/-- Every point that a history of the abstract game reaches is abstract. -/
theorem regular_of_history (wellFormed : setup.WellFormed) {state : setup.ProtocolState}
    (trace : setup.abstractProtocol.Trace state) (point : SourceProgram.ProtocolState setup.program)
    (same : state = some point) : SourceProgram.ProtocolState.Regular setup.program point := by
  simpa only [same, RegularState] using setup.regularState_trace wellFormed trace

/-- No reveal of the abstract game fails. -/
theorem failedReveals_eq_zero_of_regularState {state : setup.ProtocolState}
    (regular : setup.RegularState state) (who : Player)
    {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout state = some terminal) :
    failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  cases state with
  | none => cases read
  | some state =>
      exact ProtocolState.failedReveals_eq_zero_of_regular who setup.program state regular read

/-- Every terminal readout of a regular history has no failed reveal. -/
theorem abstract_no_failed_reveals (wellFormed : setup.WellFormed)
    (history : setup.abstractProtocol.History)
    {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout history.state = some terminal) :
    ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  intro who
  exact setup.failedReveals_eq_zero_of_regularState
    (setup.regularState_trace wellFormed history.trace) who read

/-- The terminal public result of abstract play has no disqualified player. -/
theorem not_disqualified_of_regularState {state : setup.ProtocolState}
    (regular : setup.RegularState state) (who : Player)
    {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout state = some terminal) : who ∉ terminal.disqualified := by
  cases state with
  | none => cases read
  | some state =>
      have active := ProtocolState.not_disqualified_of_regular who setup.program state regular
      change who ∉ ProtocolState.disqualified setup.program state at active
      rw [ProtocolState.disqualified_eq_of_readout setup.program state read] at active
      exact active

theorem exists_protocolReadout_of_terminal (admission : AdmissionRules setup.program)
    {state : setup.ProtocolState} (stopped : (setup.disqualificationProtocol admission).terminal
    state) : ∃ terminal, setup.protocolReadout state = some terminal := by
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
theorem terminal_of_protocolReadout (admission : AdmissionRules setup.program)
    {state : setup.ProtocolState} {terminal : Config Player L setup.program.terminalCtx}
    (read : setup.protocolReadout state = some terminal) :
    (setup.disqualificationProtocol admission).terminal state := by
  cases state with
  | none => cases read
  | some state => exact terminal_of_readout setup.program state read

theorem not_terminal_of_active (admission : AdmissionRules setup.program)
    {state : setup.ProtocolState} {who : Player}
    (active : (setup.disqualificationProtocol admission).active state who) :
    ¬ (setup.disqualificationProtocol admission).terminal state := by
  cases state with
  | none => exact active.elim
  | some state =>
      intro stopped
      have inactive := ProtocolState.terminal_actor_none who setup.program state stopped
      change ProtocolView.actor who setup.program (ProtocolState.observe who setup.program state) =
        some who at active
      rw [inactive] at active
      cases active

theorem abstract_decision_antichain : setup.abstractModel.DecisionInformationAntichain :=
  (setup.disqualificationModel _).restrictMenu_decisionInformationAntichain _ _
    (setup.protocol_perfectRecall _)

theorem offered_bounded (omits : Bool) :
    (setup.offeredProtocol omits).BoundedHorizon (instructionCount setup.program + 1) :=
  restrictAvailable.boundedHorizon (setup.protocol_bounded _)

theorem abstract_bounded :
    setup.abstractProtocol.BoundedHorizon (instructionCount setup.program + 1) :=
  setup.offered_bounded false

/-- Sequential equilibrium of the abstract game, with utility
read from the terminal state's initial parameter and public outcome. Terminal
continuations use the canonical bounded source horizon. -/
abbrev AbstractSequentialEquilibrium [Finite Player] {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (abstract : setup.abstractModel.BehavioralAssessment) : Prop :=
  abstract.IsSequentialEquilibrium setup.abstract_decision_antichain
    setup.abstract_bounded.wellFoundedHistories
    (fun who final => (setup.protocolReadout final.state).elim 0
      (fun terminal => utility (setup.parameterOutcome parameter terminal) who))

/-- After an action that abstract play does not offer, every play ends with a failed reveal of the
player who took it. -/
theorem deviation_failedReveals_pos [Finite Player]
    (admission : AdmissionRules setup.program) (wellFormed : setup.WellFormed)
    (certificate : (setup.disqualificationProtocol admission).WellFoundedHistories)
    [∀ who, DecidableEq ((setup.disqualificationModel admission).InfoState who)]
    (profile : ∀ who, (setup.disqualificationModel admission).BehavioralPolicy who)
    (who : Player) (site : setup.abstractModel.InformationSite who)
    (action : (setup.disqualificationModel admission).Choice who
      ((setup.abstractRestriction admission).site who site).1)
    (extra : action ∉ Set.range ((setup.abstractRestriction admission).choice who site.1))
    (history : setup.abstractModel.InformationHistory who site.1) :
    ∀ final ∈ ((setup.disqualificationModel admission).runBehavioralTerminalFrom certificate
        (Profile.update (sig := (setup.disqualificationModel admission).behavioralSignature) profile
          who ((profile who).commit ((setup.abstractRestriction admission).site who site).1 action))
        ((setup.abstractRestriction admission).history history.1)).support,
      ∃ terminal, setup.protocolReadout final.state = some terminal ∧
        1 ≤ failedReveals setup.program who (publicOutcome setup.program terminal) := by
  have active : (setup.disqualificationProtocol admission).active history.1.state who :=
    InformationModel.InformationSite.active (M := setup.abstractModel) site history
  have siteView : site.1 = setup.protocolObserve who history.1.state :=
    history.2.symm.trans (setup.offered_info who history.1.trace)
  have unintended : action.1 ∉ setup.abstractMenu who (setup.protocolObserve who history.1.state) :=
    siteView ▸ fun permitted => extra ⟨⟨action.1, permitted⟩, Subtype.ext rfl⟩
  have closed := (setup.disqualificationModel admission).runBehavioralTerminalFrom_commit_closed
    certificate profile who action _ (((setup.abstractRestriction admission).observed who
      history.1).trans (congrArg ((setup.abstractRestriction admission).information who) history.2))
    (setup.not_terminal_of_active _ active) (setup.OwesFailureState who)
    (setup.owesFailureState_step who admission) fun joint legal chosen target reached => by
      cases offered : action.1 with
      | none =>
          have permitted := legal.2 who
          rw [chosen, offered] at permitted
          exact (permitted active).elim
      | some selected =>
          exact setup.owesFailureState_of_deviation admission who
            (setup.regularState_trace wellFormed history.1.trace) joint legal
            (chosen.trans offered) (offered ▸ unintended) target reached
  intro final supported
  obtain ⟨owed, stopped⟩ := closed final supported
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

/-- **Abstract-game preservation.** For a well-formed setup with finite
commitment payload types and a finite initial law, every sequential equilibrium
of the abstract game has a sequential equilibrium of the game with disqualification under any
sitewise commitment admission and the forfeit pass, with a forfeit no smaller
than the payoff range. The source
equilibrium extends the abstract strategy and transports the abstract belief at
every abstract information set, reached or not. It has the abstract joint law of
terminal store and payoff, and no reveal fails on any history it reaches. -/
theorem abstract_forfeit_sequentialEquilibrium_preserved [Finite Player]
    (admission : AdmissionRules setup.program)
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (forfeit : ℝ) (range : setup.TerminalPayoffSpread admission parameter utility forfeit)
    (abstractTerminates : setup.abstractProtocol.WellFoundedHistories)
    (sourceTerminates :
      (setup.disqualificationProtocol admission).WellFoundedHistories)
    (abstract : setup.abstractModel.BehavioralAssessment)
    (equilibrium : abstract.IsSequentialEquilibrium setup.abstract_decision_antichain
      abstractTerminates
      (fun who final => (setup.protocolReadout final.state).elim 0
        (fun state => utility (setup.parameterOutcome parameter state) who))) :
    ∃ target : (setup.disqualificationModel
        admission).BehavioralAssessment,
      target.IsSequentialEquilibrium (setup.decision_antichain _) sourceTerminates
        (fun who final => (setup.protocolReadout final.state).elim 0
          (fun state => forfeitUtility setup.program forfeit utility
            (setup.parameterOutcome parameter state) who)) ∧
      (setup.abstractRestriction admission).ExtendsProfile abstract.strategy target.strategy ∧
      (∀ who site, target.belief who ((setup.abstractRestriction admission).site who site) =
        (abstract.belief who site).map
          ((setup.abstractRestriction admission).informationHistory who site)) ∧
      (∀ final ∈ ((setup.disqualificationModel
          admission).runBehavioralTerminalFrom sourceTerminates
            target.strategy
            (setup.disqualificationProtocol
              admission).initHistory).support,
        ∀ terminal, setup.protocolReadout final.state = some terminal →
          ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
      ((setup.disqualificationModel
          admission).runBehavioralTerminalFrom sourceTerminates
            target.strategy
            (setup.disqualificationProtocol admission).initHistory).map
          (fun final => (setup.protocolReadout final.state,
            fun who => (setup.protocolReadout final.state).elim 0
              (fun state => forfeitUtility setup.program forfeit utility
                (setup.parameterOutcome parameter state) who))) =
        (setup.abstractModel.runBehavioralTerminalFrom abstractTerminates abstract.strategy
            setup.abstractProtocol.initHistory).map
          (fun final => (setup.protocolReadout final.state,
            fun who => (setup.protocolReadout final.state).elim 0
              (fun state => utility (setup.parameterOutcome parameter state) who))) := by
  classical
  let restriction := setup.abstractRestriction admission
  have : Finite (setup.disqualificationProtocol admission).History :=
    setup.finite_history finite _
  have : Finite setup.abstractProtocol.History :=
    Finite.of_injective restriction.history
      restriction.history.injective
  let abstractPayoff : Player → setup.abstractProtocol.History → ℝ :=
    fun who final => (setup.protocolReadout final.state).elim 0
      (fun state => utility (setup.parameterOutcome parameter state) who)
  let disqualificationGamePayoff : Player →
      (setup.disqualificationProtocol admission).History → ℝ :=
    fun who final => (setup.protocolReadout final.state).elim 0
      (fun state => forfeitUtility setup.program forfeit utility
        (setup.parameterOutcome parameter state) who)
  have matching : ∀ who (history : setup.abstractProtocol.History),
      disqualificationGamePayoff who (restriction.history history) =
        abstractPayoff who history := by
    intro who history
    change (setup.protocolReadout history.state).elim 0 _ =
      (setup.protocolReadout history.state).elim 0 _
    cases read : setup.protocolReadout history.state with
    | none => rfl
    | some terminal =>
        have zero := setup.failedReveals_eq_zero_of_regularState
          (setup.regularState_trace wellFormed history.trace) who read
        change forfeitUtility setup.program forfeit utility
          (setup.parameterOutcome parameter terminal) who =
            utility (setup.parameterOutcome parameter terminal) who
        simp only [forfeitUtility, parameterOutcome] at zero ⊢
        simp [zero]
  let comparator : ∀ who (site : setup.abstractModel.InformationSite who),
      (setup.disqualificationModel admission).Choice who
        (restriction.site who site).1 →
        PMF (setup.abstractModel.Choice who site.1) :=
    fun _ _ _ => PMF.pure (Classical.arbitrary _)
  obtain ⟨target, sequential, agrees, beliefs, historyLaw, jointDistribution⟩ :=
    restriction.sequentialEquilibrium_extends_of_comparator_unclocked
      setup.abstract_decision_antichain abstractTerminates sourceTerminates
      (setup.uniformReference finite _) (setup.uniformReference_fullyMixed finite _)
      (setup.protocol_decisionRecall _) abstractPayoff disqualificationGamePayoff matching
        comparator
      (by
        intro sourceProfile targetProfile _ who site action extra history
        have deviation := setup.deviation_failedReveals_pos admission wellFormed sourceTerminates
          targetProfile who site action extra history
        calc _ = expect (setup.abstractModel.runBehavioralTerminalFrom abstractTerminates
                (Profile.update (sig := setup.abstractModel.behavioralSignature) sourceProfile who
                  ((sourceProfile who).withLaw site.1 (comparator who site action)))
                history.1)
              (fun _ => expect ((setup.disqualificationModel
                admission).runBehavioralTerminalFrom
                  sourceTerminates
                  (Profile.update (sig := (setup.disqualificationModel
                    admission).behavioralSignature)
                    targetProfile who
                    ((targetProfile who).commit
                      (restriction.site who site).1
                      action))
                  (restriction.history history.1))
                  (disqualificationGamePayoff who)) :=
              (expect_constant _ _).symm
          _ ≤ _ := by
            refine expect_mono (fun reached supported => ?_) (payoffIntegrable_constant _ _)
              (payoffIntegrable_of_finite _ _)
            obtain ⟨abstractTerminal, abstractRead⟩ :=
              setup.exists_protocolReadout_of_terminal admission
                (setup.abstractModel.runBehavioralTerminalFrom_support_terminal abstractTerminates
                  _ _ reached supported)
            refine expect_le_const _ _ (payoffIntegrable_of_finite _ _) _ (fun final deviated => ?_)
            obtain ⟨terminal, read, positive⟩ := deviation final deviated
            change (setup.protocolReadout final.state).elim 0 _ ≤
              (setup.protocolReadout reached.state).elim 0 _
            rw [read, abstractRead]
            change forfeitUtility setup.program forfeit utility
              (setup.parameterOutcome parameter terminal) who ≤
                utility (setup.parameterOutcome parameter abstractTerminal) who
            have finalStopped := InformationModel.runBehavioralTerminalFrom_support_terminal
              (setup.disqualificationModel admission) sourceTerminates _ _ final deviated
            have reachedStopped := InformationModel.runBehavioralTerminalFrom_support_terminal
              setup.abstractModel abstractTerminates _ _ reached supported
            have spread := range final (restriction.history reached)
              finalStopped reachedStopped who
            have nonnegative := range final final finalStopped finalStopped who
            have lowerRead : setup.protocolReadout (restriction.history reached).state =
                some abstractTerminal := abstractRead
            simp only [read, lowerRead, Option.elim_some] at spread
            simp only [read, Option.elim_some, sub_self] at nonnegative
            have count : (1 : ℝ) ≤ (failedReveals setup.program who
                (setup.parameterOutcome parameter terminal).2 : ℝ) :=
              Nat.one_le_cast.mpr positive
            simp only [forfeitUtility]
            nlinarith)
      abstract equilibrium
  refine ⟨target, sequential, agrees, beliefs, ?_, ?_⟩
  · intro final reached terminal read who
    rw [← historyLaw, PMF.support_map] at reached
    obtain ⟨abstractFinal, _, rfl⟩ := reached
    exact setup.failedReveals_eq_zero_of_regularState
      (setup.regularState_trace wellFormed abstractFinal.trace) who read
  · have readouts := congrArg (PMF.map fun pair => (setup.protocolReadout pair.1.state, pair.2))
      jointDistribution
    simp only [PMF.map_comp] at readouts
    exact readouts.symm

/-- At a genuine abstract history, a debt-free legal successor used an abstract local option. -/
theorem abstract_option_of_not_owesFailure
    (admission : AdmissionRules setup.program) (wellFormed : setup.WellFormed)
    (history : setup.abstractProtocol.History) (joint : Player → Option (OwnAction Player L))
    (legal : (setup.disqualificationProtocol admission).Legal history.state joint)
    (who : Player) (after : setup.ProtocolState)
    (selected : after ∈ ((setup.disqualificationProtocol admission).step history.state
      ⟨joint, legal⟩).support) (debtFree : ¬ setup.OwesFailureState who after) :
    joint who ∈ setup.abstractMenu who (setup.protocolObserve who history.state) := by
  cases chosen : joint who with
  | none =>
      have option := (setup.disqualificationProtocol admission).legalOption_of_legal legal who
      rw [chosen] at option
      have abstractOption : LegalOption setup.abstractProtocol history.state who none := option
      have menu := (setup.abstractModel.menu_adequate who history.trace none).mpr abstractOption
      rw [setup.offered_info who history.trace] at menu
      exact menu
  | some action =>
      by_contra new
      exact debtFree (setup.owesFailureState_of_deviation admission who
        (setup.regularState_trace wellFormed history.trace) joint legal chosen new after selected)

end Vegas.SourceProgram.Setup
