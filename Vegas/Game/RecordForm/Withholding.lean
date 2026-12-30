module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.RestrictionExtension
public import Vegas.Game.Program.AbstractHistory
public import Vegas.Game.RecordForm.ProgramOmissions
public import Vegas.Game.Program.DisqualificationUtility

@[expose] public section

/-! # Letting players omit their actions

The game with omissions adds one choice to every turn of a program: to do nothing and fail. Whoever
plays by the strategies of a sequential equilibrium of the abstract game can go on doing so. If
nobody gets less than its disqualification utility in the abstract game, then the equilibrium
extends to one of the game with omissions
(`Vegas.SourceProgram.Setup.withholding_sequentialEquilibrium_preserved`):

* At every turn at which nobody has failed, a player decides as before and has the same beliefs.
* The law of final states and payoffs is the same.

So a strategy of the abstract game lacks only the answers to a failure. The reason is that every
failure is seen at once. A turn at which nobody has failed is a turn of the abstract game
(`Vegas.SourceProgram.Setup.exists_abstractSite`).
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- The players that have failed, as `who` sees it. -/
def failedView (who : Player) (view : setup.ProtocolView who) : Finset Player :=
  view.elim ∅ (ProtocolView.disqualified who setup.program)

/-- Everyone sees who has failed. -/
theorem coe_failedView (who : Player) (state : setup.ProtocolState) :
    (setup.failedView who (setup.protocolObserve who state) : Set Player) =
      out (setup.shown state) := by
  cases state with
  | none => exact Finset.coe_empty
  | some state =>
      ext player
      rw [mem_out, ← ProtocolState.disqualified_observe who]
      exact Finset.mem_coe

/-- **Play in which nobody has failed is abstract play.** -/
theorem exists_abstractHistory (wellFormed : setup.WellFormed) :
    ∀ {state} (trace : setup.omissionProtocol.Trace state), out (setup.shown state) = ∅ →
      ∃ original : setup.abstractProtocol.History,
        setup.omissionRestriction.history original = ⟨state, trace⟩
  | _, .start, _ => ⟨setup.abstractProtocol.initHistory, rfl⟩
  | _, .extend (source := source) prior joint legal reached, nobody => by
      have failed := failed_step wellFormed (h := ⟨source, prior⟩) legal reached
      rw [nobody] at failed
      obtain ⟨⟨start, before⟩, same⟩ := exists_abstractHistory wellFormed prior
        (Set.eq_empty_iff_forall_notMem.mpr fun who gone => (failed who).mpr (.inl gone))
      cases same
      have abstract : setup.abstractProtocol.Legal start joint := by
        refine ⟨legal.1, fun who => ?_⟩
        have allowed := legal.2 who
        cases chosen : joint who with
        | none =>
            rw [chosen] at allowed
            exact allowed
        | some action =>
            rw [chosen] at allowed
            refine ⟨allowed.1, ?_⟩
            cases start with
            | none => exact allowed.1.elim
            | some state =>
                exact ProtocolView.offered_false_of_sent
                  (fun fails => (failed who).mpr (.inr ⟨action, chosen, fails⟩))
                  setup.program _ allowed.2
      exact ⟨⟨_, .extend before joint abstract reached⟩, rfl⟩

/-- **A turn at which nobody has failed is a turn of the abstract game.** -/
theorem exists_abstractSite (wellFormed : setup.WellFormed) {who : Player}
    (site : setup.omissionModel.InformationSite who)
    (nobody : setup.failedView who site.1 = ∅) :
    ∃ original : setup.abstractModel.InformationSite who,
      setup.omissionRestriction.site who original = site := by
  obtain ⟨info, ⟨⟨state, trace⟩, seen⟩, running, action, permitted⟩ := site
  have view : setup.protocolObserve who state = info :=
    (setup.offered_info who trace).symm.trans seen
  have active : setup.omissionProtocol.active state who :=
    ((setup.omissionModel.menu_adequate who trace (some action)).mp
      (by rw [seen]; exact permitted)).1
  obtain ⟨original, same⟩ := exists_abstractHistory wellFormed trace (by
    rw [← coe_failedView who, view, nobody, Finset.coe_empty])
  have here : original.state = state := congrArg History.state same
  obtain ⟨found, observed⟩ := setup.abstractModel.exists_informationSite_of_active who original
    (here ▸ running) (here ▸ active)
  exact ⟨found, Subtype.ext (observed.trans
    ((setup.offered_info who original.trace).trans (here ▸ view)))⟩

/-- Whatever a player does at a turn of the abstract game that the abstract game does not offer
makes it fail. -/
private theorem failed_of_extra [Finite Player] (wellFormed : setup.WellFormed)
    [∀ who, DecidableEq (setup.omissionModel.InfoState who)]
    (certificate : setup.omissionProtocol.WellFoundedHistories)
    (profile : ∀ who, setup.omissionModel.BehavioralPolicy who) (who : Player)
    (site : setup.abstractModel.InformationSite who)
    (action : setup.omissionModel.Choice who (setup.omissionRestriction.site who site).1)
    (extra : action ∉ Set.range (setup.omissionRestriction.choice who site.1))
    (history : setup.abstractModel.InformationHistory who site.1) :
    ∀ final ∈ (setup.omissionModel.runBehavioralTerminalFrom certificate
      (Profile.update (sig := setup.omissionModel.behavioralSignature) profile who
        ((profile who).commit (setup.omissionRestriction.site who site).1 action))
      (setup.omissionRestriction.history history.1)).support,
      who ∈ out (setup.shown final.state) ∧ setup.omissionProtocol.terminal final.state := by
  have active : setup.omissionProtocol.active history.1.state who :=
    InformationModel.InformationSite.active (M := setup.abstractModel) site history
  have seen : setup.omissionModel.infoOf who
      (setup.omissionRestriction.history history.1).trace =
        (setup.omissionRestriction.site who site).1 :=
    (setup.omissionRestriction.observed who history.1).trans
      (congrArg (setup.omissionRestriction.information who) history.2)
  have running : ¬ setup.omissionProtocol.terminal history.1.state :=
    setup.not_terminal_of_active (.values setup.program) active
  refine setup.omissionModel.runBehavioralTerminalFrom_commit_closed certificate profile who
    action _ seen running (fun state => who ∈ out (setup.shown state))
    (fun state joint legal target gone reached => ?_) fun joint legal chosen target reached => ?_
  · cases state with
    | none => exact gone.elim
    | some state =>
        obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        exact mem_out.mpr (ProtocolState.disqualified_step _ _ _ _ moved (mem_out.mp gone))
  · refine (failed_step wellFormed (h := setup.omissionRestriction.history history.1) legal
      reached who).mpr (.inr ?_)
    cases offered : action.1 with
    | none =>
        have permitted := legal.2 who
        rw [chosen, offered] at permitted
        exact (permitted active).elim
    | some selected =>
        refine ⟨selected, chosen.trans offered, by_contra fun sends => extra ?_⟩
        have menu : some selected ∈ setup.offeredMenu true who site.1 := offered ▸ action.2
        refine ⟨⟨some selected, ?_⟩, Subtype.ext offered.symm⟩
        change some selected ∈ setup.offeredMenu false who site.1
        obtain ⟨view, _⟩ := site
        cases view with
        | none => exact menu
        | some view => exact ⟨menu.1, ProtocolView.offered_false_of_sent sends _ _ menu.2⟩

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (disqualifiedPayoff : Player → ℝ)

/-- **An equilibrium of a program survives if players may omit their actions.** Every sequential
equilibrium of the abstract game extends to one of the game with omissions, if nobody gets less than
its disqualification utility in the abstract game. As long as nobody has failed, a player decides as
before and has the same beliefs. The final states and payoffs have the same law. -/
theorem withholding_sequentialEquilibrium_preserved [Finite Player]
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed)
    (below : ∀ (final : setup.abstractProtocol.History) terminal,
      setup.terminalConfig? final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    {abstract : setup.abstractModel.BehavioralAssessment}
    (equilibrium : setup.AbstractSequentialEquilibrium parameter utility abstract) :
    ∃ target : setup.omissionModel.BehavioralAssessment,
      target.IsSequentialEquilibrium
        (setup.offeredModel_decisionRecall true).decisionInformationAntichain
        (setup.offered_bounded true).wellFoundedHistories
        (programPayoff parameter utility disqualifiedPayoff) ∧
      (∀ who (site : setup.omissionModel.InformationSite who),
        setup.failedView who site.1 = ∅ →
          (target.strategy who site.1).map Subtype.val =
              (abstract.strategy who site.1).map Subtype.val ∧
            ∃ original : setup.abstractModel.InformationSite who, original.1 = site.1 ∧
              (target.belief who site).map Subtype.val = (abstract.belief who original).map
                fun history => setup.omissionRestriction.history history.1) ∧
      (setup.omissionModel.runBehavioral target.strategy
          (instructionCount setup.program + 1)).map
          (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) =
        (setup.abstractModel.runBehavioral abstract.strategy
          (instructionCount setup.program + 1)).map
          (programConfigAndPayoffs setup parameter utility disqualifiedPayoff) := by
  classical
  let _ := Fintype.ofFinite Player
  let restriction := setup.omissionRestriction
  have : Finite setup.omissionProtocol.History := setup.offered_finite_history true finite
  have : Finite setup.abstractProtocol.History := setup.abstract_finite_history finite
  have mixed (who : Player) (info : setup.ProtocolView who) :
      ∃ law : PMF (setup.omissionModel.Choice who info), ∀ choice, choice ∈ law.support := by
    have := setup.finite_choice finite (.values setup.program) who info
    have : Finite (setup.omissionModel.Choice who info) := Finite.of_injective
      (β := (setup.disqualificationModel (.values setup.program)).Choice who info)
      ((setup.offeredRestriction true (.values setup.program)).choice who info)
      (Function.Embedding.injective _)
    have := Fintype.ofFinite (setup.omissionModel.Choice who info)
    have : Nonempty (setup.omissionModel.Choice who info) := match info with
      | none => ⟨none, rfl⟩
      | some view =>
          let ⟨choice, legal⟩ := ProtocolView.offeredMenu_nonempty true who setup.program view
          ⟨choice, legal⟩
    exact ⟨uniformLaw _, mem_support_uniformLaw⟩
  choose law full using mixed
  have pays (who : Player) (history : setup.abstractProtocol.History) :=
    setup.abstract_disqualificationConfigUtility wellFormed parameter utility disqualifiedPayoff
      history who
  obtain ⟨target, sequential, agrees, beliefs, -, law⟩ :=
    restriction.sequentialEquilibrium_extends_of_comparator
      setup.abstract_decision_antichain setup.abstract_bounded.wellFoundedHistories
      (setup.offered_bounded true).wellFoundedHistories (.ofStrategy law)
      (fun who site => full who site.1) (setup.offeredModel_decisionRecall true) _
      (programPayoff parameter utility disqualifiedPayoff) pays
      (fun _ _ _ => PMF.pure (Classical.arbitrary _))
      (by
        intro sourceProfile targetProfile _ who site action extra history
        have failed := failed_of_extra wellFormed (setup.offered_bounded true).wellFoundedHistories
          targetProfile who site action extra history
        calc
          _ ≤ disqualifiedPayoff who := by
            refine expect_le_const _ _ (payoffIntegrable_of_finite _ _) _ fun final supported => ?_
            obtain ⟨gone, over⟩ := failed final supported
            obtain ⟨terminal, read⟩ :=
              setup.exists_terminalConfig_of_terminal (.values setup.program) over
            obtain ⟨state, trace⟩ := final
            cases state with
            | none => exact gone.elim
            | some state =>
                rw [mem_out,
                  ProtocolState.disqualified_eq_of_terminalConfig setup.program state read] at gone
                refine (congrArg (fun decoded => disqualificationConfigUtility setup parameter
                  utility
                  disqualifiedPayoff decoded who) read).trans_le ?_
                exact (disqualificationTerminalUtility_of_disqualified setup parameter utility
                  disqualifiedPayoff
                  gone).le
          _ = expect _ fun _ => disqualifiedPayoff who := (expect_constant _ _).symm
          _ ≤ _ := by
            refine expect_mono (fun final supported => ?_) (payoffIntegrable_constant _ _)
              (payoffIntegrable_of_finite _ _)
            obtain ⟨terminal, read⟩ := setup.exists_terminalConfig_of_terminal
              (.values setup.program)
              (setup.abstractModel.runBehavioralTerminalFrom_support_terminal _ _ _ final supported)
            exact (below final terminal read who).trans_eq (congrArg (fun decoded =>
              decoded.elim 0 fun terminal =>
                utility (setup.parameterOutcome parameter terminal) who) read).symm)
      abstract equilibrium
  refine ⟨target, sequential, fun who site nobody => ?_, ?_⟩
  · obtain ⟨original, rfl⟩ := exists_abstractSite wellFormed site nobody
    refine ⟨?_, original, rfl, ?_⟩
    · exact (congrArg (PMF.map Subtype.val) (agrees who original)).trans (PMF.map_comp _ _ _)
    · exact (congrArg (PMF.map Subtype.val) (beliefs who original)).trans (PMF.map_comp _ _ _)
  · have decodeds := congrArg (PMF.map fun pair => (setup.terminalConfig? pair.1.state, pair.2))
      law
    simp only [PMF.map_comp] at decodeds
    rw [← setup.omissionModel.runBehavioralTerminalFrom_initHistory
        (setup.offered_bounded true).wellFoundedHistories _ (setup.offered_bounded true),
      ← setup.abstractModel.runBehavioralTerminalFrom_initHistory
        setup.abstract_bounded.wellFoundedHistories _ setup.abstract_bounded]
    refine decodeds.symm.trans (congrArg (fun read => PMF.map read _) (funext fun history => ?_))
    exact Prod.ext rfl (funext fun who => (pays who history).symm)

end Vegas.SourceProgram.Setup
