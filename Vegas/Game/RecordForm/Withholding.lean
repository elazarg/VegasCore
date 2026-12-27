module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.IntendedHistory
public import Vegas.Game.RecordForm.ProgramExits
public import Vegas.Game.Program.ExitPayoff

@[expose] public section

/-! # Letting players omit their actions

The game with omissions adds one choice to every turn of a program: to do nothing and fail. Whoever
plays by the strategies of a sequential equilibrium of the intended game can go on doing so. If
nobody gets less than its exit payoff in the intended game, then the equilibrium extends to one of
the game with omissions (`Vegas.SourceProgram.Setup.withholding_sequentialEquilibrium_preserved`):

* At every turn at which nobody has failed, a player decides as before and has the same beliefs.
* The law of final states and payoffs is the same.

So a strategy of the intended game lacks only the answers to a failure. The reason is that every
failure is seen at once. A turn at which nobody has failed is a turn of the intended game
(`Vegas.SourceProgram.Setup.exists_intendedSite`).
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

/-- **Play in which nobody has failed is intended play.** -/
theorem exists_intendedHistory (wellFormed : setup.WellFormed) :
    ∀ {state} (trace : (setup.offeredProtocol true).Trace state), out (setup.shown state) = ∅ →
      ∃ original : setup.intendedProtocol.History,
        setup.withholdingRestriction.history original = ⟨state, trace⟩
  | _, .start, _ => ⟨setup.intendedProtocol.initHistory, rfl⟩
  | _, .extend (source := source) prior joint legal reached, nobody => by
      have failed := failed_step wellFormed (h := ⟨source, prior⟩) legal reached
      rw [nobody] at failed
      obtain ⟨⟨start, before⟩, same⟩ := exists_intendedHistory wellFormed prior
        (Set.eq_empty_iff_forall_notMem.mpr fun who gone => (failed who).mpr (.inl gone))
      cases same
      have intended : setup.intendedProtocol.Legal start joint := by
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
      exact ⟨⟨_, .extend before joint intended reached⟩, rfl⟩

/-- **A turn at which nobody has failed is a turn of the intended game.** -/
theorem exists_intendedSite (wellFormed : setup.WellFormed) {who : Player}
    (site : (setup.offeredModel true).InformationSite who)
    (nobody : setup.failedView who site.1 = ∅) :
    ∃ original : setup.intendedModel.InformationSite who,
      setup.withholdingRestriction.site who original = site := by
  obtain ⟨info, ⟨⟨state, trace⟩, seen⟩, running, action, permitted⟩ := site
  have view : setup.protocolObserve who state = info :=
    (setup.offered_info who trace).symm.trans seen
  have active : (setup.offeredProtocol true).active state who :=
    (((setup.offeredModel true).menu_adequate who trace (some action)).mp
      (by rw [seen]; exact permitted)).1
  obtain ⟨original, same⟩ := exists_intendedHistory wellFormed trace (by
    rw [← coe_failedView who, view, nobody, Finset.coe_empty])
  have here : original.state = state := congrArg History.state same
  obtain ⟨found, observed⟩ := setup.intendedModel.exists_informationSite_of_active who original
    (here ▸ running) (here ▸ active)
  exact ⟨found, Subtype.ext (observed.trans
    ((setup.offered_info who original.trace).trans (here ▸ view)))⟩

/-- Whatever a player does at a turn of the intended game that the intended game does not offer
makes it fail. -/
private theorem failed_of_extra [Finite Player] (wellFormed : setup.WellFormed)
    [∀ who, DecidableEq ((setup.offeredModel true).InfoState who)]
    (certificate : (setup.offeredProtocol true).WellFoundedHistories)
    (profile : ∀ who, (setup.offeredModel true).BehavioralPolicy who) (who : Player)
    (site : setup.intendedModel.InformationSite who)
    (action : (setup.offeredModel true).Choice who (setup.withholdingRestriction.site who site).1)
    (extra : action ∉ Set.range (setup.withholdingRestriction.choice who site.1))
    (history : setup.intendedModel.InformationHistory who site.1) :
    ∀ final ∈ ((setup.offeredModel true).runBehavioralTerminalFrom certificate
      (Profile.update (sig := (setup.offeredModel true).behavioralSignature) profile who
        ((profile who).commit (setup.withholdingRestriction.site who site).1 action))
      (setup.withholdingRestriction.history history.1)).support,
      who ∈ out (setup.shown final.state) ∧ (setup.offeredProtocol true).terminal final.state := by
  have active : (setup.offeredProtocol true).active history.1.state who :=
    InformationModel.InformationSite.active (M := setup.intendedModel) site history
  have seen : (setup.offeredModel true).infoOf who
      (setup.withholdingRestriction.history history.1).trace =
        (setup.withholdingRestriction.site who site).1 :=
    (setup.withholdingRestriction.observed who history.1).trans
      (congrArg (setup.withholdingRestriction.information who) history.2)
  have running : ¬ (setup.offeredProtocol true).terminal history.1.state :=
    setup.not_terminal_of_active (.values setup.program) active
  refine (setup.offeredModel true).runBehavioralTerminalFrom_commit_closed certificate profile who
    action _ seen running (fun state => who ∈ out (setup.shown state))
    (fun state joint legal target gone reached => ?_) fun joint legal chosen target reached => ?_
  · cases state with
    | none => exact gone.elim
    | some state =>
        obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        exact mem_out.mpr (ProtocolState.disqualified_step _ _ _ _ moved (mem_out.mp gone))
  · refine (failed_step wellFormed (h := setup.withholdingRestriction.history history.1) legal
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
equilibrium of the intended game extends to one of the game with omissions, if nobody gets less than
its exit payoff in the intended game. As long as nobody has failed, a player decides as before and
has the same beliefs. The final states and payoffs have the same law. -/
theorem withholding_sequentialEquilibrium_preserved [Finite Player]
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (wellFormed : setup.WellFormed)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who)
    {intended : setup.intendedModel.BehavioralAssessment}
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ∃ target : (setup.offeredModel true).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (setup.offeredModel_decisionRecall true).decisionInformationAntichain
        (setup.offered_bounded true).wellFoundedHistories
        (programPayoff parameter utility disqualifiedPayoff) ∧
      (∀ who (site : (setup.offeredModel true).InformationSite who),
        setup.failedView who site.1 = ∅ →
          (target.strategy who site.1).map Subtype.val =
              (intended.strategy who site.1).map Subtype.val ∧
            ∃ original : setup.intendedModel.InformationSite who, original.1 = site.1 ∧
              (target.belief who site).map Subtype.val = (intended.belief who original).map
                fun history => setup.withholdingRestriction.history history.1) ∧
      ((setup.offeredModel true).runBehavioral target.strategy
          (instructionCount setup.program + 1)).map
          (programReadoutDisqualification setup parameter utility disqualifiedPayoff) =
        (setup.intendedModel.runBehavioral intended.strategy
          (instructionCount setup.program + 1)).map
          (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  classical
  let restriction := setup.withholdingRestriction
  have : Finite (setup.offeredProtocol true).History := setup.offered_finite_history true finite
  have : Finite setup.intendedProtocol.History := setup.intended_finite_history finite
  have mixed (who : Player) (info : setup.ProtocolView who) :
      ∃ law : PMF ((setup.offeredModel true).Choice who info), ∀ choice, choice ∈ law.support := by
    have := setup.finite_choice finite (.values setup.program) who info
    have : Finite ((setup.offeredModel true).Choice who info) := Finite.of_injective
      (β := (setup.informationModel (.values setup.program)).Choice who info)
      ((setup.offeredRestriction true (.values setup.program)).choice who info)
      (Function.Embedding.injective _)
    have := Fintype.ofFinite ((setup.offeredModel true).Choice who info)
    have : Nonempty ((setup.offeredModel true).Choice who info) := match info with
      | none => ⟨none, rfl⟩
      | some view =>
          let ⟨choice, legal⟩ := ProtocolView.offeredMenu_nonempty true who setup.program view
          ⟨choice, legal⟩
    exact ⟨uniformLaw _, mem_support_uniformLaw⟩
  choose law full using mixed
  have pays (who : Player) (history : setup.intendedProtocol.History) :=
    setup.intended_disqualificationReadoutUtility wellFormed parameter utility disqualifiedPayoff
      history who
  obtain ⟨target, sequential, agrees, beliefs, -, law⟩ :=
    restriction.sequentialEquilibrium_extends_of_comparator_unclocked
      setup.intended_decision_antichain setup.intended_bounded.wellFoundedHistories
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
              setup.exists_protocolReadout_of_terminal (.values setup.program) over
            obtain ⟨state, trace⟩ := final
            cases state with
            | none => exact gone.elim
            | some state =>
                rw [mem_out,
                  ProtocolState.disqualified_eq_of_readout setup.program state read] at gone
                refine (congrArg (fun readout => disqualificationReadoutUtility setup parameter
                  utility
                  disqualifiedPayoff readout who) read).trans_le ?_
                exact (disqualificationTerminalUtility_of_disqualified setup parameter utility
                  disqualifiedPayoff
                  gone).le
          _ = expect _ fun _ => disqualifiedPayoff who := (expect_constant _ _).symm
          _ ≤ _ := by
            refine expect_mono (fun final supported => ?_) (payoffIntegrable_constant _ _)
              (payoffIntegrable_of_finite _ _)
            obtain ⟨terminal, read⟩ := setup.exists_protocolReadout_of_terminal
              (.values setup.program)
              (setup.intendedModel.runBehavioralTerminalFrom_support_terminal _ _ _ final supported)
            exact (below final terminal read who).trans_eq (congrArg (fun readout =>
              readout.elim 0 fun terminal =>
                utility (setup.parameterOutcome parameter terminal) who) read).symm)
      intended equilibrium
  refine ⟨target, sequential, fun who site nobody => ?_, ?_⟩
  · obtain ⟨original, rfl⟩ := exists_intendedSite wellFormed site nobody
    refine ⟨?_, original, rfl, ?_⟩
    · exact (congrArg (PMF.map Subtype.val) (agrees who original)).trans (PMF.map_comp _ _ _)
    · exact (congrArg (PMF.map Subtype.val) (beliefs who original)).trans (PMF.map_comp _ _ _)
  · have readouts := congrArg (PMF.map fun pair => (setup.protocolReadout pair.1.state, pair.2))
      law
    simp only [PMF.map_comp] at readouts
    rw [← (setup.offeredModel true).runBehavioralTerminalFrom_initHistory
        (setup.offered_bounded true).wellFoundedHistories _ (setup.offered_bounded true),
      ← setup.intendedModel.runBehavioralTerminalFrom_initHistory
        setup.intended_bounded.wellFoundedHistories _ setup.intended_bounded]
    refine readouts.symm.trans (congrArg (fun read => PMF.map read _) (funext fun history => ?_))
    exact Prod.ext rfl (funext fun who => (pays who history).symm)

end Vegas.SourceProgram.Setup
