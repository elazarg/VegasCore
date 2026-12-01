module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLocalContinuation
public import Interaction.ReactiveFiniteAssessment
public import GameTheory.Analysis.Protocol.SupportedChoices

@[expose] public section

/-! # Physical continuation values of supported responses -/

noncomputable section
namespace Interaction.ReactiveApplication.ResponseMenu
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu) (initial : PMF app.State)
  (horizon : Nat) (scheduler : app.Scheduler) [app.FiniteNature initial scheduler]

local notation "model" => menu.information initial horizon scheduler

/-- When every history in an information set has the same physical control, every
supported decoded response attains the value of the mixed equilibrium continuation
from that control. The result also applies when the site is reached with probability zero. -/
theorem supported_response_value (a : (model).BehavioralAssessment)
    (utility : Principal → app.ProtocolState → ℝ)
    (rational : a.IsSequentiallyRational
      (menu.bounded initial horizon scheduler).wellFoundedHistories
      (fun who h => utility who h.state))
    (who : Principal) (site : (model).InformationSite who) (n : Nat) (e : app.Execution)
    (seen : site.1 = some (e.logs who, e.observe app who))
    (determined : ∀ h : (model).InformationHistory who site.1,
      h.1.state = some ⟨n, some who, e⟩) (x : app.Action) :
    let p := menu.decodeProfile initial horizon scheduler a.strategy
    x ∈ (p who (e.logs who) (e.observe app who)).support →
      expect (app.finish initial horizon scheduler p (some ⟨n, none, e.respond app who x⟩))
        (utility who) = expect (app.finish initial horizon scheduler p (some ⟨n, some who, e⟩))
          (utility who) := by
  classical
  intro p chosen
  obtain ⟨record, isSite⟩ := site
  change record = some (e.logs who, e.observe app who) at seen
  subst record
  let site : (model).InformationSite who := ⟨some (e.logs who, e.observe app who), isSite⟩
  change _ ∈ (app.decodePolicy (menu.embedPolicy initial horizon scheduler who (a.strategy who))
    (e.logs who) (e.observe app who)).support at chosen
  rw [decodePolicy, embedPolicy, PMF.map_comp] at chosen
  obtain ⟨c, supported, acts⟩ := (PMF.mem_support_map_iff ..).1 chosen
  change c.1.getD ⟨none⟩ = x at acts
  let bound := menu.bounded initial horizon scheduler
  let cert := bound.wellFoundedHistories
  let run := (model).runBehavioralTerminalFrom cert
  let value := fun h : (menu.protocol initial horizon scheduler).History => utility who h.state
  have indiff := a.supported_choice_value run site ((model).runnerFactorsAt_terminal cert
    (menu.decisionRecall initial horizon scheduler).actsOnceWhereItMatters
    (menu.informationSite_allNonterminal initial horizon scheduler who site)) value
    (rational who site) (fun _ => payoffIntegrable_of_finite _ _) c supported
  rw [InformationModel.BehavioralAssessment.continuationContextWith_value,
    InformationModel.BehavioralAssessment.continuationContextWith_value] at indiff
  simp only [Profile.update_eq_self] at indiff
  let forced := Profile.update (sig := (model).behavioralSignature) a.strategy who
    ((a.strategy who).commit site.1 c)
  have branch (h : (model).InformationHistory who site.1) :
      (run forced h.1).map History.state =
        app.finish initial horizon scheduler p (some ⟨n, none, e.respond app who x⟩) := by
    dsimp only [run]
    rw [(model).runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded cert bound]
    have enough := app.trace_bound initial horizon scheduler (menu.toRawTrace _ _ _ h.1.trace)
    have split := menu.run_local_distribution_finish_of_information initial horizon scheduler
      a.strategy h.1 who n e (determined h) site.1 h.2 (PMF.pure c) (2 * horizon)
      ((Nat.le_add_left _ _).trans enough)
    simpa only [forced, p, InformationModel.BehavioralPolicy.commit,
      InformationModel.BehavioralPolicy.withLaw, PMF.pure_map, PMF.pure_bind, acts] using split
  have incumbent (h : (model).InformationHistory who site.1) :
      (run a.strategy h.1).map History.state =
        app.finish initial horizon scheduler p (some ⟨n, some who, e⟩) := by
    dsimp only [run]
    rw [(model).runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded cert bound,
      menu.run_eq_finish, determined h]
    exact (Nat.le_add_left _ _).trans (app.trace_bound initial horizon scheduler
      (menu.toRawTrace _ _ _ h.1.trace))
  have lift (profile : (i : Principal) → (model).BehavioralPolicy i) (law : PMF app.ProtocolState)
      (projects : ∀ h : (model).InformationHistory who site.1,
        (run profile h.1).map History.state = law) :
      expect ((a.belief who site).bind fun h => run profile h.1) value =
        expect law (utility who) := by
    change expect _ (utility who ∘ (fun h : (menu.protocol initial horizon scheduler).History =>
      h.state)) = _
    rw [← expect_map, PMF.map_bind]
    simp only [projects, PMF.bind_const]
  exact (lift _ _ branch).symm.trans (indiff.trans (lift _ _ incumbent))

end Interaction.ReactiveApplication.ResponseMenu
