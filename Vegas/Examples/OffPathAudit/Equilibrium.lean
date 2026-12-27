module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OffPathAudit.History
public import Vegas.Examples.OffPathAudit.DecisionLaw
public import GameTheoryExtensions.Analysis.Protocol.Beliefs.PublicPrefixBelief

@[expose] public section

/-! # Incentives at the announced ledger information sets -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open Interaction Ledger GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Player

private theorem observation_at_cut (p : Player → app.Policy) (i : Player)
    (s : app.ProtocolState) (mem : s ∈ (cutLaw p i).support) :
    app.observe i s = some (activationInput markedRoot i) ∧ ¬ proto.terminal s := by
  obtain ⟨ex, hit, rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
  refine ⟨?_, fun stopped => Option.some_ne_none i stopped.2⟩
  simp only [ReactiveApplication.observe, ite_true]
  exact congrArg some (before_supported p i ex hit).input

private theorem leaked_at_activation (i : Player) :
    (activationInput markedRoot i).2.messages.leaked ≠ [] := by
  cases i <;> decide

/-- A consistent assessment gives the ledger prefix law at each announced decision,
including under a strategy that never sends the four marks. -/
theorem posterior_control (a : model.BehavioralAssessment)
    (consistent : a.IsSequentiallyConsistent (raw.decisionInformationAntichain
      (initialDistribution setup) horizon builder)) (i : Player) :
    ∃ site : model.InformationSite i,
      (a.belief i site).map (fun h => h.1.state) =
        cutLaw (raw.decodeProfile (initialDistribution setup) horizon builder a.strategy) i := by
  let := auditedSpec.finiteNature
  let _ : ∀ i (s : model.InformationSite i), Finite (model.Choice i s.1) :=
    fun i s => raw.finite_choice _ _ _ i s.1
  let p := raw.decodeProfile (initialDistribution setup) horizon builder a.strategy
  let law := model.runBehavioralFrom a.strategy (fuel i) markedHistory
  have project : law.map History.state = cutLaw p i :=
    (raw.run_map_controlSteps _ _ _ _ _ _).trans (steps_eq_cutLaw p i)
  have visits (h : proto.History) (hit : h ∈ law.support) :
      model.infoOf i h.trace = some (activationInput markedRoot i) ∧ ¬ proto.terminal h.state := by
    have atCut : h.state ∈ (cutLaw p i).support :=
      project ▸ (PMF.mem_support_map_iff ..).mpr ⟨h, hit, rfl⟩
    exact ⟨(raw.info _ _ _ i h.trace).trans (observation_at_cut p i _ atCut).1,
      (observation_at_cut p i _ atCut).2⟩
  obtain ⟨h, hit⟩ := law.support_nonempty
  let site : model.InformationSite i := ⟨some (activationInput markedRoot i),
    ⟨⟨h, (visits h hit).1⟩, (visits h hit).2, ⟨some (mark i)⟩, _, mark_allowed i _ _, rfl⟩⟩
  have ancestry (k : model.InformationHistory i site.1) :
      proto.HistoryReaches markedHistory k.1 := by
    apply marked_ancestor
    exact ⟨i, _, _, (raw.info _ _ _ i k.1.trace).symm.trans k.2, leaked_at_activation i⟩
  have posterior := model.belief_map_eq_runFrom_public_prefix
    (fun h _ draw => app.transition_support_finite _ _ _ h.state draw.1)
    a _ consistent i site markedHistory (fuel i) ancestry visits
  refine ⟨site, ?_⟩
  exact (PMF.map_comp Subtype.val (a.belief i site) History.state).symm.trans
    ((congrArg (PMF.map History.state) posterior).trans project)

private theorem finish_cut (p : Player → app.Policy) (i : Player) :
    (cutLaw p i).bind (app.finish (initialDistribution setup) horizon builder p) =
      app.finish (initialDistribution setup) horizon builder p markedControl := by
  rw [← steps_eq_cutLaw]
  exact (app.finish_after_steps _ _ _ p (fuel i) (PMF.pure markedControl)).trans (PMF.pure_bind ..)

/-- Each pure deviation from the marked control satisfies the ledger sequential
incentive comparison, even when the control has zero probability in clean play. -/
theorem marked_best_response
    {spec : ClientSpec setup deadlines leaks bounds horizon builder
      (fun _ => ()) (fun _ _ => 0) (fun _ => 0)}
    (compiled : ClientCompilation spec assessment) (i : Player) (b : Bool) :
    expect (app.finish (initialDistribution setup) horizon builder
      (Function.update compiled.clients i (fixedBit i b)) markedControl) (spec.game.payoff i) ≤
    expect (app.finish (initialDistribution setup) horizon builder compiled.clients markedControl)
      (spec.game.payoff i) := by
  obtain ⟨site, law⟩ := posterior_control compiled.assessment compiled.equilibrium.2 i
  change _ = cutLaw compiled.clients i at law
  have best := compiled.clients_sequentiallyRational i site (fixedBit i b)
    (fun _ _ _ a hit => fixedBit_allowed i b _ _ a hit)
  have finish (p : Player → app.Policy) (eq : cutLaw p i = cutLaw compiled.clients i) :
      ((compiled.assessment.belief i site).bind fun h =>
        app.finish (initialDistribution setup) horizon builder p h.1.state) =
      app.finish (initialDistribution setup) horizon builder p markedControl := by
    rw [← finish_cut p i, eq, ← law]
    exact (PMF.bind_map (compiled.assessment.belief i site) (fun h => h.1.state)
      (app.finish (initialDistribution setup) horizon builder p)).symm
  rwa [finish _ (cutLaw_update ..), finish _ rfl] at best

theorem compiled_send_rates (compiled : ClientCompilation auditedSpec assessment) :
    (probability compiled.clients first).val = (probability compiled.clients second).val ∧
    2 * (probability compiled.clients first).val ^ 2 = 1 ∧
    Irrational (probability compiled.clients first).val := by
  apply send_rates_of_ledger_comparisons
  intro i b
  have le := marked_best_response compiled i b
  change ledgerValue _ i ≤ ledgerValue _ i at le
  rw [ledgerValue_eq, ledgerValue_eq] at le
  linarith

/-- A deterministic one-ticket source equilibrium on this rational funded ledger
admits no bounded-ticket representation of any certified ledger completion. -/
theorem no_rational_completion (compiled : ClientCompilation auditedSpec assessment) :
    ¬ ∃ rows : ∀ i, RationalMenuPolicy raw i,
      (fun i => (rows i).behavioral (initialDistribution setup) horizon builder) =
        compiled.assessment.strategy := by
  rintro ⟨rows, represented⟩
  have eq := funext fun i => (compiled.clients_eq_of_rational_rows rows represented i).1
  obtain ⟨i, b, better⟩ := profitable_ledger_deviation rows
  rw [eq] at better
  exact (marked_best_response compiled i b).not_gt better

end Vegas.Examples.OffPathAudit
