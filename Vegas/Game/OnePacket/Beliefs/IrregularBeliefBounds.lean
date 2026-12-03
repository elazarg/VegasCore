module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.BaseAssembly

@[expose] public section

/-! # Irregular histories under assembled native profiles -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime
  Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [Finite setup.intendedProtocol.History]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]

local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler

local instance irregularBeliefHistoryFintype : Fintype
    ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).History :=
  (bounds.onePacketMenu timeouts leaks).historyFintype (initialDistribution setup) horizon scheduler

open Classical in
/-- A common bound on irregular histories at debt-free forced own turns. -/
def IrregularBeliefBounds (source : setup.intendedModel.BehavioralAssessment)
    (assessment : (N).BehavioralAssessment) (error : ℝ) : Prop :=
      ∀ who (site : (N).InformationSite who),
        ¬ Vegas.FreeAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          ((N).agentAt site) →
        ¬ Vegas.OwingAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          ((N).agentAt site) →
        ∀ {past : List (application setup timeouts leaks).PlayerEntry}
          {view : (application setup timeouts leaks).PlayerView}, site.1 = some (past, view) →
        ∀ {event : setup.informationGraph.EventId},
          view.application.publicView.ownTurn? who = some event →
        expect (assessment.belief who site) (fun history =>
          if RegularTrace setup timeouts leaks bounds horizon scheduler source who
            history.1.trace then (0 : ℝ) else 1) ≤ error

open Classical in
/-- One vanishing error bounds irregular-history belief mass at every debt-free forced own turn
along the supplied fully mixed Bayes assessment sequence. -/
theorem irregular_belief_bounds_of_assembled
    (wellFormed : setup.WellFormed)
    (priors : SequentialPriorCondition setup timeouts leaks bounds horizon scheduler)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    (scale : ℕ → ℝ) (positive : ∀ n, 0 < scale n) (le_one : ∀ n, scale n ≤ 1)
    (scaleEq : ∀ n, scale n = trembleScale
      (combinedFloor setup timeouts leaks bounds horizon scheduler (sequence n))
      (2 * horizon + 2) n)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler bounds.candidateCount p))
    (target : ℕ → (N).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence
      scale positive le_one weights target)
    (mixed : ∀ n, (target n).IsFullyMixed)
    (bayes : ∀ n, BehavioralAssessment.IsBayesConsistent (N) (target n)
      ((bounds.onePacketMenu timeouts leaks).decisionRecall
        (initialDistribution setup) horizon scheduler).decisionInformationAntichain) :
    ∃ drift : ℕ → ℝ, Tendsto drift atTop (nhds 0) ∧
      ∀ n, IrregularBeliefBounds setup timeouts leaks bounds horizon scheduler
        (sequence n) (target n) (drift n) := by
  let good := fun who (site : (N).InformationSite who) =>
    ¬ Vegas.FreeAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          ((N).agentAt site) ∧
      ¬ Vegas.OwingAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          ((N).agentAt site) ∧
      ∃ (past : List (application setup timeouts leaks).PlayerEntry)
        (view : (application setup timeouts leaks).PlayerView) (event :
          setup.informationGraph.EventId),
        site.1 = some (past, view) ∧ view.application.publicView.ownTurn? who = some event
  obtain ⟨drift, limit, uniform⟩ := exists_uniform_of_sites setup timeouts leaks bounds horizon
    scheduler
    (fun n who site error => expect ((target n).belief who site) (fun history =>
      if RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace
        then (0 : ℝ) else 1) ≤ error)
    (fun _ _ _ _ _ le bound => bound.trans le) good (fun who site eligible => by
      obtain ⟨notFree, notOwing, past, view, event, atSite, turn⟩ := eligible
      have inputs := OnePacketCounterpartInputs.ofBindingRepairs (timeouts := timeouts) wellFormed
        priors sourceMixed
        positive le_one scaleEq covers coversInputs capacity weights assembled mixed notFree
        notOwing atSite turn
      exact ⟨_, onePacket_irregularVanishes setup timeouts leaks bounds horizon scheduler
        mixed bayes
        inputs, fun _ => le_rfl⟩)
  exact ⟨drift, limit, fun n who site notFree notOwing past view atSite event turn =>
    uniform n who site ⟨notFree, notOwing, past, view, event, atSite, turn⟩⟩

omit [Finite setup.intendedProtocol.History] in
open Classical in
/-- At a debt-free forced late delivery, every regular history is in the forced region. -/
theorem late_unforced_le_irregular
    (wellFormed : setup.WellFormed)
    {source : setup.intendedModel.BehavioralAssessment}
    {target : (N).BehavioralAssessment} {error : ℝ}
    (irregular : IrregularBeliefBounds setup timeouts leaks bounds horizon scheduler
      source target error)
    {who : Player} (site : (N).InformationSite who)
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((N).agentAt site))
    (keyed : ownedKeyed (FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler) (LateDeliveryAgent setup timeouts leaks bounds
        (initialDistribution setup) horizon scheduler) ((N).agentAt site)) :
    expect (target.belief who site) (fun history =>
      if ForcedState setup timeouts leaks who history.1.state then (0 : ℝ) else 1) ≤ error := by
  obtain ⟨input, atSite, event, turn⟩ := lateDelivery_input setup timeouts leaks keyed.1
  have debtFree := siteDebtFree_of_not_owing setup timeouts leaks bounds horizon scheduler notOwing
  have forced := forcedAgent_of_not_free setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler keyed.2
  refine le_trans ?_ (irregular who site keyed.2 notOwing atSite turn)
  refine expect_mono (fun history _ => ?_) (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _)
  by_cases regular : RegularTrace setup timeouts leaks bounds horizon scheduler source who
      history.1.trace
  · have own := ownCompletionsIntended_of_siteNotOwes (timeouts := timeouts) wellFormed debtFree
      history
    have inForced := forcedState_of_regular (timeouts := timeouts) wellFormed source atSite forced
      history regular own
    simp only [inForced, regular, ↓reduceIte, le_refl]
  · simp only [regular, ↓reduceIte]
    split <;> norm_num

end Vegas
