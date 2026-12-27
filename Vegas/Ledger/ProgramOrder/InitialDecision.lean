module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.ProgramOrder.FirstTurn
public import Vegas.Ledger.ProgramOrder.SeenEvent

@[expose] public section

/-! # Initial unilateral decisions and canonical suffixes -/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- If the first event is the only decision of the focal player, every native
deviation has the full terminal configuration law of a single graph policy. -/
theorem focal_initial_decision_config_distribution
    (timeouts : EventTimeouts graph.sequentialize)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize))
    {horizon turns : Nat} (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (delay bound : graph.sequentialize.EventId → Nat)
    (inputs : PMF graph.sequentialize.Inputs) (reference : graph.sequentialize.BehavioralProfile)
    (contract : AsyncContract timeouts leaks (inputs.map State.initial) horizon scheduler
      delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (realizable : RealizableProfile (graph := graph.sequentialize) inputs reference)
    (focal : Player) (deviation : (reactiveApplication timeouts leaks).Policy)
    (event : graph.EventId) (first : event.val = 0)
    (owned : graph.sequentialize.actor? event = some focal)
    (only : ∀ other, graph.sequentialize.actor? other = some focal → other = event) :
    let app := reactiveApplication timeouts leaks
    let players := Function.update
      (turnPolicy timeouts leaks bound turns
        firstTurnTiming reference)
      focal deviation
    ∃ policy : graph.sequentialize.BehavioralPolicy focal,
      (app.roundsFrom (inputs.map State.initial) scheduler players horizon).map
        (fun final => final.application.config) =
      inputs.bind (graph.sequentialize.runPolicies graph.sequentialize.canonicalScheduler
        (Function.update reference focal policy)) := by
  intro app players
  let G := graph.sequentialize
  let plan := fun profile => G.policyPlan profile G.canonicalScheduler
  let onward := fun profile (config : G.Config) =>
    G.runPlan (plan profile) config.remaining config
  let boundary := physicalPrefix timeouts leaks scheduler players inputs horizon
  let config := fun execution : app.Execution => Config.rankPrefix 1 execution.application.config
  obtain ⟨init, noise, factor⟩ := physicalPrefix_zero_traffic (timeouts := timeouts)
    (leaks := leaks) scheduler players inputs horizon focal
  obtain ⟨policy, _, joint⟩ := physicalPrefix_seen_policyStep scheduler bound inputs reference
    contract.completes focal deviation event
    (fun _ acting => Option.some.inj (acting.symm.trans owned)) noise
    (by simpa only [first] using factor)
  refine ⟨policy, ?_⟩
  let updated := Function.update reference focal policy
  have moved : (boundary 1).map config =
      (inputs.map Config.initial).bind (G.runPlan (plan updated) 1) := by
    have projected := congrArg (PMF.map Prod.fst) joint
    simp only [first, PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_fun_const,
      PMF.bind_pure] at projected
    rw [← init]
    exact projected
  have localLaw := eventCompletionPreservesReadout_of_event_steps (scheduler := scheduler)
    (players := players) inputs reference 1 (by
      intro other before atBoundary later within
      refine firstTurn_event_config_distribution_of_owner_follows timeouts leaks (turns := turns)
        scheduler delay bound inputs reference contract timely realizable other players
        ?_ before atBoundary within
      intro owner acting
      refine Function.update_of_ne ?_ _ _
      rintro rfl
      rw [only other acting, first] at later
      omega)
  have native : (app.roundsFrom (inputs.map State.initial) scheduler players horizon).map
      (fun final => final.application.config) =
        ((boundary 1).map config).bind (onward reference) := by
    rw [← physicalPrefix_bind_runToHorizon timeouts leaks scheduler players inputs horizon 1,
      PMF.map_bind, PMF.bind_map]
    apply bind_congr_on_support _
    intro stopped member
    have facts := physicalPrefix_supported timeouts leaks scheduler players inputs horizon
      contract.completes 1 (by have := event.isLt; omega) stopped member
    have suffix := localLaw.runToHorizon contract.completes stopped facts.boundary facts.supported
      facts.within
    rw [PMF.map_id] at suffix
    refine suffix.trans ?_
    have drained : stopped.application.config = State.drainConfig (config stopped) := facts.drained
    rw [drained]
    exact (State.drain_runPlan_canonical graph reference (State.ofConfig (config stopped))).symm
  have tails (current : G.Config) (completed : event ∈ current.cut.completed) :
      onward updated current = onward reference current := by
    refine EventGraph.runPlan_congr_of_actionDistribution G.canonicalScheduler
      (fun other => other = event) (fun current other different => ?_) current.remaining current
      (fun _ same => same.symm ▸ completed)
    cases actor : G.actor? other with
    | none => rw [EventGraph.actionDistribution_of_ownerless _ _ actor,
        EventGraph.actionDistribution_of_ownerless _ _ actor]
    | some owner =>
        have unfocal : owner ≠ focal := fun same => different (only other (same ▸ actor))
        rw [EventGraph.actionDistribution_of_actor _ _ actor,
          EventGraph.actionDistribution_of_actor _ _ actor]
        simp only [updated, Function.update_of_ne unfocal]
  rw [native, moved, PMF.bind_map, PMF.bind_bind]
  apply bind_congr_on_support _
  intro seed _
  let initial : G.Config := Config.initial seed
  have ordered : initial.cut.IsPrefix event.val := first ▸ EventOrder.Cut.empty_isPrefix _
  change (G.runPlan (plan updated) 1 initial).bind (onward reference) = onward updated initial
  rw [show G.runPlan (plan updated) 1 initial = _ from
    runPlan_one_at_prefix updated initial event ordered]
  refine Eq.trans (bind_congr_on_support _ fun next member => ?_)
    (EventGraph.runPlan_remaining_canonical_step _ initial event (ordered.ready event.isLt)
      (fun other _ => Fin.le_iff_val_le_val.mpr (by rw [first]; exact Nat.zero_le _))).symm
  obtain ⟨action, _, stepped⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
  refine (tails next ?_).symm
  rw [initial.step_cut event _ action next stepped, EventOrder.Cut.mem_complete]
  exact Or.inl rfl

end Vegas.EventGraphRuntime
