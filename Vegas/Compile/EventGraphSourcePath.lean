module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphSourceResidual
public import Vegas.EventGraph.PrefixConfiguration
public import GameTheoryExtensions.Math.Probability.ObservedPath

@[expose] public section

/-! # Decoding one canonical graph run at successive source instructions -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {profile : BehavioralProfile setup.program}

/-- Starting from a decoded graph checkpoint, every successive configuration on one
canonical run decodes to the corresponding state of one behavioral source execution. -/
theorem SourceResidual.runPlan_path_distribution {Obs : Type*} {rank : Nat}
    {before : setup.informationGraph.Config} (residual : SourceResidual setup profile rank before)
    (count extra : Nat) (bounded : rank + count ≤ eventCount setup.program)
    (read : Nat → Option (ProtocolState setup.program) → Obs) :
    (setup.informationGraph.runPlan (setup.informationGraph.policyPlan
      (compileEventProfile setup.program profile) setup.informationGraph.canonicalScheduler)
      (count + extra) before).map (fun final => (List.range' rank (count + 1)).map fun i =>
        read i (sourceServicePrefix? setup i (EventGraph.Config.rankPrefix i final))) =
      observedPath (fun _ => ProtocolState.behavioralStateStep setup.program profile)
        (fun i p => read i (some p)) rank count
        (residual.point.lift (ProtocolState.entry residual.program residual.source)) := by
  let graph := setup.informationGraph
  let policy := compileEventProfile setup.program profile
  let plan := graph.policyPlan policy graph.canonicalScheduler
  induction count generalizing rank before with
  | zero =>
      simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, observedPath]
      rw [map_congr_on_support _ (g := fun _ => [read rank
          (some (residual.point.lift (ProtocolState.entry residual.program residual.source)))]) ?_,
        pmf_map_fun_const]
      intro final reached
      rw [EventGraph.Config.rankPrefix_of_path residual.reads.checkpoint.ordered
        (runPlan_graph_steps plan _ before final reached), residual.decode]
  | succ count ih =>
      let point := residual.point.lift (ProtocolState.entry residual.program residual.source)
      have inside : rank < graph.order.eventCount := by
        change rank < eventCount setup.program
        omega
      let event : graph.EventId := ⟨rank, inside⟩
      have ordered := residual.reads.checkpoint.ordered
      have ready : before.cut.Ready event := ordered.ready inside
      let rest := observedPath (fun _ => ProtocolState.behavioralStateStep setup.program profile)
        (fun i p => read i (some p)) (rank + 1) count
      let resumePath := fun p : Option (ProtocolState setup.program) => p.elim (PMF.pure []) rest
      let tail := fun final : graph.Config => (List.range' (rank + 1) (count + 1)).map fun i =>
        read i (sourceServicePrefix? setup i (EventGraph.Config.rankPrefix i final))
      have keep : ∀ final ∈ (graph.runPlan plan ((count + extra) + 1) before).support,
          sourceServicePrefix? setup rank (EventGraph.Config.rankPrefix rank final) = some point :=
        fun final member => (EventGraph.Config.rankPrefix_of_path ordered
          (runPlan_graph_steps plan _ before final member)) ▸ residual.decode
      rw [show (count + 1) + extra = count + extra + 1 by omega]
      change (graph.runPlan plan ((count + extra) + 1) before).map _ = _
      rw [List.range'_succ]
      simp only [List.map_cons]
      rw [map_congr_on_support _ (g := fun final => read rank (some point) :: tail final)
        (fun final member => congrArg (fun p => read rank p :: tail final) (keep final member))]
      change (graph.runPlan plan (count + extra + 1) before).map
        (List.cons (read rank (some point)) ∘ tail) = _
      rw [← PMF.map_comp, observedPath]
      apply congrArg (PMF.map (List.cons (read rank (some point))))
      rw [runPlan_canonical_succ policy (count + extra) before ready.not_terminal event ready
        (fun other enabled => Nat.le_of_not_gt (fun prior => enabled.1 ((ordered.2 _).mpr prior))),
        PMF.map_bind]
      calc
        _ = ((eventStep policy before event ready).map
            (sourceServicePrefix? setup (rank + 1))).bind resumePath := by
          rw [PMF.bind_map]
          apply bind_congr_on_support _
          intro middle reached
          obtain ⟨action, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
          obtain ⟨next, _⟩ := residual.step event ready action middle moved
          simp only [Function.comp_apply, next.decode, resumePath, Option.elim_some]
          exact ih next (by omega)
        _ = _ := by
          rw [residual.eventStep_distribution event ready, PMF.bind_map]
          rfl

end Vegas
