module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphDistribution
public import Vegas.Compile.EventGraphSourceResidual
public import Vegas.Ledger.Response.SilentAction
public import Vegas.Source.DisclosureBehavioral

@[expose] public section

/-! # Realizability of compiled graph profiles

On every reachable graph configuration, a compiled authentic disclosure can open its binding.
This certificate uses graph reachability and the residual source program at that configuration.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {profile : BehavioralProfile setup.program}

/-- Authentic source disclosures compile to effective graph actions at a reached prefix. -/
private theorem SourceResidual.actionDistribution_effective {rank : Nat}
    {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config) (event : setup.informationGraph.EventId)
    (atRank : event.val = rank)
    (authenticWhole : ∀ who, (profile who).AuthenticDisclosures setup.program)
    (action : setup.informationGraph.Action event)
    (member : action ∈ (EventGraph.actionDistribution (compileEventProfile setup.program profile)
      config event).support) : EffectiveAction config event action := by
  obtain ⟨program, point, source, reads⟩ := residual
  have counted := point.count_eq
  cases program with
  | ret payoffs =>
      have := event.isLt
      simp only [eventCount] at counted
      omega
  | sample name fresh distribution next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atRank
      unfold EffectiveAction
      rw [EventGraphRuntime.nodeView_eq_sample point.sample_layout point.sample_code]
      trivial
  | commit name owner fresh guard next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atRank
      unfold EffectiveAction
      rw [EventGraphRuntime.nodeView_eq_bind point.commit_layout point.commit_code]
      trivial
  | reveal published owner name fresh selected unresolved next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atRank
      unfold EffectiveAction
      rw [EventGraphRuntime.nodeView_eq_resolve point.reveal_layout point.reveal_code]
      by_cases inactive : owner ∈ source.disqualified
      · rw [reads.reveal_distribution_of_disqualified inactive, PMF.mem_support_pure_iff] at member
        subst member
        intro requested
        simp only [cast_cast, cast_eq] at requested
        cases requested
      · rw [reads.reveal_distribution inactive] at member
        obtain ⟨disclose, chosen, rfl⟩ := PMF.support_map .. ▸ member
        intro requested
        simp only [cast_cast, cast_eq] at requested
        subst requested
        have opens : (source.state.get selected).isSuccess = true := by
          simpa [Config.view, sourceObserve, Env.get] using
            (point.authentic authenticWhole owner).1 rfl (source.view owner) inactive true chosen
        cases result : source.state.get selected with
        | failure => simp only [result, PublicationResult.isSuccess] at opens; cases opens
        | success value =>
            exact ⟨value, by simpa only [result, cellValue] using
              reads.checkpoint.agrees selected⟩

/-- Compiling a profile with authentic disclosures supplies the graph-level realizability
certificate on every configuration reachable from the compiled input law. -/
theorem compileEventProfile_realizable
    (authentic : ∀ who, (profile who).AuthenticDisclosures setup.program) :
    RealizableProfile (graph := setup.informationGraph) (setup.initialDistribution.map
      setup.eventInputs)
      (compileEventProfile setup.program profile) := by
  intro inputs supported config reachable
  obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
  have hasResidual : ∃ rank, Nonempty (SourceResidual setup profile rank config) := by
    induction reachable with
    | initial => exact ⟨0, ⟨SourceResidual.initial setup profile initial⟩⟩
    | step _ previousEvent previousReady previousAction after moved ih =>
        obtain ⟨rank, ⟨before⟩⟩ := ih
        obtain ⟨after, _⟩ := before.step previousEvent previousReady previousAction after moved
        exact ⟨rank + 1, ⟨after⟩⟩
  obtain ⟨rank, ⟨residual⟩⟩ := hasResidual
  intro event ready action chosen
  have ordered : config.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => setup.informationGraph.sequentialize_mem_completed_iff_lt_of_ready
      _ ready⟩
  exact residual.actionDistribution_effective event
    (ordered.unique residual.reads.checkpoint.ordered) authentic action chosen

end Vegas
