module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphSourceResidual
public import Vegas.Compile.EventGraphSourceStep
public import Vegas.Compile.EventGraphDistribution

@[expose] public section

/-! # Successful openings of effective source disclosure policies -/

noncomputable section

namespace Vegas

open SourceProgram EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {profile : BehavioralProfile setup.program}

private theorem SourceResidual.supported_opening_succeeds {rank : Nat}
    {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config)
    (event : setup.informationGraph.EventId) (atRank : event.val = rank)
    {owner : Player} (effective : residual.EffectiveDisclosures owner) {payload : L.Ty}
    {binding : FieldRef setup.informationGraph.layout (.binding owner payload)}
    {checks : List (GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    (codeEq : cast (congrArg (EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks)
    (action : setup.informationGraph.Action event)
    (chosen : action ∈ (actionDistribution (compileEventProfile setup.program profile)
      config event).support)
    (disclose : (cast (congrArg EventField.Action outputEq) action : Bool) = true) :
    ∃ value, EventCode.resolveOutput? binding checks true config.store =
      some (.success value) := by
  obtain ⟨program, point, source, reads⟩ := residual
  have counted := point.count_eq
  cases program with
  | ret payoffs =>
      have := event.isLt
      simp only [eventCount] at counted
      omega
  | sample name fresh distribution next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atRank
      cases outputEq.symm.trans point.sample_layout
  | commit name bindingOwner fresh guard next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atRank
      cases outputEq.symm.trans point.commit_layout
  | @reveal Γ names published author name openedType fresh selected unresolved next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atRank
      obtain rfl : payload = openedType :=
        EventField.publication.inj (outputEq.symm.trans point.reveal_layout)
      obtain ⟨rfl, bindingEq, rfl⟩ := EventCode.resolve.inj (codeEq.symm.trans point.reveal_code)
      obtain rfl := eq_of_heq bindingEq
      by_cases inactive : owner ∈ source.disqualified
      · rw [reads.reveal_distribution_of_disqualified inactive, PMF.mem_support_pure_iff] at chosen
        rw [chosen, cast_cast, cast_eq] at disclose
        cases disclose
      · rw [reads.reveal_distribution inactive] at chosen
        obtain ⟨flag, supported, rfl⟩ := PMF.support_map .. ▸ chosen
        simp only [cast_cast, cast_eq] at disclose
        subst flag
        have safe := effective.1 rfl (source.view owner) inactive true supported
        rw [effectiveDisclosureView_observe] at safe
        have compiled := compiled_disclosure_result (graph := setup.informationGraph)
          published selected source point.refs config.store reads.checkpoint.agrees true
        rw [ite_eq_right inactive, EventCode.resolveOutput?_playerStore, reads.registry,
          reads.revelations] at compiled
        cases result : disclosureResult published selected source true with
        | failure =>
            simp [effectiveDisclosure, result] at safe
        | success value =>
            exact ⟨value, by simpa only [result] using compiled⟩

/-- Every supported true resolution action of a player whose source policy has
effective disclosures publishes successfully. This holds at every reachable ready graph
configuration, including configurations reached by arbitrary other actions. -/
theorem compileEventProfile_supported_opening_succeeds
    (inputs : setup.informationGraph.Inputs)
    (present : inputs ∈ (setup.initialDistribution.map setup.eventInputs).support)
    (config : setup.informationGraph.Config) (reachable : config.Reachable inputs)
    (event : setup.informationGraph.EventId) (ready : config.cut.Ready event)
    {owner : Player}
    (effective : (profile owner).EffectiveDisclosures setup.program []
      (Revelations.initial setup.context))
    {payload : L.Ty}
    {binding : FieldRef setup.informationGraph.layout (.binding owner payload)}
    {checks : List (GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    (codeEq : cast (congrArg (EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks)
    (action : setup.informationGraph.Action event)
    (chosen : action ∈ (actionDistribution (compileEventProfile setup.program profile)
      config event).support)
    (disclose : (cast (congrArg EventField.Action outputEq) action : Bool) = true) :
    ∃ value, EventCode.resolveOutput? binding checks true config.store =
      some (.success value) := by
  obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ present
  have existsResidual : ∃ rank, ∃ residual : SourceResidual setup profile rank config,
      residual.EffectiveDisclosures owner := by
    clear ready chosen
    induction reachable with
    | initial => exact ⟨0, SourceResidual.initial setup profile initial, effective⟩
    | step _ previousEvent previousReady previousAction after moved ih =>
        obtain ⟨rank, before, beforeEffective⟩ := ih
        obtain ⟨next, nextEffective⟩ :=
          before.step_effective beforeEffective previousEvent previousReady previousAction
            after moved
        exact ⟨rank + 1, next, nextEffective⟩
  obtain ⟨rank, residual, residualEffective⟩ := existsResidual
  have ordered : config.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => config.cut.mem_completed_iff_lt_of_ready ready⟩
  exact residual.supported_opening_succeeds event
    (ordered.unique residual.reads.checkpoint.ordered) residualEffective (outputEq := outputEq)
    codeEq action chosen disclose

end Vegas
