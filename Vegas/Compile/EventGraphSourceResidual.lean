module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.ProgramPoint

@[expose] public section

/-! # Source residuals of actual graph configurations

A residual records the remaining source suffix at an existing graph prefix,
with its typed cells, disqualifications and original action histories. The
whole-program prefix decoder factors through that residual without running
another evaluator. Fixed actions preserve residuals and exact source-step
mass. Mixing over the compiled action law gives the original source behavioral
step, and the canonical runner preserves the decoded law of every bounded prefix.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (profile : BehavioralProfile setup.program)

/-- A reading of a graph configuration at event `rank`: a point of the program, and the
configuration of the program there. -/
structure SourceResidual (rank : Nat) (config : setup.informationGraph.Config) : Type where
  {Γ : SourceCtx Player L}
  {names : Finset VarId}
  program : SourceProgram Player L Γ names
  point : ProgramPoint setup profile program rank
  source : Config Player L Γ
  reads : point.Reads source config

/-- Every initial configuration has the whole program as its residual. -/
def SourceResidual.initial (initial : State L setup.context) :
    SourceResidual setup profile 0
      (EventGraph.Config.initial (graph := setup.informationGraph)
        (setup.eventInputs initial)) where
  program := setup.program
  point := .whole setup profile
  source := Config.initial initial
  reads := ⟨rfl, rfl, SourceCheckpoint.initial setup initial⟩

variable {setup profile}

/-- The residual decodes the configuration. -/
theorem SourceResidual.decode {rank : Nat} {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config) :
    sourceServicePrefix? setup rank config =
      some (residual.point.lift (ProtocolState.entry residual.program residual.source)) :=
  residual.reads.decode

/-- A player's residual policy discloses only bindings whose deferred checks succeed. -/
def SourceResidual.EffectiveDisclosures {rank : Nat} {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config) (who : Player) : Prop :=
  (residual.point.restProfile who).EffectiveDisclosures residual.program
    residual.source.registry residual.source.revelations

/-- A fixed graph completion preserves its typed source residual and its
exact source-step atom. The successor witness supplies the same decoder and
policy transport as the reached residual, including failed disclosures. -/
private theorem SourceResidual.step_mass_and_distribution {rank : Nat}
    {before : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.informationGraph.Action event) (after : setup.informationGraph.Config)
    (member : after ∈ (before.step event ready action).support) :
    ∃ next : SourceResidual setup profile (rank + 1) after,
      next.point.lift (ProtocolState.entry next.program next.source) ∈
        (ProtocolState.step setup.program
          (residual.point.lift (ProtocolState.entry residual.program residual.source))
          (fun _ => decodeEventAction setup.program event action)).support ∧
      (ProtocolState.step setup.program
          (residual.point.lift (ProtocolState.entry residual.program residual.source))
          (fun _ => decodeEventAction setup.program event action))
        (next.point.lift (ProtocolState.entry next.program next.source)) =
          (before.step event ready action) after ∧
      (before.step event ready action).map (sourceServicePrefix? setup (rank + 1)) =
        (ProtocolState.step setup.program
          (residual.point.lift (ProtocolState.entry residual.program residual.source))
          (fun _ => decodeEventAction setup.program event action)).map some ∧
      (∀ who, residual.EffectiveDisclosures who → next.EffectiveDisclosures who) := by
  obtain ⟨program, point, source, reads⟩ := residual
  have readyPrefix : before.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => before.cut.mem_completed_iff_lt_of_ready ready⟩
  have atEvent : event.val = rank := readyPrefix.unique reads.checkpoint.ordered
  have counted := point.count_eq
  cases program with
  | ret payoffs =>
      have := event.isLt
      simp only [eventCount] at counted
      omega
  | @sample Γ names name payload fresh distribution next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atEvent
      obtain rfl := point.eq_sampleAction action
      rw [reads.sample_step, PMF.support_map] at member
      obtain ⟨value, drawn, rfl⟩ := member
      let entered := fun drawn : L.Val payload =>
        (Sum.inr (ProtocolState.entry next (sampleSuccessor name source drawn)) :
          ProtocolState (.sample name fresh distribution next))
      have sourceLaw : ProtocolState.step setup.program
          (point.lift (ProtocolState.entry (.sample name fresh distribution next) source))
          (fun _ => none) =
            (L.evalDist distribution (sourcePublicEnv source.state)).map
              (point.lift ∘ entered) := by
        rw [point.steps, ← PMF.map_comp]
        rfl
      refine ⟨⟨next, point.afterSample, sampleSuccessor name source value, reads.sample value⟩,
        ?_, ?_, ?_, fun who effective => effective⟩
      · rw [point.sample_decode, sourceLaw, PMF.support_map]
        exact ⟨value, drawn, rfl⟩
      · rw [point.sample_decode, sourceLaw, reads.sample_step]
        have sourceInjective : Function.Injective (point.lift ∘ entered) := by
          intro first second equal
          have entries := ProtocolState.entry_injective next
            (Sum.inr_injective (point.injective equal))
          exact congrArg (fun config : Config Player L ((name, .publicData payload) :: _) =>
            config.state.get .here) entries
        have graphInjective : Function.Injective fun drawn : L.Val payload =>
            before.complete point.event (reads.ready _) point.sampleAction
              (point.sampleValue drawn) := by
          intro first second equal
          have outputs := congrArg (fun config : setup.informationGraph.Config =>
            config.outputs point.event) equal
          simp only [EventGraph.Config.complete, Function.update_self, Option.some.injEq] at outputs
          exact (cast_inj _).mp outputs
        exact (pmf_map_apply_of_injective _ sourceInjective value).trans
          (pmf_map_apply_of_injective _ graphInjective value).symm
      · rw [point.sample_decode, sourceLaw, reads.sample_step, PMF.map_comp, PMF.map_comp]
        congr 1
        funext drawnValue
        exact (reads.sample drawnValue).decode
  | @commit Γ names name owner payload fresh guard next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atEvent
      obtain ⟨choice, rfl⟩ := point.exists_commitAction action
      rw [reads.commit_step, PMF.mem_support_pure_iff] at member
      subst member
      have sourceLaw : ProtocolState.step setup.program
          (point.lift (ProtocolState.entry (.commit name owner fresh guard next) source))
          (fun _ => some (.commit owner name payload choice)) =
            PMF.pure (point.lift (.inr
              (ProtocolState.entry next (commitSuccessor name guard source choice)))) := by
        rw [point.steps]
        simp only [ProtocolState.step, ProtocolState.entry, Sum.elim_inl,
          OwnAction.binding_commit, PMF.pure_map]
      refine ⟨⟨next, point.afterCommit, commitSuccessor name guard source choice,
        reads.commit choice⟩, ?_, ?_, ?_, fun who effective => effective⟩
      · rw [point.commit_decode, sourceLaw]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      · rw [point.commit_decode, sourceLaw, reads.commit_step]
        exact (PMF.pure_apply_self _).trans (PMF.pure_apply_self _).symm
      · rw [point.commit_decode, sourceLaw, reads.commit_step, PMF.pure_map, PMF.pure_map,
          (reads.commit choice).decode]
        rfl
  | @reveal Γ names published owner name payload fresh selected unresolved next =>
      obtain rfl := point.eq_event (by simp [eventCount]) atEvent
      obtain ⟨disclose, rfl⟩ := point.exists_revealAction action
      rw [reads.reveal_step, PMF.mem_support_pure_iff] at member
      subst member
      have sourceLaw : ProtocolState.step setup.program
          (point.lift (ProtocolState.entry
            (.reveal published owner name fresh selected unresolved next) source))
          (fun _ => some (.reveal owner name disclose)) =
            PMF.pure (point.lift (.inr (ProtocolState.entry next
              (revealSuccessor published selected source disclose)))) := by
        rw [point.steps]
        simp only [ProtocolState.step, ProtocolState.entry, Sum.elim_inl, OwnAction.disclosure,
          PMF.pure_map]
      refine ⟨⟨next, point.afterReveal, revealSuccessor published selected source disclose,
        reads.reveal disclose⟩, ?_, ?_, ?_, fun who effective => effective.2⟩
      · rw [point.reveal_decode, sourceLaw]
        exact (PMF.mem_support_pure_iff _ _).mpr rfl
      · rw [point.reveal_decode, sourceLaw, reads.reveal_step]
        exact (PMF.pure_apply_self _).trans (PMF.pure_apply_self _).symm
      · rw [point.reveal_decode, sourceLaw, reads.reveal_step, PMF.pure_map, PMF.pure_map,
          (reads.reveal disclose).decode]
        rfl

/-- A fixed graph completion preserves its typed source residual and its
exact source-step atom. The successor witness supplies the same decoder and
policy transport as the reached residual, including failed disclosures. -/
theorem SourceResidual.step_mass {rank : Nat} {before : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.informationGraph.Action event) (after : setup.informationGraph.Config)
    (member : after ∈ (before.step event ready action).support) :
    ∃ next : SourceResidual setup profile (rank + 1) after,
      next.point.lift (ProtocolState.entry next.program next.source) ∈
        (ProtocolState.step setup.program
          (residual.point.lift (ProtocolState.entry residual.program residual.source))
          (fun _ => decodeEventAction setup.program event action)).support ∧
      (ProtocolState.step setup.program
          (residual.point.lift (ProtocolState.entry residual.program residual.source))
          (fun _ => decodeEventAction setup.program event action))
        (next.point.lift (ProtocolState.entry next.program next.source)) =
          (before.step event ready action) after := by
  obtain ⟨next, reached, mass, _⟩ := residual.step_mass_and_distribution event ready action after
    member
  exact ⟨next, reached, mass⟩

/-- Decoding after a fixed graph action gives the exact source step law for
the decoded action, including all well-formed successors. -/
theorem SourceResidual.step_distribution {rank : Nat} {before : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.informationGraph.Action event) :
    (before.step event ready action).map (sourceServicePrefix? setup (rank + 1)) =
      (ProtocolState.step setup.program
        (residual.point.lift (ProtocolState.entry residual.program residual.source))
        (fun _ => decodeEventAction setup.program event action)).map some := by
  obtain ⟨after, member⟩ := PMF.support_nonempty (before.step event ready action)
  obtain ⟨_, _, _, law, _⟩ := residual.step_mass_and_distribution event ready action after member
  exact law

/-- Completing the ready event with any action keeps a residual, one rank
later, whose source point is reached from the previous one by the source step
of the decoded action. -/
theorem SourceResidual.step {rank : Nat} {before : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.informationGraph.Action event) (after : setup.informationGraph.Config)
    (member : after ∈ (before.step event ready action).support) :
    ∃ next : SourceResidual setup profile (rank + 1) after,
      next.point.lift (ProtocolState.entry next.program next.source) ∈
        (ProtocolState.step setup.program
          (residual.point.lift (ProtocolState.entry residual.program residual.source))
          (fun _ => decodeEventAction setup.program event action)).support := by
  obtain ⟨next, reached, _mass⟩ := residual.step_mass event ready action after member
  exact ⟨next, reached⟩

/-- A supported graph step retains a player's effective disclosure policy in the
residual, independently of the action that was taken. -/
theorem SourceResidual.step_effective {rank : Nat} {before : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    {who : Player} (effective : residual.EffectiveDisclosures who)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event)
    (action : setup.informationGraph.Action event) (after : setup.informationGraph.Config)
    (member : after ∈ (before.step event ready action).support) :
    ∃ next : SourceResidual setup profile (rank + 1) after, next.EffectiveDisclosures who := by
  obtain ⟨next, _, _, _, preserved⟩ :=
    residual.step_mass_and_distribution event ready action after member
  exact ⟨next, preserved who effective⟩

/-- A finite path of actual graph steps retains a source residual at its
actual endpoint. Each completion advances the source rank by one. -/
theorem SourceResidual.path {rank : Nat} {before after : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank before)
    (path : Relation.ReflTransGen EventGraph.Config.Step before after) :
    ∃ next, Nonempty (SourceResidual setup profile next after) := by
  induction path using Relation.ReflTransGen.head_induction_on generalizing rank with
  | refl => exact ⟨rank, ⟨residual⟩⟩
  | @head current middle moved rest ih =>
      obtain ⟨event, ready, action, member⟩ := moved
      obtain ⟨next, _⟩ := residual.step event ready action middle member
      exact ih next

/-- A source suffix embedding sends terminal points to terminal whole-program points. -/
theorem SourceResidual.lift_terminal {rank : Nat} {config : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank config) (state : ProtocolState residual.program)
    (stopped : ProtocolState.terminal residual.program state) :
    ProtocolState.terminal setup.program (residual.point.lift state) := by
  by_contra running
  have fixed : ProtocolState.step setup.program (residual.point.lift state) (fun _ => none) =
      PMF.pure (residual.point.lift state) := by
    rw [residual.point.steps, ProtocolState.step_of_terminal _ _ stopped, PMF.pure_map]
  have supported : residual.point.lift state ∈
      (ProtocolState.step setup.program (residual.point.lift state) (fun _ => none)).support := by
    rw [fixed, PMF.mem_support_pure_iff]
  have decreases := ProtocolState.remaining_step setup.program _ _ (fun _ => none) running
    supported
  omega

/-- One actual compiled behavioral event decodes to the original source
behavioral step, including chance and forced failure for a disqualified owner. -/
theorem SourceResidual.eventStep_distribution [Fintype Player] {rank : Nat}
    {before : setup.informationGraph.Config} (residual : SourceResidual setup profile rank before)
    (event : setup.informationGraph.EventId) (ready : before.cut.Ready event) :
    (EventGraph.eventStep (compileEventProfile setup.program profile) before event ready).map
        (sourceServicePrefix? setup (rank + 1)) =
      (ProtocolState.behavioralStateStep setup.program profile
        (residual.point.lift (ProtocolState.entry residual.program residual.source))).map some := by
  let point := residual.point.lift (ProtocolState.entry residual.program residual.source)
  have readyPrefix : before.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => before.cut.mem_completed_iff_lt_of_ready ready⟩
  have atRank : event.val = rank := readyPrefix.unique residual.reads.checkpoint.ordered
  have decoded := residual.decode
  change decodeSourcePrefix? setup.program _ _ _ _ rank before.store
    (decodeHistory setup.program before.history) before.disqualifications = some point at decoded
  have actor (who : Player) :
      ProtocolView.actor who setup.program (ProtocolState.observe who setup.program point) =
        (setup.informationGraph.actor? event).filter
          (fun owner => decide (owner ∉ before.disqualified)) := by
    have inside : rank < eventCount setup.program := atRank ▸ event.isLt
    have law := decodeSourcePrefix?_actor who rank setup.program _ _ _ _ _ _ _ _
      decoded inside
    rw [law, eventOwner?_eq_actor]
    exact congrArg (fun current => (setup.informationGraph.actor? current).filter
      (fun owner => decide (owner ∉ before.disqualified))) (Fin.ext atRank.symm)
  rw [EventGraph.eventStep, PMF.map_bind]
  calc
    _ = (EventGraph.actionDistribution (compileEventProfile setup.program profile) before
      event).bind
        (fun action => (ProtocolState.step setup.program point
          (fun _ => decodeEventAction setup.program event action)).map some) :=
      bind_congr_on_support _ fun action _ => residual.step_distribution event ready action
    _ = _ := by
      cases ownerEq : setup.informationGraph.actor? event with
      | none =>
          rw [EventGraph.actionDistribution_of_ownerless _ _ ownerEq, PMF.pure_bind]
          have inactive (who : Player) :
              ProtocolView.actor who setup.program (ProtocolState.observe who setup.program point)
                = none := by rw [actor, ownerEq]; rfl
          rw [ProtocolState.behavioralStateStep_of_noActor _ _ _ inactive,
            ProtocolState.step_eq_of_noActor _ _ _ inactive]
      | some owner =>
          by_cases inactive : owner ∈ before.disqualified
          · rw [EventGraph.actionDistribution_of_actor _ _ ownerEq, dite_eq_left inactive,
            PMF.pure_bind]
            have noActor : ProtocolView.actor owner setup.program
                (ProtocolState.observe owner setup.program point) = none := by
              rw [actor, ownerEq]
              simp [inactive]
            rw [ProtocolState.behavioralStateStep_of_actor_none _ _ _ owner noActor,
              ProtocolState.step_eq_of_actor_none owner _ _ _ noActor]
          · rw [EventGraph.actionDistribution_of_actor _ _ ownerEq, dite_eq_right inactive]
            have acts (who : Player) : ProtocolView.actor who setup.program
                (ProtocolState.observe who setup.program point) = some owner := by
              rw [actor, ownerEq]
              simp [inactive]
            have read := decodeViewPrefix?_eq_observe owner rank setup.program _ _ _ _
              before.store (decodeHistory setup.program before.history) before.disqualifications
              point decoded
            rw [← decodeViewPrefix?_playerStore (graph := setup.informationGraph)] at read
            have policyLaw := compilePolicyTable_map_decodeEventAction owner setup.program
              _ _ (profile owner) event (setup.informationGraph.playerStore owner before.store)
              before.disqualifications (decodeHistory setup.program before.history owner) _
              ((eventOwner?_eq_actor setup.program event).trans ownerEq) inactive
              (atRank.symm ▸ read)
            change ((compileEventProfile setup.program profile) owner event ownerEq
              (setup.informationGraph.playerObserve owner before) inactive).map
              (decodeEventAction setup.program event) = _ at policyLaw
            rw [ProtocolState.behavioralStateStep_eq_bind_of_actor _ _ _ owner acts,
              PMF.map_bind, ← policyLaw, PMF.bind_map]
            rfl

/-- The ordinary canonical graph runner, stopped after a bounded number of
events, decodes to the source behavioral law after exactly as many steps. -/
theorem SourceResidual.runPlan_prefix_distribution [Fintype Player] {rank : Nat}
    {before : setup.informationGraph.Config} (residual : SourceResidual setup profile rank before)
    (count : Nat) (bounded : rank + count ≤ eventCount setup.program) :
    (setup.informationGraph.runPlan
      (setup.informationGraph.policyPlan (compileEventProfile setup.program profile)
        setup.informationGraph.canonicalScheduler) count before).map
          (sourceServicePrefix? setup (rank + count)) =
      ((fun law => law.bind (ProtocolState.behavioralStateStep setup.program profile))^[count]
        (PMF.pure (residual.point.lift (ProtocolState.entry residual.program residual.source)))).map
          some := by
  let graph := setup.informationGraph
  let policy := compileEventProfile setup.program profile
  let plan := graph.policyPlan policy graph.canonicalScheduler
  induction count with
  | zero =>
      simp only [Nat.add_zero, EventGraph.runPlan, PMF.pure_map, Function.iterate_zero_apply,
        residual.decode]
  | succ count ih =>
      have short : rank + count ≤ eventCount setup.program := by omega
      have inside : rank + count < graph.order.eventCount := by
        change rank + count < eventCount setup.program
        omega
      let advance (decoded : Option (ProtocolState setup.program)) :=
        decoded.elim (PMF.pure none)
          (fun point => (ProtocolState.behavioralStateStep setup.program profile point).map some)
      let decode := sourceServicePrefix? setup (rank + count)
      change (graph.runPlan plan (count + 1) before).map
        (sourceServicePrefix? setup (rank + (count + 1))) = _
      calc
        _ = ((graph.runPlan plan count before).map decode).bind advance := by
          rw [EventGraph.runPlan_add, PMF.map_bind, PMF.bind_map]
          apply bind_congr_on_support _
          intro middle reached
          have path := EventGraph.runPlan_graph_steps plan count before middle reached
          obtain ⟨middleRank, ⟨next⟩⟩ := residual.path path
          have ordered := EventGraph.runPlan_canonical_isPrefix policy count rank before
            residual.reads.checkpoint.ordered short middle reached
          have exactRank : middleRank = rank + count := next.reads.checkpoint.ordered.unique ordered
          subst middleRank
          let event : graph.EventId := ⟨rank + count, inside⟩
          have ready : middle.cut.Ready event := ordered.ready inside
          have least (other : graph.EventId) (enabled : middle.cut.Ready other) : event ≤ other :=
            Nat.le_of_not_gt (fun prior => enabled.1 ((ordered.2 other).mpr prior))
          rw [EventGraph.runPlan_canonical_succ policy 0 middle ready.not_terminal
            event ready least]
          simp only [EventGraph.runPlan, PMF.bind_pure, Function.comp_apply, decode, next.decode,
            advance, Option.elim_some]
          rw [show rank + (count + 1) = rank + count + 1 by omega]
          exact next.eventStep_distribution event ready
        _ = _ := by
          change ((graph.runPlan plan count before).map
            (sourceServicePrefix? setup (rank + count))).bind advance = _
          rw [ih short, PMF.bind_map, Function.iterate_succ_apply', PMF.map_bind]
          rfl

/-- Every bounded graph prefix from compiled inputs has the original source
prefix law, retaining the complete decoded source protocol state. -/
theorem compileEventProfile_prefix_distribution [Fintype Player]
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (initial : State L setup.context) (count : Nat) (bounded : count ≤ eventCount setup.program) :
    (setup.informationGraph.runPlan
      (setup.informationGraph.policyPlan (compileEventProfile setup.program profile)
        setup.informationGraph.canonicalScheduler) count
      (EventGraph.Config.initial (setup.eventInputs initial))).map
        (sourceServicePrefix? setup count) =
      ((fun law => law.bind (ProtocolState.behavioralStateStep setup.program profile))^[count]
        (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map some := by
  simpa only [Nat.zero_add, SourceResidual.initial, ProgramPoint.whole, id_eq] using
    (SourceResidual.initial setup profile initial).runPlan_prefix_distribution count
      (by simpa only [Nat.zero_add] using bounded)

/-- The bounded prefix law holds under the setup's entire joint initial
distribution, including correlated private inputs. -/
theorem compileEventProfile_initial_prefix_distribution [Fintype Player]
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (count : Nat) (bounded : count ≤ eventCount setup.program) :
    ((setup.initialDistribution.map setup.eventInputs).bind (fun inputs =>
      setup.informationGraph.runPlan
        (setup.informationGraph.policyPlan (compileEventProfile setup.program profile)
          setup.informationGraph.canonicalScheduler) count
        (EventGraph.Config.initial inputs))).map (sourceServicePrefix? setup count) =
      (setup.initialDistribution.bind fun initial =>
        (fun law => law.bind (ProtocolState.behavioralStateStep setup.program profile))^[count]
          (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map some := by
  rw [PMF.bind_map, PMF.map_bind, PMF.map_bind]
  exact bind_congr_on_support _ fun initial _ =>
    compileEventProfile_prefix_distribution setup profile initial count bounded

end Vegas
