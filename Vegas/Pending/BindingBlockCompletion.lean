module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.FirstTurnDeadline
public import Vegas.Pending.BindingRecords
public import Vegas.Pending.BindingTableSampling
public import Vegas.EventGraph.BarrierBlocks
public import Vegas.EventGraph.BindingPrefixObservation
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.Pending.CanonicalOutcomePublication

@[expose] public section

/-! # Exact native completion of a private binding block

A fixed submitted binding stays within its protected inclusion window. Fixed
binding clients therefore finish a private interval without defaults and recover
the complete sampled graph key, even when physical completions have another order.
The original raw anchor may come from a different reference profile. A selected
compiled subfamily can finish the interval after the remaining owners' records
are complete; its service facts are retained from that same original anchor.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- A fixed submitted binding stays within its deadline after an arbitrary initialized
boundary at which that event was untouched. Other native clients remain arbitrary. -/
theorem fixedBinding_withinDeadline_runRounds {horizon remaining count : Nat}
    {scheduler : (app).Scheduler}
    {delay bound : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (event : graph.EventId)
    (unique : graph.OwnerSolitary event)
    (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload))
    (fixed : ∀ view active, reference owner event
      (EventCode.actor_eq_of_binding (graph.nodes event) binding) view active =
      PMF.pure (cast (congrArg EventField.Action binding.symm) (some result)))
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    (execution next : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨remaining + count, none, execution⟩))
    (truthful : OwnSubmissionsAtTurn timeouts leaks execution owner)
    (answered : ActivationsAnswered timeouts leaks execution)
    (calls : OwnFreshCalls bound execution owner)
    (once : OneCallPerEvent execution owner)
    (untouched : Untouched event execution)
    (reached : next ∈ ((app).runRounds scheduler players count execution).support)
    (ready : next.application.config.cut.Ready event) :
    next.application.WithinDeadline timeouts event := by
  have owned := EventCode.actor_eq_of_binding (graph.nodes event) binding
  refine firstTurn_withinDeadline_runRounds contract timely players owner reference event unique
    follows execution next trace truthful answered calls once owned ?_ ?_ reached ready
  · rintro ⟨entry, member, turn⟩
    exact (untouched owner entry member
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1).elim
  intro config _ _ active action supported
  rw [actionDistribution_of_actor reference config owned, dite_eq_right active, fixed,
    PMF.mem_support_pure_iff] at supported
  subst action
  have code : cast (congrArg (EventCode graph.layout) binding)
      (graph.nodes event) = .bind owner payload := by
    generalize cast (congrArg (EventCode graph.layout) binding)
      (graph.nodes event) = code
    cases code
    rfl
  have node := nodeView_eq_bind binding code
  simp only [EffectiveAction, SilentAction, node, cast_cast, cast_eq, reduceCtorEq,
    not_false_eq_true, and_self]

/-- Once all bindings outside the compiled subfamily have completed, live clients finish the
remaining private interval without a default. Every deadline is justified from
the original block anchor, rather than from a newly initialized frozen profile. -/
theorem fixedBinding_block_endpoint
    {horizon budget used turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (serial : graph.ActorSerial)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (reference : graph.BehavioralProfile) (compiled : Player → Prop)
    (players : Player → (app).Policy)
    (follows : ∀ owner, compiled owner → players owner =
      turnPolicy timeouts leaks bound turns
        firstTurnTiming reference owner)
    (anchor : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨budget, none, anchor⟩))
    (truthful : ∀ owner, compiled owner → OwnSubmissionsAtTurn timeouts leaks anchor owner)
    (answered : ActivationsAnswered timeouts leaks anchor)
    (calls : ∀ owner, compiled owner → OwnFreshCalls bound anchor owner)
    (once : ∀ owner, compiled owner → OneCallPerEvent anchor owner)
    (start finish : Nat) (shaped : BlockShaped (graph := graph) start finish)
    (bounded : finish ≤ graph.order.eventCount)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (fixed : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish → ∀ owner,
      (owned : graph.actor? event = some owner) → compiled owner →
      ∃ (payload : L.Ty)
        (binding : graph.outputLayout event = .binding owner payload)
        (result : PublicationResult (L.Val payload)),
        ∀ view active, reference owner event owned view active =
          PMF.pure (cast (congrArg EventField.Action binding.symm) (some result)))
    (untouched : ∀ owner, compiled owner → ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      graph.actor? event = some owner → Untouched event anchor)
    (current : (app).Execution)
    (counted : used ≤ budget)
    (supported : current ∈ ((app).runRounds scheduler players used anchor).support)
    (clear : current.application.config.defaulted = ∅)
    (inside : InBlock start finish current.application.config)
    (completed : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish → ∀ owner,
      graph.actor? event = some owner → ¬ compiled owner →
        event ∈ current.application.config.cut.completed)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntil scheduler players
      (fun next => BlockDone finish next.application.config) (budget - used) current).support) :
    final.application.config.defaulted = ∅ ∧
      final.application.config.cut.IsPrefix finish ∧
      ∃ extra, used + extra ≤ budget ∧
        final ∈ ((app).runRounds scheduler players (used + extra) anchor).support := by
  classical
  let stop := fun next : (app).Execution => BlockDone finish next.application.config
  let holds := fun (remaining : Nat) (next : (app).Execution) =>
    ∃ extra, used + extra + remaining = budget ∧
      next ∈ ((app).runRounds scheduler players (used + extra) anchor).support ∧
      next.application.config.defaulted = ∅ ∧ next.application.config.cut.Within start finish ∧
      ∀ event : graph.EventId, start ≤ event.val → event.val < finish → ∀ owner,
        graph.actor? event = some owner → ¬ compiled owner →
          event ∈ next.application.config.cut.completed
  have preserved : ∀ remaining next, holds (remaining + 1) next → ¬ stop next →
      ∀ later ∈ ((app).round scheduler players next).support, holds remaining later := by
    intro remaining next valid running later moved
    obtain ⟨extra, accounted, supportedNext, clearNext, within, alreadyDone⟩ := valid
    have insideNext : InBlock start finish next.application.config :=
      ⟨within.1, fun event late done => Nat.not_lt.mpr late (within.2 event done)⟩
    have readyBounds (event : graph.EventId) (ready : next.application.config.cut.Ready event) :
        start ≤ event.val ∧ event.val < finish := shaped _ insideNext running event ready
    have currentBindings (event : graph.EventId) (ready : next.application.config.cut.Ready event) :
        ∃ owner payload, graph.outputLayout event = .binding owner payload :=
      bindings event (readyBounds event ready).1 (readyBounds event ready).2
    have deadlines (event : graph.EventId) (ready : next.application.config.cut.Ready event) :
        next.application.WithinDeadline timeouts event := by
      obtain ⟨owner, _payload, binding⟩ := currentBindings event ready
      have actor := EventCode.actor_eq_of_binding (graph.nodes event) binding
      have ownerCompiled : compiled owner := by
        by_contra outside
        exact ready.1 (alreadyDone event (readyBounds event ready).1
          (readyBounds event ready).2 owner actor outside)
      obtain ⟨payload, binding, result, constant⟩ := fixed event
        (readyBounds event ready).1 (readyBounds event ready).2 owner actor ownerCompiled
      have traceBudget : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
          (some ⟨(remaining + 1) + (used + extra), none, anchor⟩) := by
        simpa only [show (remaining + 1) + (used + extra) = budget by omega] using trace
      exact fixedBinding_withinDeadline_runRounds contract timely players owner reference event
        (serial event) payload binding result constant (follows owner ownerCompiled)
        anchor next traceBudget (truthful owner ownerCompiled) answered (calls owner ownerCompiled)
        (once owner ownerCompiled)
        (untouched owner ownerCompiled event (readyBounds event ready).1
          (readyBounds event ready).2 actor) supportedNext ready
    obtain ⟨clearLater, primary⟩ := reactive_round_bindings_clear
      timeouts leaks scheduler players next later clearNext
      currentBindings deadlines moved
    refine ⟨extra + 1, by omega, ?_, clearLater, ?_, ?_⟩
    · rw [show used + (extra + 1) = (used + extra) + 1 by omega,
        (app).runRounds_add scheduler players (used + extra) 1 anchor, PMF.mem_support_bind_iff]
      exact ⟨next, supportedNext, by
        simpa only [ReactiveApplication.runRounds, PMF.bind_pure] using moved⟩
    · rcases primary with same | ⟨event, ready, action, selected⟩
      · rw [same]
        exact within
      · rw [next.application.config.step_cut event ready action later.application.config selected]
        exact within.complete event ready (readyBounds event ready).2
    · intro event lower upper owner owned outside
      exact Config.Step.path_completed_mono
        (reactive_round_graph_steps timeouts leaks scheduler players
          next later moved) (alreadyDone event lower upper owner owned outside)
  have initial : holds (budget - used) current :=
    ⟨0, by omega, by simpa only [Nat.add_zero] using supported, clear,
      ⟨inside.1, fun event done => Nat.lt_of_not_ge (fun late => inside.2 event late done)⟩,
      completed⟩
  obtain ⟨remaining, extra, accounted, supportedFinal, clearFinal, withinFinal, _alreadyDone⟩ :=
    (app).runUntil_support_holds scheduler players stop holds preserved (budget - used) current
      initial final reached
  have done : BlockDone finish final.application.config := by
    rcases (app).runUntil_stopped scheduler players stop (budget - used) current final reached with
      finished | spent
    · exact finished
    have currentLength := (app).runRounds_environmentRecall_length scheduler players used anchor
      current supported
    have finalLength := (app).runRounds_environmentRecall_length scheduler players (used + extra)
      anchor final supportedFinal
    have exhausted : used + extra = budget := by omega
    obtain ⟨finalTrace⟩ := (app).raw_trace_runRounds (inputs.map State.initial) horizon
      scheduler
      players 0 (used + extra) anchor final
      (by simpa only [Nat.zero_add, exhausted] using trace) supportedFinal
    have terminal := contract.completes ⟨0, none, final⟩ finalTrace ⟨rfl, rfl⟩
    intro event _
    rw [terminal]
    exact Finset.mem_univ event
  exact ⟨clearFinal, withinFinal.isPrefix bounded done, extra, by omega, supportedFinal⟩

/-- Completing a selected compiled subfamily recovers the exact source table, retaining
all other records that were already accepted before the tail started. -/
theorem fixedBinding_block_key
    {horizon budget used turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (serial : graph.ActorSerial)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (reference : graph.BehavioralProfile) (compiled : Player → Prop)
    (players : Player → (app).Policy)
    (follows : ∀ owner, compiled owner → players owner =
      turnPolicy timeouts leaks bound turns
        firstTurnTiming reference owner)
    (anchor : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨budget, none, anchor⟩))
    (truthful : ∀ owner, compiled owner → OwnSubmissionsAtTurn timeouts leaks anchor owner)
    (answered : ActivationsAnswered timeouts leaks anchor)
    (calls : ∀ owner, compiled owner → OwnFreshCalls bound anchor owner)
    (once : ∀ owner, compiled owner → OneCallPerEvent anchor owner)
    (start finish : Nat) (shaped : BlockShaped (graph := graph) start finish)
    (ordered : anchor.application.config.cut.IsPrefix start)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (ghost : graph.Config)
    {seed : graph.Inputs}
    (anchorReach : anchor.application.config.Reachable seed)
    (ghostPath : Relation.ReflTransGen Config.Step anchor.application.config ghost)
    (ghostOrdered : ghost.cut.IsPrefix finish)
    (fixed : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish → ∀ owner,
      (owned : graph.actor? event = some owner) → compiled owner →
      ∃ (payload : L.Ty)
        (binding : graph.outputLayout event = .binding owner payload)
        (result : PublicationResult (L.Val payload)),
        (∀ view active, reference owner event owned view active =
          PMF.pure (cast (congrArg EventField.Action binding.symm) (some result))) ∧
        completionOf ghost event = some (EventGraph.completion graph event
          (some (cast (congrArg EventField.Action binding.symm) (some result)))
          (cast (congrArg EventField.Value binding.symm) result)))
    (untouched : ∀ owner, compiled owner → ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      graph.actor? event = some owner → Untouched event anchor)
    (current : (app).Execution)
    (counted : used ≤ budget)
    (supported : current ∈ ((app).runRounds scheduler players used anchor).support)
    (clear : current.application.config.defaulted = ∅)
    (inside : InBlock start finish current.application.config)
    (completed : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish → ∀ owner,
      graph.actor? event = some owner → ¬ compiled owner →
        event ∈ current.application.config.cut.completed)
    (matched : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish → ∀ owner,
      graph.actor? event = some owner → ¬ compiled owner →
        completionOf current.application.config event = completionOf ghost event)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntil scheduler players
      (fun next => BlockDone finish next.application.config) (budget - used) current).support) :
    final.application.config.defaulted = ∅ ∧ final.application.config.cut.IsPrefix finish ∧
      runKey final.application.config = runKey ghost ∧
      ∃ extra, used + extra ≤ budget ∧
        final ∈ ((app).runRounds scheduler players (used + extra) anchor).support := by
  classical
  have constant : ∀ event : graph.EventId, start ≤ event.val → event.val < finish → ∀ owner,
      (owned : graph.actor? event = some owner) → compiled owner →
      ∃ (payload : L.Ty) (binding : graph.outputLayout event = .binding owner payload)
        (result : PublicationResult (L.Val payload)),
        ∀ view active, reference owner event owned view active =
          PMF.pure (cast (congrArg EventField.Action binding.symm) (some result)) := by
    intro event lower upper owner owned selected
    obtain ⟨payload, binding, result, fixed, _⟩ := fixed event lower upper owner owned selected
    exact ⟨payload, binding, result, fixed⟩
  obtain ⟨finalClear, finalOrdered, extra, enough, finalSupport⟩ := fixedBinding_block_endpoint
    scheduler bound serial contract timely reference compiled players follows anchor trace truthful
    answered calls once start finish shaped ghostOrdered.1 bindings constant untouched current
    counted supported clear inside completed final reached
  have actualPath := reactive_runRounds_graph_steps timeouts leaks
    scheduler players (used + extra) anchor final finalSupport
  have tailPath := reactive_runUntil_graph_steps timeouts leaks
    scheduler players (fun next => BlockDone finish next.application.config) (budget - used)
    current final reached
  have records : completionOf final.application.config = completionOf ghost := by
    funext event
    by_cases early : event.val < start
    · have done := (ordered.2 event).mpr early
      obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
        ((completionOf_isSome_iff anchor.application.config event).mpr done)
      rw [Config.Step.path_completionOf_of_some actualPath event record found,
        Config.Step.path_completionOf_of_some ghostPath event record found]
    by_cases upper : event.val < finish
    · obtain ⟨owner, _payload, binding⟩ := bindings event (by omega) upper
      have actor := EventCode.actor_eq_of_binding (graph.nodes event) binding
      by_cases selected : compiled owner
      · obtain ⟨payload, binding, result, constant, expected⟩ :=
          fixed event (by omega) upper owner actor selected
        have unfinished : event ∉ anchor.application.config.cut.completed :=
          fun done => early ((ordered.2 event).mp done)
        have done : event ∈ final.application.config.cut.completed :=
          (finalOrdered.2 event).mpr upper
        rcases fixed_reference_binding_record_runRounds scheduler bound turns reference owner
            event actor payload binding result constant players (follows owner selected) anchor
            trace (truthful owner selected)
            (untouched owner selected event (by omega) upper actor) unfinished
            (used + extra) final finalSupport done with defaulted | ⟨actual, _⟩
        · simp only [finalClear, Finset.notMem_empty] at defaulted
        · exact actual.trans expected.symm
      · obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
          ((completionOf_isSome_iff current.application.config event).mpr
            (completed event (by omega) upper owner actor selected))
        exact (Config.Step.path_completionOf_of_some tailPath event record found).trans
          (found.symm.trans (matched event (by omega) upper owner actor selected))
    · rw [(completionOf_eq_none_iff final.application.config event).mpr
        (fun done => upper ((finalOrdered.2 event).mp done)),
        (completionOf_eq_none_iff ghost event).mpr
          (fun done => upper ((ghostOrdered.2 event).mp done))]
  have stores := store_eq_of_binding_paths anchor.application.config final.application.config
    ghost start finish anchorReach ordered actualPath ghostPath finalOrdered ghostOrdered bindings
    records
  have cuts : final.application.config.cut = ghost.cut := by
    apply EventOrder.Cut.ext
    ext event
    exact (finalOrdered.2 event).trans (ghostOrdered.2 event).symm
  refine ⟨finalClear, finalOrdered, ?_, extra, enough, finalSupport⟩
  change (final.application.config.cut, final.application.config.store,
    completionOf final.application.config) = (ghost.cut, ghost.store, completionOf ghost)
  rw [cuts, stores, records]

/-- Honest source-prefix clients have the exact canonical graph key law across a
private binding block, including the complete sampled joint binding table. -/
theorem native_binding_block_key_distribution
    {horizon budget turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (origin : (app).Execution)
    {seed : graph.Inputs}
    (initialReach : origin.application.config.Reachable seed)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨budget, none, origin⟩))
    (truthful : ∀ owner, OwnSubmissionsAtTurn timeouts leaks origin owner)
    (answered : ActivationsAnswered timeouts leaks origin)
    (calls : ∀ owner, OwnFreshCalls bound origin owner)
    (once : ∀ owner, OneCallPerEvent origin owner)
    (start count : Nat)
    (bounded : start + count ≤ graph.order.eventCount)
    (ordered : origin.application.config.cut.IsPrefix start)
    (clear : origin.application.config.defaulted = ∅)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + count →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (barrier : ∀ event : graph.EventId, event.val = start + count →
      (graph.outputLayout event).IsPublic)
    (untouched : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + count → Untouched event origin) :
    let reference := graph.prefixProfile profile
    ((app).runUntil scheduler
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference)
      (fun current => BlockDone (start + count) current.application.config) budget origin).map
        (fun final => runKey final.application.config) =
      (graph.runPlan (graph.policyPlan reference graph.canonicalScheduler) count
        origin.application.config).map runKey := by
  classical
  intro reference
  let finish := start + count
  let stop := fun current : (app).Execution => BlockDone finish current.application.config
  let clients := fun reference => turnPolicy timeouts leaks bound turns
    firstTurnTiming reference
  let source := graph.runPlan (graph.policyPlan reference graph.canonicalScheduler) count
    origin.application.config
  let member := fun ghost => (app).runUntil scheduler
    (clients (graph.prefixProfile (graph.freezeBindingsBefore profile start finish ghost))) stop
      budget
      origin
  have referenceSubmits : graph.SubmitsBindings reference := by
    intro who event actor observation active action selected
    exact submits who event actor _ _ action selected
  have mixed := native_binding_subfamily_mixture
    (horizon := horizon) (nativeCount := budget) (remaining := 0) (turns := turns)
    scheduler bound relaxed profile submits (fun _ => True) (fun _ => (app).silentPolicy) stop
      origin
    initialReach start count ordered clear bounded bindings (fun owner _ => truthful owner)
    (fun _ _ event lower upper _ => untouched event lower upper)
    (by simpa only [Nat.zero_add] using trace)
  simp only [ite_true] at mixed
  change (app).runUntil scheduler (clients reference) stop budget origin =
    source.bind member at mixed
  have fixedMember (ghost : graph.Config) (sampled : ghost ∈ source.support) :
      (member ghost).map (fun final => runKey final.application.config) =
        PMF.pure (runKey ghost) := by
    obtain ⟨ghostOrdered, ghostPath, _ghostClear, _ghostClean, records⟩ :=
      runPlan_submitted_binding_frame reference count start origin.application.config ordered
        clear bounded
        (fun event _ _ owner actor observation active action member =>
          referenceSubmits owner event actor observation active action member)
        bindings ghost sampled
    have fixed : ∀ event : graph.EventId, start ≤ event.val → event.val < finish →
        ∃ (owner : Player) (payload : L.Ty)
          (binding : graph.outputLayout event = .binding owner payload)
          (result : PublicationResult (L.Val payload)),
          (∀ view active,
            graph.prefixProfile (graph.freezeBindingsBefore profile start finish ghost) owner event
              (EventCode.actor_eq_of_binding (graph.nodes event) binding) view active =
              PMF.pure (cast (congrArg EventField.Action binding.symm) (some result))) ∧
          completionOf ghost event = some (EventGraph.completion graph event
            (some (cast (congrArg EventField.Action binding.symm) (some result)))
            (cast (congrArg EventField.Value binding.symm) result)) := by
      intro event lower upper
      obtain ⟨owner, payload, binding, result, record, output⟩ := records event lower upper
      refine ⟨owner, payload, binding, result, ?_, record⟩
      intro view active
      change graph.freezeBindingsBefore profile start finish ghost owner event _ _ _ = _
      apply freezeBindingsBefore_binding profile start finish ghost owner event _ _ _
        ⟨lower, upper⟩ binding result
      have castSome {α β : Type} (same : α = β) (item : α) :
          cast (congrArg Option same) (some item) = some (cast same item) := by
        cases same
        rfl
      rw [output]
      change cast (congrArg Option (congrArg EventField.Value binding))
        (some (cast (congrArg EventField.Value binding.symm) result)) = some result
      rw [castSome (congrArg EventField.Value binding)
        (cast (congrArg EventField.Value binding.symm) result)]
      simp only [cast_cast, cast_eq]
    let frozen := graph.prefixProfile (graph.freezeBindingsBefore profile start finish ghost)
    have fixedOwned : ∀ event : graph.EventId, start ≤ event.val → event.val < finish → ∀ owner,
        (owned : graph.actor? event = some owner) → True →
        ∃ (payload : L.Ty) (binding : graph.outputLayout event = .binding owner payload)
          (result : PublicationResult (L.Val payload)),
          (∀ view active, frozen owner event owned view active =
            PMF.pure (cast (congrArg EventField.Action binding.symm) (some result))) ∧
          completionOf ghost event = some (EventGraph.completion graph event
            (some (cast (congrArg EventField.Action binding.symm) (some result)))
            (cast (congrArg EventField.Value binding.symm) result)) := by
      intro event lower upper owner owned _
      obtain ⟨actor, payload, binding, result, constant, record⟩ := fixed event lower upper
      have equal : actor = owner := Option.some.inj
        ((EventCode.actor_eq_of_binding (graph.nodes event) binding).symm.trans owned)
      subst actor
      exact ⟨payload, binding, result, constant, record⟩
    have initialInside : InBlock start finish origin.application.config := by
      have within := ordered.within (show start ≤ finish by dsimp only [finish]; omega)
      exact ⟨within.1, fun event late done => Nat.not_lt.mpr late (within.2 event done)⟩
    have exactKey (final : (app).Execution) (selected : final ∈ (member ghost).support) :
        runKey final.application.config = runKey ghost := by
      have result := fixedBinding_block_key (used := 0) scheduler bound relaxed.actorSerial
        contract timely frozen (fun _ => True) (clients frozen) (fun _ _ => rfl) origin trace
        (fun owner _ => truthful owner) answered (fun owner _ => calls owner)
        (fun owner _ => once owner) start finish
        (bindingInterval_shaped relaxed start finish bindings barrier) ordered bindings ghost
        initialReach ghostPath ghostOrdered fixedOwned
        (fun _ _ event lower upper _ => untouched event lower upper) origin (Nat.zero_le _)
        (by simp only [ReactiveApplication.runRounds, PMF.mem_support_pure_iff]) clear initialInside
        (fun _ _ _ _ _ outside => (outside trivial).elim)
        (fun _ _ _ _ _ outside => (outside trivial).elim) final selected
      exact result.2.2.1
    calc
      _ = (member ghost).map (fun _ => runKey ghost) := map_congr_on_support _ exactKey
      _ = _ := pmf_map_fun_const _ _
  calc
    _ = (source.bind member).map (fun final => runKey final.application.config) :=
      congrArg (PMF.map fun final => runKey final.application.config) mixed
    _ = source.bind (fun ghost => (member ghost).map (fun final =>
        runKey final.application.config)) := PMF.map_bind _ _ _
    _ = source.bind (fun ghost => PMF.pure (runKey ghost)) :=
      bind_congr_on_support _ fixedMember
    _ = _ := PMF.bind_pure_comp _ _

/-- A private binding block preserves the canonical terminal continuation law. -/
theorem native_binding_block_outcomeDistribution
    {horizon budget turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (independent : ReadyIndependent (graph.prefixProfile profile))
    {Outcome : Type*} (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (origin : (app).Execution)
    {seed : graph.Inputs}
    (initialReach : origin.application.config.Reachable seed)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨budget, none, origin⟩))
    (truthful : ∀ owner, OwnSubmissionsAtTurn timeouts leaks origin owner)
    (answered : ActivationsAnswered timeouts leaks origin)
    (calls : ∀ owner, OwnFreshCalls bound origin owner)
    (once : ∀ owner, OneCallPerEvent origin owner)
    (start count : Nat)
    (bounded : start + count ≤ graph.order.eventCount)
    (ordered : origin.application.config.cut.IsPrefix start)
    (clear : origin.application.config.defaulted = ∅)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + count →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (barrier : ∀ event : graph.EventId, event.val = start + count →
      (graph.outputLayout event).IsPublic)
    (untouched : ∀ event : graph.EventId,
      start ≤ event.val → event.val < start + count → Untouched event origin) :
    let reference := graph.prefixProfile profile
    ((app).runUntil scheduler
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference)
      (fun current => BlockDone (start + count) current.application.config) budget origin).bind
        (fun final => outcomeDistribution reference read final.application.config) =
      outcomeDistribution reference read origin.application.config := by
  classical
  intro reference
  let law := (app).runUntil scheduler
    (turnPolicy timeouts leaks bound turns firstTurnTiming reference)
    (fun current => BlockDone (start + count) current.application.config) budget origin
  let source := graph.runPlan (graph.policyPlan reference graph.canonicalScheduler) count
    origin.application.config
  have keyLaw := native_binding_block_key_distribution (turns := turns) scheduler bound relaxed
    contract
    timely profile submits origin initialReach trace truthful answered calls once start count
    bounded ordered clear bindings barrier untouched
  change law.map (fun final => runKey final.application.config) = source.map runKey at keyLaw
  have congruent (left right : graph.Config) (same : runKey left = runKey right) :
      outcomeDistribution reference read left = outcomeDistribution reference read right :=
    outcomeDistribution_eq_of_canonicalDistribution_eq read keyed
      (independent.canonicalDistribution_congr left.remaining left right rfl same)
  let through := fun key =>
    if found : ∃ config : graph.Config, runKey config = key then
      outcomeDistribution reference read found.choose
    else outcomeDistribution reference read origin.application.config
  have factor (config : graph.Config) : through (runKey config) = outcomeDistribution reference read
    config := by
    have found : ∃ other : graph.Config, runKey other = runKey config := ⟨config, rfl⟩
    simp only [through, dite_eq_left found]
    exact congruent _ _ found.choose_spec
  calc
    _ = (law.map (fun final => runKey final.application.config)).bind through := by
      rw [PMF.bind_map]
      exact bind_congr_on_support _ (fun final _ => (factor _).symm)
    _ = (source.map runKey).bind through := congrArg (fun law => law.bind through) keyLaw
    _ = source.bind (outcomeDistribution reference read) := by
      rw [PMF.bind_map]
      exact bind_congr_on_support _ (fun config _ => factor config)
    _ = _ := runPlan_bind_outcomeDistribution reference read count origin.application.config

/-- Fixed foreign bindings remain clear up to an arbitrary block-bounded stop
whenever the focal owner remains active at that stop. -/
theorem fixedBinding_runUntil_clear_of_active
    {horizon budget used turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (serial : graph.ActorSerial)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (reference : graph.BehavioralProfile) (focal : Player)
    (players : Player → (app).Policy)
    (follows : ∀ owner, owner ≠ focal → players owner =
      turnPolicy timeouts leaks bound turns
        firstTurnTiming reference owner)
    (anchor : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨budget, none, anchor⟩))
    (truthful : ∀ owner, owner ≠ focal → OwnSubmissionsAtTurn timeouts leaks anchor owner)
    (answered : ActivationsAnswered timeouts leaks anchor)
    (calls : ∀ owner, owner ≠ focal → OwnFreshCalls bound anchor owner)
    (once : ∀ owner, owner ≠ focal → OneCallPerEvent anchor owner)
    (start finish : Nat) (shaped : BlockShaped (graph := graph) start finish)
    (bindings : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      ∃ owner payload, graph.outputLayout event = .binding owner payload)
    (fixed : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish → ∀ owner,
      (owned : graph.actor? event = some owner) → owner ≠ focal →
      ∃ (payload : L.Ty)
        (binding : graph.outputLayout event = .binding owner payload)
        (result : PublicationResult (L.Val payload)),
        ∀ view active, reference owner event owned view active =
          PMF.pure (cast (congrArg EventField.Action binding.symm) (some result)))
    (untouched : ∀ owner, owner ≠ focal → ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      graph.actor? event = some owner → Untouched event anchor)
    (current : (app).Execution)
    (counted : used ≤ budget)
    (supported : current ∈ ((app).runRounds scheduler players used anchor).support)
    (clear : current.application.config.defaulted = ∅)
    (inside : InBlock start finish current.application.config)
    (stop : (app).Execution → Prop)
    [DecidablePred stop]
    (completedStops : ∀ next, BlockDone finish next.application.config → stop next)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntil scheduler players stop (budget - used) current).support)
    (active : focal ∉ final.application.config.defaulted) :
    final.application.config.defaulted = ∅ ∧
      final.application.config.cut.Within start finish ∧ stop final ∧
      ∃ extra, used + extra ≤ budget ∧
        final ∈ ((app).runRounds scheduler players (used + extra) anchor).support := by
  classical
  let holds := fun (remaining : Nat) (next : (app).Execution) =>
    ∃ extra, used + extra + remaining = budget ∧
      next ∈ ((app).runRounds scheduler players (used + extra) anchor).support ∧
      (focal ∈ next.application.config.defaulted ∨
        (next.application.config.defaulted = ∅ ∧ next.application.config.cut.Within start finish))
  have preserved : ∀ remaining next, holds (remaining + 1) next → ¬ stop next →
      ∀ later ∈ ((app).round scheduler players next).support, holds remaining later := by
    intro remaining next valid running later moved
    obtain ⟨extra, accounted, supportedNext, safe⟩ := valid
    have supportedLater : later ∈
        ((app).runRounds scheduler players (used + (extra + 1)) anchor).support := by
      rw [show used + (extra + 1) = (used + extra) + 1 by omega,
        (app).runRounds_add scheduler players (used + extra) 1 anchor, PMF.mem_support_bind_iff]
      exact ⟨next, supportedNext, by
        simpa only [ReactiveApplication.runRounds, PMF.bind_pure] using moved⟩
    refine ⟨extra + 1, by omega, supportedLater, ?_⟩
    rcases safe with failed | ⟨clearNext, within⟩
    · exact Or.inl (Config.Step.path_defaulted_mono
        (reactive_round_graph_steps timeouts leaks scheduler players next later moved) failed)
    · have unfinished : ¬ BlockDone finish next.application.config :=
        fun done => running (completedStops next done)
      have insideNext : InBlock start finish next.application.config :=
        ⟨within.1, fun event late done => Nat.not_lt.mpr late (within.2 event done)⟩
      have readyBounds (event : graph.EventId) (ready : next.application.config.cut.Ready event) :
          start ≤ event.val ∧ event.val < finish := shaped _ insideNext unfinished event ready
      have currentBindings (event : graph.EventId) (ready : next.application.config.cut.Ready event)
          :
          ∃ owner payload, graph.outputLayout event = .binding owner payload :=
        bindings event (readyBounds event ready).1 (readyBounds event ready).2
      have deadlines (event : graph.EventId) (owner : Player)
          (ready : next.application.config.cut.Ready event)
            (owned : graph.actor? event = some owner)
          (foreign : owner ≠ focal) :
          next.application.WithinDeadline timeouts event := by
        obtain ⟨payload, binding, result, constant⟩ := fixed event
          (readyBounds event ready).1 (readyBounds event ready).2 owner owned foreign
        have traceBudget : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
            (some ⟨(remaining + 1) + (used + extra), none, anchor⟩) := by
          simpa only [show (remaining + 1) + (used + extra) = budget by omega] using trace
        exact fixedBinding_withinDeadline_runRounds contract timely players owner reference event
          (serial event) payload binding result constant (follows owner foreign) anchor next
          traceBudget (truthful owner foreign) answered (calls owner foreign) (once owner foreign)
          (untouched owner foreign event (readyBounds event ready).1
            (readyBounds event ready).2 owned) supportedNext ready
      rcases reactive_round_bindings_clear_or_focal_default
          timeouts leaks scheduler players next later focal
          clearNext currentBindings deadlines moved with failed | ⟨clearLater, primary⟩
      · exact Or.inl failed
      · right
        refine ⟨clearLater, ?_⟩
        rcases primary with same | ⟨event, ready, action, selected⟩
        · rw [same]
          exact within
        · rw [next.application.config.step_cut event ready action later.application.config selected]
          exact within.complete event ready (readyBounds event ready).2
  have initial : holds (budget - used) current :=
    ⟨0, by omega, by simpa only [Nat.add_zero] using supported, Or.inr ⟨clear,
      ⟨inside.1, fun event done => Nat.lt_of_not_ge (fun late => inside.2 event late done)⟩⟩⟩
  obtain ⟨remaining, extra, accounted, supportedFinal, safeFinal⟩ :=
    (app).runUntil_support_holds scheduler players stop holds preserved (budget - used) current
      initial final reached
  obtain ⟨clearFinal, withinFinal⟩ := safeFinal.resolve_left active
  have done : stop final := by
    rcases (app).runUntil_stopped scheduler players stop (budget - used) current final reached with
      finished | spent
    · exact finished
    have currentLength := (app).runRounds_environmentRecall_length scheduler players used anchor
      current supported
    have finalLength := (app).runRounds_environmentRecall_length scheduler players (used + extra)
      anchor final supportedFinal
    have exhausted : used + extra = budget := by omega
    obtain ⟨finalTrace⟩ := (app).raw_trace_runRounds (inputs.map State.initial) horizon
      scheduler
      players 0 (used + extra) anchor final
      (by simpa only [Nat.zero_add, exhausted] using trace) supportedFinal
    have terminal := contract.completes ⟨0, none, final⟩ finalTrace ⟨rfl, rfl⟩
    apply completedStops final
    intro event _
    rw [terminal]
    exact Finset.mem_univ event
  exact ⟨clearFinal, withinFinal, done, extra, by omega, supportedFinal⟩

end Vegas
