module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.BarrierBlocks
public import Vegas.EventGraph.RunKey
public import Vegas.Ledger.Concurrent.BindingRun
public import Vegas.Ledger.Event.PublicationTimeliness
public import Vegas.Ledger.ProgramOrder.SoleEvent
public import Vegas.Ledger.Event.Untouched
public import Vegas.Ledger.Event.TerminalRuns
public import Vegas.Ledger.Outcome.Accepted
public import Vegas.EventGraph.RevealRuns

@[expose] public section

/-! # Results of the prefix clients from any completed prefix

Clients that open every accepted commitment keep the canonical continuation law across runs of
commitments, runs of reveals and random draws.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Effective-opening clients retain the canonical terminal continuation law throughout a
publication interval. Repeated owners are allowed. -/
theorem effective_publication_block_outcomeDistribution
    {horizon turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    {Outcome : Type*} (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (start finish : Nat)
    (publications : ∀ event : graph.EventId,
      start ≤ event.val → event.val < finish →
      (graph.outputLayout event).IsPublication)
    (barrier : ∀ event : graph.EventId, event.val = finish →
      ¬ (graph.outputLayout event).IsPublication)
    (origin : (app).Execution)
    (inside : InBlock start finish origin.application.config)
    (supported : origin ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler
      (turnPolicy timeouts leaks bound turns firstTurnTiming (effectiveOpening profile))
      origin.environmentRecall.length).support)
    (bounded : origin.environmentRecall.length ≤ horizon)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntilHorizon scheduler
      (turnPolicy timeouts leaks bound turns firstTurnTiming (effectiveOpening profile))
      (fun current => BlockDone finish current.application.config) horizon origin).support) :
    BlockDone finish final.application.config ∧
      outcomeDistribution profile read final.application.config =
        outcomeDistribution profile read origin.application.config := by
  classical
  let clients := turnPolicy timeouts leaks bound turns
    firstTurnTiming (effectiveOpening profile)
  let stop := fun current : (app).Execution => BlockDone finish current.application.config
  have shaped : BlockShaped (graph := graph) start finish := by
    intro config current running event ready
    have within : config.cut.Within start finish :=
      ⟨current.1, fun other completed => Nat.lt_of_not_ge fun later =>
        current.2 other later completed⟩
    refine ⟨Nat.le_of_not_gt fun earlier => ready.1 (current.1 event earlier), ?_⟩
    exact (relaxed.ready_lt_of_within_publications within barrier publications ready).resolve_right
      running
  have decides : OpensAcceptedPublications (effectiveOpening profile) :=
    effectiveOpening_opensAccepted profile
  let holds := fun (remaining : Nat) (current : (app).Execution) =>
    current ∈ ((app).roundsFrom (inputs.map State.initial) scheduler clients
      current.environmentRecall.length).support ∧
    current.environmentRecall.length + remaining ≤ horizon ∧
    (¬ stop current → InBlock start finish current.application.config) ∧
    outcomeDistribution profile read current.application.config =
      outcomeDistribution profile read origin.application.config
  have preserved : ∀ remaining current, holds (remaining + 1) current → ¬ stop current →
      ∀ next ∈ ((app).round scheduler clients current).support, holds remaining next := by
    intro remaining current valid running next moved
    obtain ⟨currentSupport, currentBound, currentInside, currentLaw⟩ := valid
    have readyPublication (event : graph.EventId)
        (ready : current.application.config.cut.Ready event) :
        (graph.outputLayout event).IsPublication := by
      have interval := shaped _ (currentInside running) running event ready
      exact publications event interval.1 interval.2
    have stepLaw : outcomeDistribution profile read next.application.config =
        outcomeDistribution profile read current.application.config := by
      refine (reactive_round_outcome_iff independent opens read keyed invariant
        timeouts leaks clients current readyPublication).mpr
        ?_ scheduler next moved
      intro event owner due actor _active accepted
      apply False.elim
      apply due.not_within
      exact effectivePublication_withinDeadline contract timely clients owner
        (effectiveOpening profile) decides rfl current.environmentRecall.length (by omega) current
        currentSupport event (relaxed.actorSerial event) actor due.ready
        (readyPublication event due.ready) accepted
    have length := (app).round_environmentRecall_length scheduler clients current next moved
    refine ⟨?_, by omega, ?_, stepLaw.trans currentLaw⟩
    · rw [length, (app).roundsFrom_succ]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨current, currentSupport, moved⟩
    · intro unfinished
      exact (currentInside running).path shaped
        (reactive_round_graph_steps timeouts leaks scheduler clients current next moved) unfinished
  have initial : holds (horizon - origin.environmentRecall.length) origin :=
    ⟨supported, by omega, fun _ => inside, rfl⟩
  obtain ⟨_, _, _, _, law⟩ := (app).runUntil_support_holds scheduler clients stop holds preserved
    (horizon - origin.environmentRecall.length) origin initial final reached
  have done := runUntilHorizon_stop contract clients stop
    (fun current terminal event _ => by rw [terminal]; exact Finset.mem_univ event)
    origin supported bounded final reached
  exact ⟨done, law⟩

private theorem continuation_pure_of_bind {α β : Type*} (law : PMF α) (next : α → PMF β)
    (point : β) (same : law.bind next = PMF.pure point) (value : α)
    (selected : value ∈ law.support) : next value = PMF.pure point := by
  apply pmf_eq_pure_of_support_subset_singleton
  intro result member
  have supported : result ∈ (law.bind next).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨value, selected, member⟩
  rw [same, PMF.mem_support_pure_iff] at supported
  exact supported

private theorem honest_phase_outcomeDistribution
    {horizon turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (opens : ∀ owner event (actor : graph.actor? event = some owner)
      (publication : (graph.outputLayout event).IsPublication)
      (view : graph.PlayerObservation owner) (active : owner ∉ view.disqualified),
      profile owner event actor view active = PMF.pure (EventField.openAction _ publication))
    {Outcome : Type*} (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    {rank : Nat} (origin : (app).Execution)
    (boundary : PrefixBoundary (inputs.map State.initial) scheduler
      (turnPolicy timeouts leaks bound turns
        firstTurnTiming
        (effectiveOpening (graph.prefixProfile profile))) rank origin)
    (budget : origin.environmentRecall.length ≤ horizon)
    (pending : rank < graph.order.eventCount)
    (clear : origin.application.config.disqualified = ∅) :
    let reference := effectiveOpening (graph.prefixProfile profile)
    let clients := turnPolicy timeouts leaks bound turns
      firstTurnTiming reference
    ∃ finish, rank < finish ∧ finish ≤ graph.order.eventCount ∧
      BlockShaped (graph := graph) rank finish ∧
      ((app).runUntilHorizon scheduler clients
        (fun current => BlockDone finish current.application.config) horizon origin).bind
          (fun final => outcomeDistribution reference read final.application.config) =
        outcomeDistribution reference read origin.application.config := by
  classical
  intro reference clients
  have graphCount : graph.order.eventCount = graph.order.eventCount := rfl
  let ordinary := graph.prefixProfile profile
  have opensOrdinary : ∀ owner event (actor : graph.actor? event = some owner)
      (publication : (graph.outputLayout event).IsPublication)
      (view : graph.PlayerObservation owner) (active : owner ∉ view.disqualified),
      ordinary owner event actor view active = PMF.pure (EventField.openAction _ publication) := by
    intro owner event actor publication view active
    exact opens owner event actor publication _ _
  have ordinaryIndependent : ReadyIndependent ordinary :=
    relaxed.readyIndependent_prefixProfile profile (fun owner event actor publication left right
      leftActive rightActive => (opens owner event actor publication left leftActive).trans
        (opens owner event actor publication right rightActive).symm)
  have independent : ReadyIndependent reference := ordinaryIndependent.effectiveOpening
  have ordinaryOpens : OpensPublications ordinary :=
    fun config event owner actor publication active =>
      opensOrdinary owner event actor publication (graph.playerObserve owner config) active
  have twins := erasureTwins_effectiveOpening_honest ordinary opensOrdinary
  have same (config : graph.Config) : outcomeDistribution reference read config =
      outcomeDistribution ordinary read config :=
    twins.runPlan_map_of_erase_invariant graph.canonicalScheduler read invariant _ config
  let event : graph.EventId := ⟨rank, pending⟩
  have ready : origin.application.config.cut.Ready event :=
    boundary.ordered.ready pending
  have inside (finish : Nat) (later : rank ≤ finish) :
      InBlock rank finish origin.application.config :=
    ⟨fun query early => (boundary.ordered.2 query).mpr early,
      fun query late completed => Nat.not_lt.mpr (Nat.le_trans later late)
        ((boundary.ordered.2 query).mp completed)⟩
  by_cases publication : (graph.outputLayout event).IsPublication
  · obtain ⟨finish, run⟩ := exists_revealRun publication
    refine ⟨finish, run.nonempty, run.bounded, run.shaped relaxed, ?_⟩
    have each (final : (app).Execution) (reached : final ∈ ((app).runUntilHorizon scheduler clients
        (fun current => BlockDone finish current.application.config) horizon origin).support) :
        outcomeDistribution reference read final.application.config =
          outcomeDistribution reference read origin.application.config := by
      have result := effective_publication_block_outcomeDistribution
        (turns := turns) scheduler bound relaxed
        contract timely ordinary ordinaryIndependent ordinaryOpens read keyed invariant rank finish
        run.publications run.closed origin (inside finish run.nonempty.le) boundary.supported
          budget final reached
      exact (same _).trans (result.2.trans (same _).symm)
    calc
      _ = ((app).runUntilHorizon scheduler clients
          (fun current => BlockDone finish current.application.config) horizon origin).bind
            (fun _ => outcomeDistribution reference read origin.application.config) :=
        bind_congr_on_support _ each
      _ = _ := PMF.bind_const _ _
  · by_cases publicOutput : (graph.outputLayout event).IsPublic
    · have ownerless : graph.actor? event = none := by
        cases node : nodeView graph event with
        | bind owner payload outputEq codeEq =>
            rw [outputEq] at publicOutput
            exact publicOutput.elim
        | resolve owner payload binding checks outputEq codeEq =>
            exact (publication (by rw [outputEq]; trivial)).elim
        | sample payload law outputEq codeEq =>
            change (graph.nodes event).actor = none
            rw [← EventCode.actor_cast outputEq (graph.nodes event), codeEq]
            rfl
      have solitary : graph.Solitary event := fun cut _ otherReady eventReady =>
        relaxed.ready_alone_of_not_publication cut publicOutput publication eventReady otherReady
      have leading : graph.Leading event := by
        intro cut other eventReady unfinished
        exact Nat.le_of_not_gt fun earlier => unfinished (eventReady.2
          (relaxed.keeps (barrierOrder_public_event graph.outputLayout earlier publicOutput)
            (Or.inr publication)))
      have shaped : BlockShaped (graph := graph) rank (rank + 1) := by
        intro config within running query queryReady
        have eventPending : event ∉ config.cut.completed := by
          intro completed
          apply running
          intro other below
          rcases Nat.lt_or_ge other.val rank with earlier | later
          · exact within.1 other earlier
          · have sameEvent : other = event := Fin.ext (by dsimp only [event]; omega)
            rwa [sameEvent]
        have eventReady : config.cut.Ready event :=
          ⟨eventPending, fun prior member => within.1 prior (graph.order.predecessor_lt member)⟩
        have sameEvent := solitary config.cut queryReady eventReady
        subst query
        exact ⟨le_rfl, Nat.lt_succ_self _⟩
      refine ⟨rank + 1, by omega, by omega, shaped, ?_⟩
      let first := fun current : (app).Execution => BlockDone (rank + 1) current.application.config
      let second := fun current : (app).Execution => event ∈
          current.application.config.cut.completed
      have stopping : (app).runUntilHorizon scheduler clients first horizon origin =
          (app).runUntilHorizon scheduler clients second horizon origin := by
        apply (app).runUntil_stop_congr scheduler clients first second
          (fun current => BlockDone rank current.application.config)
        · intro current earlier
          constructor
          · exact fun done => done event (by dsimp only [event]; omega)
          · intro done query below
            rcases Nat.lt_or_ge query.val rank with small | large
            · exact earlier query small
            · have sameEvent : query = event := Fin.ext (by dsimp only [event]; omega)
              rwa [sameEvent]
        · intro current earlier _ next reached
          exact earlier.path (reactive_round_graph_steps timeouts leaks
            scheduler clients current next reached)
        · intro query earlier
          exact (boundary.ordered.2 query).mpr earlier
      rw [stopping]
      exact soleSegment_outcomeDistribution (turns := turns)
        scheduler delay bound contract timely reference independent read keyed clients event
        (fun _ _ => rfl) solitary leading publication origin ready boundary.supported
          (boundary.untouched event le_rfl) budget
    · obtain ⟨finish, commits⟩ := exists_commitRun publicOutput
      obtain ⟨later, bounded, bindings, barrier⟩ := commits
      change rank < finish at later
      change (∀ query : graph.EventId, rank ≤ query.val → query.val < finish →
        ∃ owner payload, graph.outputLayout query = .binding owner payload) at bindings
      have splitCount : rank + (finish - rank) = finish := Nat.add_sub_of_le later.le
      refine ⟨finish, later, bounded,
        bindingInterval_shaped relaxed rank finish bindings barrier, ?_⟩
      obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon
        scheduler
        clients origin.environmentRecall.length budget origin boundary.supported
      have inputTrace := trace
      obtain ⟨seed, _, valid⟩ := reactive_history_invariant timeouts leaks inputs horizon
        scheduler inputTrace
      have truthful : ∀ owner, OwnSubmissionsAtTurn
        timeouts leaks origin owner := by
        intro owner
        exact SubmitsAtTurn.roundsFrom timeouts leaks
          (turnPolicy_submitsAtTurn timeouts leaks bound turns firstTurnTiming reference owner)
          (inputs.map State.initial) origin.environmentRecall.length origin
            boundary.supported
      have fresh (owner : Player) := turnPolicy_freshCalls scheduler clients
        owner firstTurnTiming reference rfl origin.environmentRecall.length
          origin
          boundary.supported
      have commute : graph.prefixProfile (effectiveOpening profile) =
          reference := prefixProfile_effectiveOpening profile
      have sourceIndependent : ReadyIndependent
          (graph.prefixProfile (effectiveOpening profile)) := by
        rw [commute]
        exact independent
      have law := native_binding_block_outcomeDistribution (turns := turns)
        (budget := horizon - origin.environmentRecall.length)
        scheduler bound relaxed contract timely (effectiveOpening profile) submits.effectiveOpening
        sourceIndependent read keyed origin valid.reachable trace truthful
        (roundsFrom_activationsAnswered origin.environmentRecall.length origin boundary.supported)
        (fun owner => (fresh owner).1) (fun owner => (fresh owner).2) rank (finish - rank)
        (by omega) boundary.ordered clear
        (by simpa only [splitCount] using bindings)
        (by simpa only [splitCount] using barrier)
        (fun query lower _ => boundary.untouched query lower)
      dsimp only at law
      rw [commute, splitCount] at law
      exact law

/-- Honest source-prefix clients retain the full canonical terminal continuation law under
arbitrary reveal-relaxed dependencies, whenever that continuation has no disqualifications. -/
theorem honest_prefix_runToHorizon_outcomeDistribution
    {horizon turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (opens : ∀ owner event (actor : graph.actor? event = some owner)
      (publication : (graph.outputLayout event).IsPublication)
      (view : graph.PlayerObservation owner) (active : owner ∉ view.disqualified),
      profile owner event actor view active = PMF.pure (EventField.openAction _ publication))
    {Outcome : Type*} (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config) :
    let reference := effectiveOpening (graph.prefixProfile profile)
    let clients := turnPolicy timeouts leaks bound turns
      firstTurnTiming reference
    ∀ rank (origin : (app).Execution),
      PrefixBoundary (inputs.map State.initial) scheduler clients rank origin →
      origin.environmentRecall.length ≤ horizon →
      outcomeDistribution reference Config.disqualified origin.application.config = PMF.pure ∅ →
      ((app).runToHorizon scheduler clients horizon origin).map
        (fun final => read final.application.config) =
          outcomeDistribution reference read origin.application.config := by
  classical
  intro reference clients rank origin
  have graphCount : graph.order.eventCount = graph.order.eventCount := rfl
  generalize leftEq : horizon - origin.environmentRecall.length = left
  induction left using Nat.strong_induction_on generalizing rank origin with
  | ind left ih =>
    intro boundary budget safe
    by_cases terminal : origin.application.config.cut.Terminal
    · have exactRead (final : (app).Execution) (member : final ∈
          ((app).runToHorizon scheduler clients horizon origin).support) :
          read final.application.config = read origin.application.config :=
        congrArg read (runRounds_config_eq_of_terminal scheduler clients _ origin final terminal
          member)
      have pure : ((app).runToHorizon scheduler clients horizon origin).map
          (fun final => read final.application.config) =
            PMF.pure (read origin.application.config) :=
        (map_congr_on_support _ exactRead).trans (pmf_map_fun_const _ _)
      have remaining := origin.application.config.terminal_iff_remaining_zero.mp terminal
      exact pure.trans (by simp only [outcomeDistribution, remaining, EventGraph.runPlan,
        PMF.pure_map])
    · have pending : rank < graph.order.eventCount := by
        by_contra after
        have exactRank : rank = graph.order.eventCount := by have := boundary.ordered.1; omega
        apply terminal
        apply origin.application.config.terminal_iff_remaining_zero.mpr
        simp only [Config.remaining, boundary.ordered.card, exactRank]
        omega
      have currentClear := disqualified_eq_empty_of_outcomeDistribution reference
        origin.application.config safe
      let paired := fun config : graph.Config => (read config, config.disqualified)
      have pairedKey (a b : graph.Config) (same : runKey a = runKey b) : paired a = paired b := by
        exact Prod.ext (keyed a b same)
          (disqualified_eq_of_completionOf_eq (congrArg (fun key => key.2.2) same))
      have pairedInvariant (config : graph.Config) : paired config.erase = paired config :=
        Prod.ext (invariant config) config.erase_disqualified
      obtain ⟨finish, later, endBound, shaped, phaseLaw⟩ := honest_phase_outcomeDistribution
        (turns := turns)
        scheduler bound relaxed contract timely profile submits opens paired pairedKey
          pairedInvariant
        origin boundary budget pending currentClear
      let stop := fun current : (app).Execution => BlockDone finish current.application.config
      let phase := (app).runUntilHorizon scheduler clients stop horizon origin
      change phase.bind (fun final => outcomeDistribution reference paired
        final.application.config) =
        outcomeDistribution reference paired origin.application.config at phaseLaw
      have mapDisqualified (config : graph.Config) :
          (outcomeDistribution reference paired config).map Prod.snd =
            outcomeDistribution reference Config.disqualified config := by
        exact PMF.map_comp _ _ _
      have mapRead (config : graph.Config) :
          (outcomeDistribution reference paired config).map Prod.fst =
            outcomeDistribution reference read config := by
        exact PMF.map_comp _ _ _
      have phaseDisqualifications : phase.bind (fun final =>
          outcomeDistribution reference Config.disqualified final.application.config) =
            PMF.pure ∅ := by
        calc
          _ = (phase.bind (fun final =>
              outcomeDistribution reference paired final.application.config)).map Prod.snd := by
            simp only [PMF.map_bind, mapDisqualified]
          _ = (outcomeDistribution reference paired origin.application.config).map Prod.snd :=
            congrArg (PMF.map Prod.snd) phaseLaw
          _ = _ := (mapDisqualified _).trans safe
      have phaseRead : phase.bind (fun final =>
          outcomeDistribution reference read final.application.config) =
            outcomeDistribution reference read origin.application.config := by
        calc
          _ = (phase.bind (fun final =>
              outcomeDistribution reference paired final.application.config)).map Prod.fst := by
            simp only [PMF.map_bind, mapRead]
          _ = (outcomeDistribution reference paired origin.application.config).map Prod.fst :=
            congrArg (PMF.map Prod.fst) phaseLaw
          _ = _ := mapRead _
      rw [(app).runToHorizon_eq_runUntilHorizon_bind scheduler clients stop, PMF.map_bind]
      calc
        _ = phase.bind (fun final => outcomeDistribution reference read final.application.config)
          := by
          apply bind_congr_on_support _
          intro final reached
          have safeFinal := continuation_pure_of_bind phase
            (fun next => outcomeDistribution reference Config.disqualified next.application.config)
              ∅
            phaseDisqualifications final reached
          have clearFinal := disqualified_eq_empty_of_outcomeDistribution reference
            final.application.config
            safeFinal
          have done : stop final := runUntilHorizon_stop contract clients stop
            (fun current completed query _ => by
              change current.application.config.cut.completed = Finset.univ at completed
              rw [completed]
              exact Finset.mem_univ query) origin
            boundary.supported budget final reached
          have inside : InBlock rank finish origin.application.config :=
            ⟨fun query earlier => (boundary.ordered.2 query).mpr earlier,
              fun query beyond completed => Nat.not_lt.mpr (Nat.le_trans later.le beyond)
                ((boundary.ordered.2 query).mp completed)⟩
          have within := blockRun_within_of_clear timeouts leaks
            scheduler clients stop shaped (fun _ done => done)
            (horizon - origin.environmentRecall.length) origin final
            (boundary.ordered.within later.le) reached clearFinal
          have finalPrefix := within.isPrefix endBound done
          have future := blockRun_untouched shaped scheduler clients stop (fun _ done => done)
            (horizon - origin.environmentRecall.length) origin final inside
            (fun event beyond => boundary.untouched event (Nat.le_trans later.le beyond)) reached
          obtain ⟨used, withinBudget, rounds, lengthEq⟩ := (app).runUntil_runRounds scheduler
              clients
            stop (horizon - origin.environmentRecall.length) origin final reached
          have finalSupport := (app).roundsFrom_runUntil scheduler clients
            (inputs.map State.initial)
            stop (horizon - origin.environmentRecall.length) origin final boundary.supported reached
          have finalBudget : final.environmentRecall.length ≤ horizon := by omega
          have usedPositive : 0 < used := by
            by_contra zero
            have usedZero : used = 0 := by omega
            subst used
            cases (PMF.mem_support_pure_iff _ _).mp rounds
            let event : graph.EventId := ⟨rank, pending⟩
            exact (Nat.lt_irrefl rank) ((boundary.ordered.2 event).mp
              (done event (by dsimp only [event]; omega)))
          exact ih (horizon - final.environmentRecall.length) (by omega) finish final rfl
            ⟨finalSupport, finalPrefix, future⟩ finalBudget safeFinal
        _ = _ := phaseRead

/-- At initialization, a canonical law without disqualifications transfers the complete honest
native law. -/
theorem honest_prefix_roundsFrom_outcomeDistribution
    {horizon turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
      (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (submits : graph.SubmitsBindings profile)
    (opens : ∀ owner event (actor : graph.actor? event = some owner)
      (publication : (graph.outputLayout event).IsPublication)
      (view : graph.PlayerObservation owner) (active : owner ∉ view.disqualified),
      profile owner event actor view active = PMF.pure (EventField.openAction _ publication))
    {Outcome : Type*} (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (safe : (inputs.map State.initial).bind (fun state => outcomeDistribution
      (effectiveOpening (graph.prefixProfile profile)) Config.disqualified
        state.config) = PMF.pure ∅) :
    let reference := effectiveOpening (graph.prefixProfile profile)
    let clients := turnPolicy timeouts leaks bound turns
      firstTurnTiming reference
    ((app).roundsFrom (inputs.map State.initial) scheduler clients horizon).map
      (fun final => read final.application.config) =
        (inputs.map State.initial).bind
          (fun state => outcomeDistribution reference read state.config) := by
  classical
  intro reference clients
  unfold ReactiveApplication.roundsFrom
  rw [PMF.map_bind]
  apply bind_congr_on_support _
  intro state selected
  let execution := ReactiveApplication.Execution.initial app state
  have supported : execution ∈ ((app).roundsFrom (inputs.map State.initial) scheduler
    clients
      execution.environmentRecall.length).support := by
    change execution ∈ ((app).roundsFrom (inputs.map State.initial) scheduler clients 0).support
    rw [ReactiveApplication.roundsFrom, PMF.support_bind]
    exact Set.mem_iUnion₂.mpr ⟨state, selected, by
      simp only [ReactiveApplication.runRounds, PMF.mem_support_pure_iff]
      rfl⟩
  have ordered : state.config.cut.IsPrefix 0 := by
    obtain ⟨seed, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp selected
    exact EventOrder.Cut.empty_isPrefix _
  have boundary : PrefixBoundary (inputs.map State.initial) scheduler clients 0 execution := by
    refine ⟨supported, ordered, ?_⟩
    intro event _ owner entry member
    cases member
  have safeState := continuation_pure_of_bind (inputs.map State.initial)
    (fun state => outcomeDistribution reference Config.disqualified state.config) ∅ safe state
      selected
  exact honest_prefix_runToHorizon_outcomeDistribution (turns := turns) scheduler bound relaxed
    contract
    timely profile
    submits
    opens read keyed invariant 0 execution boundary (Nat.zero_le _) safeState

end Vegas
