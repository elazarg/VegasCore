module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.View.Run
public import Vegas.Ledger.Client.Turn
public import Interaction.Recall.RoundCongruence
public import Vegas.Ledger.Concurrent.PhaseBoundary
public import Vegas.EventGraph.Canonical.RunKey
public import Vegas.Ledger.Event.PublicationTimeliness
public import Vegas.Ledger.Outcome.Publication
public import Vegas.EventGraph.Failure.Disqualification
public import Vegas.EventGraph.Canonical.PrefixRestriction
public import GameTheory.Math.Probability.ConditionalObservation

@[expose] public section

/-! # Surviving public phases under arbitrary deviating clients

Ordinary source-opening continuation law is an internal potential, independent
of the actual honest clients' reference. Ledger public runs preserve that
potential until the deviating player is disqualified. Surviving complete traffic has an
exact channel through the full source successor view, including nonflat runs.
-/

noncomputable section

namespace Vegas

open EventGraph Ledger GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

omit [DecidableEq Player] in
/-- Publications are visible to every player. -/
theorem fieldVisibleTo_of_publication (who : Player) {event : graph.EventId}
    (publication : (graph.outputLayout event).IsPublication) :
    graph.fieldVisibleTo who (.inr event) := by
  unfold EventGraph.fieldVisibleTo
  change (graph.outputLayout event).VisibleTo who
  generalize graph.outputLayout event = field at publication ⊢
  cases field <;> simp_all [EventField.IsPublication, EventField.VisibleTo]

/-- Against actual effective-opening clients, one raw unilateral public round
preserves the clear ordinary-opening potential unless it disqualifications the deviator.
Deadline protection is derived from the timeliness of the builder. -/
theorem publication_round_clear_or_deviator_disqualified
    {horizon turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (timely : TimelyBuilder timeouts leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (profile reference : graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (deviator : Player) (deviation : (app).Policy)
    (current next : (app).Execution)
    (supported : current ∈ ((app).roundsFrom
      (inputs.map State.initial) builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening reference)) deviator deviation)
      current.environmentRecall.length).support)
    (bounded : current.environmentRecall.length ≤ horizon)
    (law : outcomeDistribution profile Config.disqualified current.application.config = PMF.pure ∅)
    (publications : ∀ event, current.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (moved : next ∈ ((app).round builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening reference)) deviator deviation)
      current).support) :
    deviator ∈ next.application.config.disqualified ∨
      (next.application.config.disqualified = ∅ ∧ canonicalDistribution profile
        next.application.config =
        canonicalDistribution profile current.application.config) := by
  let players := Function.update (turnPolicy timeouts leaks bound turns
    firstTurnTiming (effectiveOpening reference)) deviator deviation
  have decides : OpensAcceptedPublications (effectiveOpening reference) :=
    effectiveOpening_opensAccepted reference
  refine (reactive_round_publication_disqualifications_iff independent opens
    timeouts leaks players current law publications
    (fun disqualifications => deviator ∈ disqualifications)).mpr ?_ builder next moved
  intro event owner due actor
  apply Finset.mem_singleton.mpr
  symm
  by_contra foreign
  have ready := due.ready
  have follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming (effectiveOpening reference) owner := by
    simp only [players, Function.update_of_ne foreign]
  apply due.not_within
  exact effectivePublication_withinDeadline timely meets players owner
    (effectiveOpening reference) decides follows current.environmentRecall.length bounded
    current supported event
    (relaxed.actorSerial event) actor ready (publications event ready)
    (openingAccepted_of_disqualificationDistribution independent opens current.application.config
      law event
      ready
      (publications event ready))

/-- A complete ledger public run retains the ordinary-opening potential on
surviving support. Failed ledger branches are identified by actual deviating disqualification. -/
theorem publication_run_survives
    {horizon turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (timely : TimelyBuilder timeouts leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (profile reference : graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (deviator : Player) (deviation : (app).Policy)
    {start finish : Nat} (run : RevealRun graph start finish)
    (origin : (app).Execution)
    (supported : origin ∈ ((app).roundsFrom
      (inputs.map State.initial) builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening reference)) deviator deviation)
      origin.environmentRecall.length).support)
    (bounded : origin.environmentRecall.length ≤ horizon)
    (inside : InBlock start finish origin.application.config)
    (law : outcomeDistribution profile Config.disqualified origin.application.config = PMF.pure ∅)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntilHorizon builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening reference)) deviator deviation)
      (fun current => BlockDone finish current.application.config) horizon origin).support) :
    BlockDone finish final.application.config ∧
      (deviator ∈ final.application.config.disqualified ∨
        (final.application.config.disqualified = ∅ ∧ canonicalDistribution profile
          final.application.config =
          canonicalDistribution profile origin.application.config)) := by
  classical
  let players := Function.update (turnPolicy timeouts leaks bound turns
    firstTurnTiming (effectiveOpening reference)) deviator deviation
  let stop := fun current : (app).Execution => BlockDone finish current.application.config
  let holds := fun (remaining : Nat) (current : (app).Execution) =>
    current ∈ ((app).roundsFrom (inputs.map State.initial) builder players
      current.environmentRecall.length).support ∧
    current.environmentRecall.length + remaining ≤ horizon ∧
    (¬ stop current → InBlock start finish current.application.config) ∧
    (deviator ∈ current.application.config.disqualified ∨
      canonicalDistribution profile current.application.config =
        canonicalDistribution profile origin.application.config)
  have preserved : ∀ remaining current, holds (remaining + 1) current → ¬ stop current →
      ∀ next ∈ ((app).round builder players current).support, holds remaining next := by
    intro remaining current valid running next moved
    obtain ⟨currentSupport, currentBound, currentInside, potential⟩ := valid
    have path := reactive_round_graph_steps timeouts leaks builder
      players current next moved
    have length := (app).round_environmentRecall_length builder players current next moved
    refine ⟨?_, by omega, fun unfinished => (currentInside running).path (run.shaped relaxed)
      path unfinished, ?_⟩
    · rw [length, (app).roundsFrom_succ]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨current, currentSupport, moved⟩
    · rcases potential with failed | same
      · exact Or.inl (Config.Step.path_disqualified_mono path failed)
      have currentLaw : outcomeDistribution profile Config.disqualified current.application.config =
          PMF.pure ∅ :=
        (outcomeDistribution_eq_of_canonicalDistribution_eq Config.disqualified
          (fun _ _ equal => disqualified_eq_of_completionOf_eq
            (congrArg (fun key => key.2.2) equal))
          same).trans law
      have publications (event : graph.EventId)
          (ready : current.application.config.cut.Ready event) :
          (graph.outputLayout event).IsPublication := by
        obtain ⟨lower, upper⟩ := (run.shaped relaxed) _ (currentInside running) running event ready
        exact run.publications event lower upper
      rcases publication_round_clear_or_deviator_disqualified builder bound relaxed timely meets
          profile reference
          independent opens deviator deviation current next currentSupport (by omega) currentLaw
          publications moved with failed | ⟨_clear, advanced⟩
      · exact Or.inl failed
      · exact Or.inr (advanced.trans same)
  have initial : holds (horizon - origin.environmentRecall.length) origin :=
    ⟨supported, by omega, fun _ => inside, Or.inr rfl⟩
  obtain ⟨_, _, _, _, result⟩ := (app).runUntil_support_holds builder players stop holds preserved
    (horizon - origin.environmentRecall.length) origin initial final reached
  have done := runUntilHorizon_stop timely players stop
    (fun current terminal event _ => by rw [terminal]; exact Finset.mem_univ event)
    origin supported bounded final reached
  refine ⟨done, result.elim Or.inl (fun same => Or.inr ⟨?_, same⟩)⟩
  exact disqualified_eq_empty_of_outcomeDistribution profile final.application.config
    ((outcomeDistribution_eq_of_canonicalDistribution_eq Config.disqualified
      (fun _ _ equal => disqualified_eq_of_completionOf_eq (congrArg (fun key => key.2.2) equal))
      same).trans law)

private theorem cast_option_some {A B : Type} (same : A = B) (value : A) :
    cast (congrArg Option same) (some value) = some (cast same value) := by
  cases same
  rfl

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem failed_of_cast_failure {field : EventField Player L} {payload : L.Ty}
    (same : field = .publication payload) (value : field.Value)
    (failed : cast (congrArg EventField.Value same) value = .failure) :
    EventField.FailedValue field value := by
  cases same
  change value = .failure at failed
  rw [failed]
  rfl

/-- A completed publication of an active owner has a successful stored value. -/
private theorem publication_success_of_active
    {seed : graph.Inputs}
    {donor : graph.Config} (reachable : donor.Reachable seed)
    (event : graph.EventId) (done : event ∈ donor.cut.completed)
    (owner : Player) (owned : graph.actor? event = some owner)
    (active : owner ∉ donor.disqualified) (payload : L.Ty)
    (outputEq : graph.outputLayout event = .publication payload) :
    ∃ value, (⟨.inr event, outputEq⟩ :
      FieldRef graph.layout (.publication payload)).get? donor.store =
        some (.success value) := by
  let field : FieldRef graph.layout (.publication payload) :=
    ⟨.inr event, outputEq⟩
  obtain ⟨result, stored⟩ := Option.isSome_iff_exists.mp
    (field.get?_isSome donor.store ((donor.output_available event).mpr done))
  cases result with
  | success value => exact ⟨value, stored⟩
  | failure =>
    obtain ⟨raw, rawStored⟩ := Option.isSome_iff_exists.mp ((donor.output_available event).mpr done)
    have typed : cast (congrArg EventField.Value outputEq) raw = .failure := by
      change cast (congrArg Option (congrArg EventField.Value outputEq))
        (donor.outputs event) = some .failure at stored
      rw [rawStored, cast_option_some (congrArg EventField.Value outputEq) raw] at stored
      exact Option.some.inj stored
    have publication : (graph.outputLayout event).IsPublication := by
      rw [outputEq]
      trivial
    exact (active (reachable.disqualified_of_failed_publication event owner owned publication
      ⟨raw, rawStored, failed_of_cast_failure outputEq raw typed⟩)).elim

/-- Until the deviating player is disqualified or the publications are complete, what it sees
depends only on what it will have seen of the publications in the program. -/
theorem publication_first_failure_traffic_congr
    {horizon turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (timely : TimelyBuilder timeouts leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (profile leftReference rightReference : graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (deviator : Player) (deviation : (app).Policy)
    {start finish : Nat} (run : RevealRun graph start finish)
    (left right : (app).Execution)
    (leftBoundary : PhaseBoundary inputs builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening leftReference)) deviator deviation)
      horizon start left)
    (rightBoundary : PhaseBoundary inputs builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening rightReference)) deviator deviation)
      horizon start right)
    (leftDonor rightDonor : graph.Config)
    {leftInputs rightInputs : graph.Inputs}
    (leftReach : leftDonor.Reachable leftInputs) (rightReach : rightDonor.Reachable rightInputs)
    (leftPrefix : leftDonor.cut.IsPrefix finish) (rightPrefix : rightDonor.cut.IsPrefix finish)
    (leftLaw : outcomeDistribution profile Config.disqualified leftDonor = PMF.pure ∅)
    (rightLaw : outcomeDistribution profile Config.disqualified rightDonor = PMF.pure ∅)
    (leftPotential : canonicalDistribution profile left.application.config = canonicalDistribution
      profile leftDonor)
    (rightPotential : canonicalDistribution profile right.application.config =
      canonicalDistribution profile rightDonor)
    (postViews : keyView deviator (runKey leftDonor) = keyView deviator (runKey rightDonor))
    (sameTraffic : bindingTraffic timeouts leaks deviator left =
      bindingTraffic timeouts leaks deviator right) :
    ((app).runUntilHorizon builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening leftReference)) deviator deviation)
      (fun current => BlockDone finish current.application.config ∨
        deviator ∈ current.application.config.disqualified) horizon left).map
      (bindingTraffic timeouts leaks deviator) =
    ((app).runUntilHorizon builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening rightReference)) deviator deviation)
      (fun current => BlockDone finish current.application.config ∨
        deviator ∈ current.application.config.disqualified) horizon right).map
      (bindingTraffic timeouts leaks deviator) := by
  classical
  let players := fun reference => Function.update
    (turnPolicy timeouts leaks bound turns
      firstTurnTiming (effectiveOpening reference)) deviator deviation
  let traffic := bindingTraffic timeouts leaks deviator
  let stop := fun current : (app).Execution => BlockDone finish current.application.config ∨
    deviator ∈ current.application.config.disqualified
  have lawOf {current donor : graph.Config}
      (potential : canonicalDistribution profile current = canonicalDistribution profile donor)
      (law : outcomeDistribution profile Config.disqualified donor = PMF.pure ∅) :
      outcomeDistribution profile Config.disqualified current = PMF.pure ∅ :=
    (outcomeDistribution_eq_of_canonicalDistribution_eq Config.disqualified
      (fun _ _ equal => disqualified_eq_of_completionOf_eq (congrArg (fun key => key.2.2) equal))
      potential).trans law
  have observedStop (current other : (app).Execution) (same : traffic current = traffic other) :
      stop current ↔ stop other := by
    have cuts := cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) same)
    have views : current.application.playerView deviator = other.application.playerView deviator :=
      congrArg (fun value => value.2.2.2.2.1) same
    have disqualifications := congrArg EventPlayerObservation.disqualified
      (State.playerView_observation_eq current.application other.application deviator views)
    simp only [playerObserve_disqualified] at disqualifications
    change (BlockDone finish current.application.config ∨ _) ↔
      (BlockDone finish other.application.config ∨ _)
    simp only [BlockDone, cuts, disqualifications]
  let holds := fun (reference : graph.BehavioralProfile) (donor : graph.Config)
      (current : (app).Execution) =>
    current ∈ ((app).roundsFrom (inputs.map State.initial) builder (players reference)
      current.environmentRecall.length).support ∧
    (∀ prior : graph.EventId, prior.val < start →
      prior ∈ current.application.config.cut.completed) ∧
    (deviator ∈ current.application.config.disqualified ∨
      canonicalDistribution profile current.application.config =
        canonicalDistribution profile donor)
  have ready {reference : graph.BehavioralProfile} {donor : graph.Config}
      {current : (app).Execution} (valid : holds reference donor current)
      (running : ¬ stop current) (event : graph.EventId)
      (enabled : current.application.config.cut.Ready event) :
      start ≤ event.val ∧ event.val < finish :=
    run.shaped relaxed current.application.config
      ⟨valid.2.1, fun _ later done => running (Or.inl (run.done_of_later relaxed later done))⟩
      (fun done => running (Or.inl done)) event enabled
  have keeps {reference : graph.BehavioralProfile} {donor : graph.Config}
      (donorLaw : outcomeDistribution profile Config.disqualified donor = PMF.pure ∅)
      (current : (app).Execution)
      (within : current.environmentRecall.length < horizon) (valid : holds reference donor current)
      (running : ¬ stop current) (next : (app).Execution)
      (moved : next ∈ ((app).round builder (players reference) current).support) :
      holds reference donor next := by
    obtain ⟨supported, earlier, potential⟩ := valid
    refine ⟨?_, fun prior before => Config.Step.path_completed_mono
      (reactive_round_graph_steps timeouts leaks builder (players reference) current next moved)
      (earlier prior before), ?_⟩
    · rw [(app).round_environmentRecall_length builder (players reference) current next moved,
        (app).roundsFrom_succ]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨current, supported, moved⟩
    obtain failed | potential := potential
    · exact (running (Or.inr failed)).elim
    refine (publication_round_clear_or_deviator_disqualified builder bound relaxed timely meets
      profile reference independent opens deviator deviation current next supported within.le
      (lawOf potential donorLaw) (fun event enabled => ?_) moved).imp_right
        fun advanced => advanced.2.trans potential
    obtain ⟨lower, upper⟩ := ready ⟨supported, earlier, Or.inr potential⟩ running event enabled
    exact run.publications event lower upper
  -- Every ready reveal opens the commitment that the program published.
  have opened {reference : graph.BehavioralProfile} {donor : graph.Config}
      {donorInputs : graph.Inputs} (reach : donor.Reachable donorInputs)
      (ordered : donor.cut.IsPrefix finish)
      (donorLaw : outcomeDistribution profile Config.disqualified donor = PMF.pure ∅)
      (current : (app).Execution)
      (history : HonestHistory inputs horizon builder deviator current)
      (valid : holds reference donor current) (running : ¬ stop current) (event : graph.EventId)
      (enabled : current.application.config.cut.Ready event) (owner : Player) (payload : L.Ty)
      (binding : FieldRef graph.layout (.binding owner payload))
      (checks : List (GuardCheck graph.layout payload))
      (outputEq : graph.outputLayout event = .publication payload)
      (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
        .resolve owner payload binding checks)
      (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq) :
      ∃ value, (⟨.inr event, outputEq⟩ :
          FieldRef graph.layout (.publication payload)).get? donor.store = some (.success value) ∧
        binding.get? current.application.config.store = some (.success value) ∧
        actionDistribution (effectiveOpening reference) current.application.config event =
          PMF.pure (cast (congrArg EventField.Action outputEq.symm) true) := by
    have actor := nodeView_resolve_actor outputEq codeEq
    have potential := valid.2.2.resolve_left fun failed => running (Or.inr failed)
    have law := lawOf potential donorLaw
    have active : owner ∉ current.application.config.disqualified := by
      rw [disqualified_eq_empty_of_outcomeDistribution profile _ law]
      simp
    have donorActive : owner ∉ donor.disqualified := by
      rw [disqualified_eq_empty_of_outcomeDistribution profile donor donorLaw]
      simp
    obtain ⟨value, stored⟩ := publication_success_of_active reach event
      ((ordered.2 event).mpr (ready valid running event enabled).2) owner actor donorActive payload
      outputEq
    obtain ⟨trace⟩ := history.trace
    obtain ⟨_, _, invariant⟩ := reactive_history_invariant timeouts leaks inputs horizon builder
      trace
    have same := (invariant.reachable.ready_publication_of_canonicalDistribution_eq profile
      profile donor potential event enabled owner payload binding checks outputEq codeEq value
      stored).1
    refine ⟨value, stored, same, ?_⟩
    rw [actionDistribution_of_actor _ _ actor, dite_eq_right active,
      effectiveOpening_opensAccepted reference current.application.config event owner payload
        binding checks outputEq codeEq node actor active,
      openingAccepted_of_disqualificationDistribution independent opens current.application.config
        law event
        enabled (by rw [outputEq]; trivial)]
  have started {reference : graph.BehavioralProfile} {origin : (app).Execution}
      (boundary : PhaseBoundary inputs builder (players reference) horizon start origin) :
      HonestHistory inputs horizon builder deviator origin :=
    .of_roundsFrom relaxed.actorSerial (reference := effectiveOpening reference)
      (fun _ other => Function.update_of_ne other _ _) boundary.supported boundary.bounded
  exact runUntilHorizon_traffic_congr relaxed.actorSerial builder bound turns
    (effectiveOpening leftReference) (effectiveOpening rightReference) deviator deviation stop
    observedStop (holds leftReference leftDonor) (holds rightReference rightDonor)
    (fun current _ => keeps leftLaw current) (fun current _ => keeps rightLaw current)
    (by
      intro current other currentHistory otherHistory currentValid otherValid same running
      have otherRunning := (observedStop current other same).not.mp running
      have cuts := cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) same)
      have agree (event : graph.EventId) (owner : Player)
          (actor : graph.actor? event = some owner)
          (enabled : current.application.config.cut.Ready event) :
          ∃ (action : graph.Action event),
            actionDistribution (effectiveOpening leftReference) current.application.config event =
              PMF.pure action ∧
            actionDistribution (effectiveOpening rightReference) other.application.config event =
              PMF.pure action ∧
            ∀ action, shownAction current.application.config.store event action =
              shownAction other.application.config.store event action := by
        obtain ⟨lower, upper⟩ := ready currentValid running event enabled
        have publication := run.publications event lower upper
        obtain ⟨_, payload, binding, checks, outputEq, codeEq, node⟩ :=
          exists_resolve_of_publication publication
        obtain ⟨value, stored, bound, opens⟩ := opened leftReach leftPrefix leftLaw current
          currentHistory currentValid running event enabled _ payload binding checks outputEq
          codeEq node
        obtain ⟨other', otherStored, otherBound, otherOpens⟩ := opened rightReach rightPrefix
          rightLaw other otherHistory otherValid otherRunning event (cuts ▸ enabled) _ payload
          binding checks outputEq codeEq node
        have typed := FieldRef.get?_congr
          (⟨.inr event, outputEq⟩ : FieldRef graph.layout (.publication payload))
          leftDonor.store rightDonor.store
          (store_visible_of_keyView deviator postViews
            (fieldVisibleTo_of_publication deviator publication))
        rw [stored, otherStored] at typed
        obtain rfl := PublicationResult.success.inj (Option.some.inj typed)
        exact ⟨_, opens, otherOpens,
          shownAction_congr_of_stored node (bound.trans otherBound.symm)⟩
      constructor
      · intro event owner actor _ enabled
        obtain ⟨action, first, second, shown⟩ := agree event owner actor enabled
        rw [first, second, PMF.pure_map, PMF.pure_map, shown]
      · intro event owner actor _ enabled _
        obtain ⟨_, _, _, shown⟩ := agree event owner actor enabled
        exact shown)
    (started leftBoundary) (started rightBoundary)
    ⟨leftBoundary.supported, leftBoundary.earlier, Or.inr leftPotential⟩
    ⟨rightBoundary.supported, rightBoundary.earlier, Or.inr rightPotential⟩ sameTraffic

/-- The original complete public phase has an observation-local surviving traffic law. Continuations
in which the deviating player is disqualified are erased, since disqualification is permanent. -/
theorem publication_surviving_traffic_congr
    {horizon turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (timely : TimelyBuilder timeouts leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (profile leftReference rightReference : graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (deviator : Player) (deviation : (app).Policy)
    {start finish : Nat} (run : RevealRun graph start finish)
    (left right : (app).Execution)
    (leftBoundary : PhaseBoundary inputs builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening leftReference)) deviator deviation)
      horizon start left)
    (rightBoundary : PhaseBoundary inputs builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening rightReference)) deviator deviation)
      horizon start right)
    (leftDonor rightDonor : graph.Config)
    {leftInputs rightInputs : graph.Inputs}
    (leftReach : leftDonor.Reachable leftInputs) (rightReach : rightDonor.Reachable rightInputs)
    (leftPrefix : leftDonor.cut.IsPrefix finish) (rightPrefix : rightDonor.cut.IsPrefix finish)
    (leftLaw : outcomeDistribution profile Config.disqualified leftDonor = PMF.pure ∅)
    (rightLaw : outcomeDistribution profile Config.disqualified rightDonor = PMF.pure ∅)
    (leftPotential : canonicalDistribution profile left.application.config = canonicalDistribution
      profile leftDonor)
    (rightPotential : canonicalDistribution profile right.application.config =
      canonicalDistribution profile rightDonor)
    (postViews : keyView deviator (runKey leftDonor) = keyView deviator (runKey rightDonor))
    (sameTraffic : bindingTraffic timeouts leaks deviator left =
      bindingTraffic timeouts leaks deviator right) :
    ((app).runUntilHorizon builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening leftReference)) deviator deviation)
      (fun current => BlockDone finish current.application.config) horizon left).map
      (fun final => if deviator ∈ final.application.config.disqualified then none else
        some (bindingTraffic timeouts leaks deviator final)) =
    ((app).runUntilHorizon builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening rightReference)) deviator deviation)
      (fun current => BlockDone finish current.application.config) horizon right).map
      (fun final => if deviator ∈ final.application.config.disqualified then none else
        some (bindingTraffic timeouts leaks deviator final)) := by
  classical
  let players := fun reference => Function.update
    (turnPolicy timeouts leaks bound turns
      firstTurnTiming (effectiveOpening reference)) deviator deviation
  let traffic := bindingTraffic timeouts leaks deviator
  let Traffic := MessageNetwork Player (app).Payload × List (MessageId Player × Bool) ×
    List (app).EnvironmentEntry × List (app).PlayerEntry × PlayerView graph × PublicView graph
  let erase := fun extra : Traffic =>
    if deviator ∈ extra.2.2.2.2.1.observation.disqualified then none else some extra
  let read := fun final : (app).Execution =>
    if deviator ∈ final.application.config.disqualified then none else some (traffic final)
  have absorb (reference : graph.BehavioralProfile) (current : (app).Execution) (failed : deviator ∈
    current.application.config.disqualified)
      (next : (app).Execution) (moved : next ∈ ((app).round builder (players reference)
        current).support) :
      deviator ∈ next.application.config.disqualified :=
    Config.Step.path_disqualified_mono
      (reactive_round_graph_steps timeouts leaks builder
        (players reference)
        current next moved) failed
  have erased := congrArg (PMF.map erase)
    (publication_first_failure_traffic_congr builder bound relaxed timely meets
      profile leftReference rightReference
      independent opens deviator deviation run left right leftBoundary rightBoundary leftDonor
      rightDonor leftReach rightReach leftPrefix rightPrefix leftLaw rightLaw leftPotential
      rightPotential postViews sameTraffic)
  simp only [PMF.map_comp, Function.comp_def] at erased
  have stopped (reference : graph.BehavioralProfile) (origin : (app).Execution) :=
    ReactiveApplication.runUntil_map_stop_or_absorbing builder (players reference)
      (fun current : (app).Execution => BlockDone finish current.application.config)
      (fun current => deviator ∈ current.application.config.disqualified) read (absorb reference)
      (fun current failed => by simp only [read, ite_eq_left failed])
      (horizon - origin.environmentRecall.length) origin
  exact (stopped leftReference left).trans (erased.trans (stopped rightReference right).symm)

/-- At a surviving complete public boundary the ledger event table equals
its ordinary-open source donor. Chronological ledger order is not identified. -/
theorem publication_surviving_endpoint_key
    {horizon turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (timely : TimelyBuilder timeouts leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (profile reference : graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (deviator : Player) (deviation : (app).Policy)
    {start finish : Nat} (run : RevealRun graph start finish)
    (origin : (app).Execution)
    (boundary : PhaseBoundary inputs builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening reference)) deviator deviation)
      horizon start origin)
    (donor : graph.Config) (ordered : donor.cut.IsPrefix finish)
    (law : outcomeDistribution profile Config.disqualified donor = PMF.pure ∅)
    (potential : canonicalDistribution profile origin.application.config = canonicalDistribution
      profile donor)
    (final : (app).Execution)
    (reached : final ∈ ((app).runUntilHorizon builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening reference)) deviator deviation)
      (fun current => BlockDone finish current.application.config) horizon origin).support)
    (survived : deviator ∉ final.application.config.disqualified) :
    final.application.config.disqualified = ∅ ∧
      runKey final.application.config = runKey donor := by
  let players := Function.update (turnPolicy timeouts leaks bound turns
    firstTurnTiming (effectiveOpening reference)) deviator deviation
  have originLaw : outcomeDistribution profile Config.disqualified origin.application.config =
    PMF.pure ∅ :=
    (outcomeDistribution_eq_of_canonicalDistribution_eq Config.disqualified
      (fun _ _ equal => disqualified_eq_of_completionOf_eq (congrArg (fun key => key.2.2) equal))
      potential).trans law
  have originClear := disqualified_eq_empty_of_outcomeDistribution profile _
    originLaw
  have within : origin.application.config.cut.Within start finish := by
    refine ⟨boundary.earlier, fun event done => ?_⟩
    by_contra late
    obtain ⟨_, _, owner, _owned, inactive⟩ := boundary.later event
      (by have := run.nonempty; omega) done
    rw [originClear] at inactive
    simp at inactive
  have inside : InBlock start finish origin.application.config :=
    ⟨within.1, fun event late done => (Nat.not_lt.mpr late) (within.2 event done)⟩
  obtain ⟨done, failed | ⟨clear, same⟩⟩ := publication_run_survives builder bound relaxed
    timely meets profile
        reference independent opens deviator deviation run origin boundary.supported
    boundary.bounded inside originLaw final reached
  · exact (survived failed).elim
  refine ⟨clear, Config.runKey_eq_of_canonicalDistribution_eq profile profile
    final.application.config donor ?_ (same.trans potential)⟩
  have finalWithin := blockRun_within_of_clear timeouts leaks
    builder players (fun current => BlockDone finish current.application.config)
    (run.shaped relaxed) (fun _ done => done)
    (horizon - origin.environmentRecall.length) origin final within reached clear
  exact EventOrder.Cut.ext (Finset.ext fun event =>
    ((finalWithin.isPrefix run.bounded done).2 event).trans (ordered.2 event).symm)

/-- A full ordinary-open source successor has an exact observation-local
channel of surviving ledger traffic. The hidden successor is retained jointly;
failure fibers may have zero survival probability. -/
theorem publication_surviving_joint
    {Seed Source View Next NextView : Type} {horizon turns : Nat}
    (builder : (app).Builder)
    (bound : graph.EventId → Nat)
    (relaxed : graph.RevealRelaxedOrdered)
    {delay : graph.EventId → Nat}
    (timely : TimelyBuilder timeouts leaks
      (inputs.map State.initial) horizon builder delay bound)
    (meets : MeetsDeadlines timeouts delay bound)
    (profile : graph.BehavioralProfile)
    (reference : Seed → graph.BehavioralProfile)
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (deviator : Player) (deviation : (app).Policy)
    {start finish : Nat} (run : RevealRun graph start finish)
    (prior : PMF Seed) (source : Seed → Source) (observe : Source → View)
    (advance : Source → Next) (nextView : Next → NextView)
    (donor : Next → graph.Config)
    (execution : Seed → (app).Execution)
    (noise : View → PMF (MessageNetwork Player
        (app).Payload ×
      List (MessageId Player × Bool) ×
      List (app).EnvironmentEntry ×
      List (app).PlayerEntry ×
      PlayerView graph × PublicView graph))
    (factor : prior.map (fun seed => (source seed,
        bindingTraffic timeouts leaks deviator (execution seed))) =
      (prior.map source).bind fun current =>
        (noise (observe current)).map fun extra => (current, extra))
    (boundary : ∀ seed ∈ prior.support, PhaseBoundary inputs builder
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming (effectiveOpening (reference seed))) deviator deviation)
      horizon start (execution seed))
    (reachable : ∀ seed ∈ prior.support, ∃ inputs, (donor (advance (source seed))).Reachable inputs)
    (ordered : ∀ seed ∈ prior.support, (donor (advance (source seed))).cut.IsPrefix finish)
    (disqualificationLaw : ∀ seed ∈ prior.support,
      outcomeDistribution profile Config.disqualified (donor (advance (source seed))) = PMF.pure ∅)
    (potential : ∀ seed ∈ prior.support,
      canonicalDistribution profile (execution seed).application.config =
        canonicalDistribution profile (donor (advance (source seed))))
    (reflects : ∀ left ∈ (prior.map source).support, ∀ right ∈ (prior.map source).support,
      nextView (advance left) = nextView (advance right) → observe left = observe right)
    (visible : ∀ left ∈ prior.support, ∀ right ∈ prior.support,
      nextView (advance (source left)) = nextView (advance (source right)) →
      keyView deviator (runKey (donor (advance (source left)))) =
        keyView deviator (runKey (donor (advance (source right))))) :
    ∃ nextNoise : NextView → PMF (Option (MessageNetwork Player
        (app).Payload ×
      List (MessageId Player × Bool) ×
      List (app).EnvironmentEntry ×
      List (app).PlayerEntry ×
      PlayerView graph × PublicView graph)),
      (prior.bind fun seed =>
        ((app).runUntilHorizon builder
          (Function.update (turnPolicy timeouts leaks bound turns
            firstTurnTiming (effectiveOpening (reference seed))) deviator deviation)
          (fun current => BlockDone finish current.application.config) horizon (execution seed)).map
            fun final => (advance (source seed),
              if deviator ∈ final.application.config.disqualified then none else
                some (bindingTraffic timeouts leaks deviator final))) =
        ((prior.map source).map advance).bind fun next =>
          (nextNoise (nextView next)).map fun extra => (next, extra) := by
  classical
  let players := fun seed => Function.update
    (turnPolicy timeouts leaks bound turns
      firstTurnTiming (effectiveOpening (reference seed))) deviator deviation
  let traffic := bindingTraffic timeouts leaks deviator
  let phase := fun seed => ((app).runUntilHorizon builder (players seed)
    (fun current => BlockDone finish current.application.config) horizon (execution seed)).map
      fun final => if deviator ∈ final.application.config.disqualified then none else some
        (traffic final)
  obtain ⟨nextNoise, law⟩ := exists_updated_observation_kernel_of_readout prior source
    (fun seed => traffic (execution seed)) observe noise factor (fun _ => PMF.pure ())
    (fun current _ => advance current) nextView (fun seed _ => phase seed)
    (fun left leftMember _ _ right rightMember _ _ same =>
      reflects left leftMember right rightMember same) (by
      intro left leftMember _ _ right rightMember _ _ same sameTraffic
      obtain ⟨leftInputs, leftReach⟩ := reachable left leftMember
      obtain ⟨rightInputs, rightReach⟩ := reachable right rightMember
      exact publication_surviving_traffic_congr builder bound relaxed timely
        meets
        profile (reference left) (reference right)
        independent opens deviator deviation run (execution left) (execution right)
        (boundary left leftMember) (boundary right rightMember)
        (donor (advance (source left))) (donor (advance (source right))) leftReach rightReach
        (ordered left leftMember) (ordered right rightMember)
        (disqualificationLaw left leftMember) (disqualificationLaw right rightMember)
        (potential left leftMember) (potential right rightMember)
        (visible left leftMember right rightMember same) sameTraffic)
  refine ⟨nextNoise, ?_⟩
  simp only [PMF.pure_bind, PMF.pure_map] at law
  have mapped : (prior.map source).bind (fun current => PMF.pure (advance current)) =
      (prior.map source).map advance := PMF.bind_pure_comp advance (prior.map source)
  rw [mapped, PMF.map_comp] at law
  simpa only [phase, PMF.map_comp, Function.comp_def] using law

end Vegas
