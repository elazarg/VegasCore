module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Canonical.PrefixRestriction
public import Vegas.EventGraph.Canonical.RevealRuns
public import Vegas.EventGraph.Canonical.RunKey
public import Vegas.EventGraph.Failure.Disqualification
public import Vegas.Ledger.Concurrent.HonestPrefix
public import Vegas.Ledger.Event.PublicationTimeliness
public import Vegas.Ledger.Event.TerminalRuns
public import Vegas.Ledger.Outcome.Publication
public import Vegas.Ledger.View.Run
public import GameTheory.Math.Probability.ConditionalObservation

@[expose] public section

/-! # Runs of reveals against an arbitrary client

One client plays anything, and the others follow the rules. During a run of reveals the ledger can
leave the graph only by disqualifying that client. If it does not, then it ends the run where the
graph does (`Vegas.RevealStart.runKey_eq`), and what the deviating client has seen of the ledger
depends only on what it sees in the graph at the end of the run
(`Vegas.exists_surviving_traffic_channel`).
-/

noncomputable section

namespace Vegas

open EventGraph Ledger GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-! ## Opened commitments -/

omit [DecidableEq Player] in
/-- Publications are visible to every player. -/
private theorem fieldVisibleTo_of_publication (who : Player) {event : graph.EventId}
    (publication : (graph.outputLayout event).IsPublication) :
    graph.fieldVisibleTo who (.inr event) := by
  unfold EventGraph.fieldVisibleTo
  change (graph.outputLayout event).VisibleTo who
  generalize graph.outputLayout event = field at publication ⊢
  cases field <;> simp_all [EventField.IsPublication, EventField.VisibleTo]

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
private theorem publication_success_of_active {seed : graph.Inputs} {config : graph.Config}
    (reachable : config.Reachable seed) {event : graph.EventId}
    (done : event ∈ config.cut.completed) {owner : Player}
    (owned : graph.actor? event = some owner) (active : owner ∉ config.disqualified)
    {payload : L.Ty} (outputEq : graph.outputLayout event = .publication payload) :
    ∃ value, (⟨.inr event, outputEq⟩ :
      FieldRef graph.layout (.publication payload)).get? config.store =
        some (.success value) := by
  let field : FieldRef graph.layout (.publication payload) := ⟨.inr event, outputEq⟩
  obtain ⟨result, stored⟩ := Option.isSome_iff_exists.mp
    (field.get?_isSome config.store ((config.output_available event).mpr done))
  cases result with
  | success value => exact ⟨value, stored⟩
  | failure =>
    obtain ⟨raw, rawStored⟩ := Option.isSome_iff_exists.mp
      ((config.output_available event).mpr done)
    have typed : cast (congrArg EventField.Value outputEq) raw = .failure := by
      change cast (congrArg Option (congrArg EventField.Value outputEq))
        (config.outputs event) = some .failure at stored
      rw [rawStored, cast_option_some (congrArg EventField.Value outputEq) raw] at stored
      exact Option.some.inj stored
    exact (active (reachable.disqualified_of_failed_publication event owner owned
      (by rw [outputEq]; trivial) ⟨raw, rawStored, failed_of_cast_failure outputEq raw typed⟩)).elim

/-! ## The ledger during a run of reveals -/

/-- The ledger is about to start a run of reveals in the state `origin`. All players but `deviator`
follow the rules. In the graph, `donor` is a point after the run from which everything goes on as
from `origin` when all players open their commitments, and nobody is ever disqualified then. -/
structure RevealStart (inputs : PMF graph.Inputs) (horizon turns : Nat) (builder : (app).Builder)
    (bound : graph.EventId → Nat) (profile : graph.BehavioralProfile) (deviator : Player)
    (start finish : Nat) (players : Player → (app).Policy) (origin : (app).Execution)
    (donor : graph.Config) : Prop where
  follows : ∃ reference, ∀ owner, owner ≠ deviator → players owner =
    turnPolicy deadlines leaks bound turns firstTurnTiming (effectiveOpening reference) owner
  boundary : PrefixBoundary (inputs.map State.initial) builder players start origin
  bounded : origin.environmentRecall.length ≤ horizon
  reachable : ∃ seed, donor.Reachable seed
  complete : donor.cut.IsPrefix finish
  clean : outcomeDistribution profile Config.disqualified donor = PMF.pure ∅
  potential : canonicalDistribution profile origin.application.config =
    canonicalDistribution profile donor

/-- What every round of the run keeps: the ledger still goes on as from `donor`, unless it has
disqualified the deviating client. -/
private structure Revealing (inputs : PMF graph.Inputs) (builder : (app).Builder)
    (profile : graph.BehavioralProfile) (deviator : Player) (start : Nat)
    (players : Player → (app).Policy) (donor : graph.Config) (current : (app).Execution) :
    Prop where
  supported : current ∈ ((app).roundsFrom (inputs.map State.initial) builder players
    current.environmentRecall.length).support
  earlier : ∀ prior : graph.EventId, prior.val < start →
    prior ∈ current.application.config.cut.completed
  potential : deviator ∈ current.application.config.disqualified ∨
    canonicalDistribution profile current.application.config = canonicalDistribution profile donor

variable {horizon turns start finish : Nat}
  {builder : (reactiveApplication deadlines leaks).Builder} {delay bound : graph.EventId → Nat}
  {profile : graph.BehavioralProfile} {deviator : Player}
  {players others : Player → (reactiveApplication deadlines leaks).Policy}
  {origin current next final : (reactiveApplication deadlines leaks).Execution}
  {donor : graph.Config}

private theorem RevealStart.revealing
    (began : RevealStart inputs horizon turns builder bound profile deviator start finish players
      origin donor) :
    Revealing inputs builder profile deviator start players donor origin where
  supported := began.boundary.supported
  earlier prior := (began.boundary.ordered.2 prior).mpr
  potential := .inr began.potential

variable (relaxed : graph.RevealRelaxedOrdered)
  (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder delay bound)
  (meets : MeetsDeadlines deadlines delay bound) (independent : ReadyIndependent profile)
  (opens : graph.OpensPublications profile) (reveals : RevealRun graph start finish)

include relaxed reveals in
/-- Until the run is complete, only its reveals are ready. -/
private theorem Revealing.ready
    (valid : Revealing inputs builder profile deviator start players donor current)
    (running : ¬ BlockDone finish current.application.config) {event : graph.EventId}
    (enabled : current.application.config.cut.Ready event) :
    start ≤ event.val ∧ event.val < finish :=
  reveals.shaped relaxed current.application.config
    ⟨valid.earlier, fun _ done => Nat.lt_of_not_ge fun later =>
      running (reveals.done_of_later relaxed later done)⟩
    running event enabled

include relaxed timely meets independent opens reveals

/-- A round can leave the graph only by disqualifying the deviating client, since the others open
their commitments in time. -/
private theorem Revealing.round
    (began : RevealStart inputs horizon turns builder bound profile deviator start finish players
      origin donor)
    (valid : Revealing inputs builder profile deviator start players donor current)
    (within : current.environmentRecall.length < horizon)
    (running : ¬ BlockDone finish current.application.config)
    (moved : next ∈ ((app).round builder players current).support) :
    Revealing inputs builder profile deviator start players donor next := by
  have path := reactive_round_graph_steps deadlines leaks builder players current next moved
  refine ⟨?_, fun prior before => Config.Step.path_completed_mono path (valid.earlier prior before),
    ?_⟩
  · rw [(app).round_environmentRecall_length builder players current next moved,
      (app).roundsFrom_succ]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨current, valid.supported, moved⟩
  rcases valid.potential with failed | same
  · exact .inl (Config.Step.path_disqualified_mono path failed)
  have clean := (disqualificationDistribution_eq_of_canonicalDistribution_eq same).trans began.clean
  have publication (event : graph.EventId) (ready : current.application.config.cut.Ready event) :
      (graph.outputLayout event).IsPublication :=
    have interval := valid.ready relaxed reveals running ready
    reveals.publications event interval.1 interval.2
  obtain ⟨reference, follows⟩ := began.follows
  refine ((reactive_round_publication_disqualifications_iff independent opens deadlines leaks
    players current clean publication (fun disqualified => deviator ∈ disqualified)).mpr ?_ builder
    next moved).imp_right fun advanced => advanced.2.trans same
  intro event owner due actor
  refine Finset.mem_singleton.mpr (Eq.symm (by_contra fun other => due.not_within ?_))
  exact effectivePublication_withinDeadline timely meets players owner (effectiveOpening reference)
    (effectiveOpening_opensAccepted reference) (follows owner other) _ within.le current
    valid.supported event (relaxed.actorSerial event) actor due.ready (publication event due.ready)
    (openingAccepted_of_disqualificationDistribution independent opens _ clean event due.ready
      (publication event due.ready))

/-- **The end of the run.** If the deviating client is not disqualified, then the ledger ends the
run of reveals where the graph does. -/
theorem RevealStart.runKey_eq
    (began : RevealStart inputs horizon turns builder bound profile deviator start finish players
      origin donor)
    (reached : final ∈ ((app).runUntilHorizon builder players
      (fun current => BlockDone finish current.application.config) horizon origin).support)
    (survived : deviator ∉ final.application.config.disqualified) :
    runKey final.application.config = runKey donor := by
  have same := (ReactiveApplication.runUntilHorizon_induction
    (Revealing inputs builder profile deviator start players donor)
    (fun _ valid within running _ moved => valid.round relaxed timely meets independent opens
      reveals began within running moved) began.revealing reached).potential.resolve_left survived
  have clear := disqualified_eq_empty_of_outcomeDistribution profile _
    ((disqualificationDistribution_eq_of_canonicalDistribution_eq same).trans began.clean)
  have done := runUntilHorizon_stop timely players _ (fun current terminal event _ => by
      rw [show current.application.config.cut.completed = Finset.univ from terminal]
      exact Finset.mem_univ event) origin
    ((app).raw_trace_roundsFrom (inputs.map State.initial) horizon builder players _ began.bounded
      origin began.boundary.supported) began.bounded final reached
  have within := blockRun_within_of_clear deadlines leaks builder players _ (reveals.shaped relaxed)
    (fun _ done => done) _ origin final (began.boundary.ordered.within reveals.nonempty.le) reached
    clear
  exact Config.runKey_eq_of_canonicalDistribution_eq profile profile final.application.config donor
    (EventOrder.Cut.ext (Finset.ext fun event =>
      ((within.isPrefix reveals.bounded done).2 event).trans (began.complete.2 event).symm)) same

omit timely meets in
/-- Every ready reveal opens the value that the graph publishes. -/
private theorem Revealing.opened
    (began : RevealStart inputs horizon turns builder bound profile deviator start finish players
      origin donor)
    (history : HonestHistory inputs horizon builder bound (· ≠ deviator) current)
    (valid : Revealing inputs builder profile deviator start players donor current)
    (running : ¬ (BlockDone finish current.application.config ∨
      deviator ∈ current.application.config.disqualified))
    (reference : graph.BehavioralProfile) {event : graph.EventId}
    (enabled : current.application.config.cut.Ready event) {owner : Player} {payload : L.Ty}
    {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq) :
    ∃ value, (⟨.inr event, outputEq⟩ :
        FieldRef graph.layout (.publication payload)).get? donor.store = some (.success value) ∧
      binding.get? current.application.config.store = some (.success value) ∧
      actionDistribution (effectiveOpening reference) current.application.config event =
        PMF.pure (cast (congrArg EventField.Action outputEq.symm) true) := by
  have actor := nodeView_resolve_actor outputEq codeEq
  have same := valid.potential.resolve_left fun failed => running (.inr failed)
  have clean := (disqualificationDistribution_eq_of_canonicalDistribution_eq same).trans began.clean
  have active : owner ∉ current.application.config.disqualified := by
    rw [disqualified_eq_empty_of_outcomeDistribution profile _ clean]
    exact Finset.notMem_empty owner
  obtain ⟨_, reachable⟩ := began.reachable
  obtain ⟨value, stored⟩ := publication_success_of_active reachable
    ((began.complete.2 event).mpr
      (valid.ready relaxed reveals (fun done => running (.inl done)) enabled).2) actor
    (by
      rw [disqualified_eq_empty_of_outcomeDistribution profile donor began.clean]
      exact Finset.notMem_empty owner) outputEq
  obtain ⟨_, onLedger⟩ := history.reachable
  refine ⟨value, stored, (onLedger.ready_publication_of_canonicalDistribution_eq profile profile
    donor same event enabled owner payload binding checks outputEq codeEq value stored).1, ?_⟩
  rw [actionDistribution_of_actor _ _ actor, dite_eq_right active,
    effectiveOpening_opensAccepted reference current.application.config event owner payload binding
      checks outputEq codeEq node actor active,
    openingAccepted_of_disqualificationDistribution independent opens _ clean event enabled
      (by rw [outputEq]; trivial)]

/-! ## What the deviating client sees -/

variable {origin' : (reactiveApplication deadlines leaks).Execution} {donor' : graph.Config}

omit relaxed timely meets independent opens reveals in
/-- The deviating client sees when the run is complete, and whether it is disqualified. -/
private theorem stop_iff_of_bindingTraffic_eq {left right : (app).Execution}
    (same : bindingTraffic deadlines leaks deviator left =
      bindingTraffic deadlines leaks deviator right) :
    (BlockDone finish left.application.config ∨
        deviator ∈ left.application.config.disqualified) ↔
      (BlockDone finish right.application.config ∨
        deviator ∈ right.application.config.disqualified) := by
  have cuts := cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) same)
  have disqualified := congrArg EventPlayerObservation.disqualified
    (State.playerView_observation_eq left.application right.application deviator
      (congrArg (fun value => value.2.2.2.2.1) same))
  simp only [playerObserve_disqualified] at disqualified
  simp only [BlockDone, cuts, disqualified]

/-- Until the run is complete or the deviating client is disqualified, what this client sees of the
ledger depends only on what it sees in the graph at the end of the run. -/
private theorem firstFailure_traffic_congr
    (left : RevealStart inputs horizon turns builder bound profile deviator start finish players
      origin donor)
    (right : RevealStart inputs horizon turns builder bound profile deviator start finish others
      origin' donor')
    (deviates : players deviator = others deviator)
    (views : keyView deviator (runKey donor) = keyView deviator (runKey donor'))
    (traffic : bindingTraffic deadlines leaks deviator origin =
      bindingTraffic deadlines leaks deviator origin') :
    ((app).runUntilHorizon builder players (fun current =>
        BlockDone finish current.application.config ∨
          deviator ∈ current.application.config.disqualified) horizon origin).map
        (bindingTraffic deadlines leaks deviator) =
      ((app).runUntilHorizon builder others (fun current =>
        BlockDone finish current.application.config ∨
          deviator ∈ current.application.config.disqualified) horizon origin').map
        (bindingTraffic deadlines leaks deviator) := by
  obtain ⟨leftReference, leftFollows⟩ := left.follows
  obtain ⟨rightReference, rightFollows⟩ := right.follows
  have shape {clients : Player → (app).Policy} {reference : graph.BehavioralProfile}
      (follows : ∀ owner, owner ≠ deviator → clients owner = turnPolicy deadlines leaks bound turns
        firstTurnTiming (effectiveOpening reference) owner)
      (same : clients deviator = others deviator) :
      clients = Function.update (turnPolicy deadlines leaks bound turns firstTurnTiming
        (effectiveOpening reference)) deviator (others deviator) := by
    funext owner
    by_cases own : owner = deviator
    · rw [own, same, Function.update_self]
    · rw [follows owner own, Function.update_of_ne own]
  have leftShape := shape leftFollows deviates
  have rightShape := shape rightFollows rfl
  refine (congrArg (fun clients => PMF.map _ ((app).runUntilHorizon builder clients _ horizon
    origin)) leftShape).trans (Eq.trans ?_ (congrArg (fun clients => PMF.map _
      ((app).runUntilHorizon builder clients _ horizon origin')) rightShape).symm)
  refine runUntilHorizon_traffic_congr relaxed.actorSerial builder bound turns _ _ deviator _ _
    (fun _ _ => stop_iff_of_bindingTraffic_eq)
    (Revealing inputs builder profile deviator start players donor)
    (Revealing inputs builder profile deviator start others donor')
    (fun _ _ within valid running _ moved => valid.round relaxed timely meets independent opens
      reveals left within (fun done => running (.inl done)) (by rwa [← leftShape] at moved))
    (fun _ _ within valid running _ moved => valid.round relaxed timely meets independent opens
      reveals right within (fun done => running (.inl done)) (by rwa [← rightShape] at moved))
    (fun current other currentHistory otherHistory currentValid otherValid same running => ?_)
    (left.boundary.honest relaxed.actorSerial leftFollows left.bounded).toHonestHistory
    (right.boundary.honest relaxed.actorSerial rightFollows right.bounded).toHonestHistory
    left.revealing right.revealing traffic
  have cuts := cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) same)
  have agree (event : graph.EventId) (enabled : current.application.config.cut.Ready event) :
      ∃ action : graph.Action event,
        actionDistribution (effectiveOpening leftReference) current.application.config event =
          PMF.pure action ∧
        actionDistribution (effectiveOpening rightReference) other.application.config event =
          PMF.pure action ∧
        ∀ action, shownAction current.application.config.store event action =
          shownAction other.application.config.store event action := by
    obtain ⟨lower, upper⟩ := currentValid.ready relaxed reveals (fun done => running (.inl done))
      enabled
    have publication := reveals.publications event lower upper
    obtain ⟨_, payload, binding, checks, outputEq, codeEq, node⟩ :=
      exists_resolve_of_publication publication
    obtain ⟨value, stored, opening, chosen⟩ := currentValid.opened relaxed independent opens
      reveals left currentHistory running leftReference enabled node
    obtain ⟨value', stored', opening', chosen'⟩ := otherValid.opened relaxed independent
      opens reveals right otherHistory
      ((stop_iff_of_bindingTraffic_eq same).not.mp running) rightReference (cuts ▸ enabled) node
    have typed := FieldRef.get?_congr
      (⟨.inr event, outputEq⟩ : FieldRef graph.layout (.publication payload)) donor.store
      donor'.store (store_visible_of_keyView deviator views
        (fieldVisibleTo_of_publication deviator publication))
    rw [stored, stored'] at typed
    obtain rfl := PublicationResult.success.inj (Option.some.inj typed)
    exact ⟨_, chosen, chosen', shownAction_congr_of_stored node (opening.trans opening'.symm)⟩
  constructor
  · intro event _ _ _ enabled
    obtain ⟨action, first, second, shown⟩ := agree event enabled
    rw [first, second, PMF.pure_map, PMF.pure_map, shown]
  · intro event _ _ _ enabled _
    obtain ⟨_, _, _, shown⟩ := agree event enabled
    exact shown

/-- What the deviating client has seen at the end of the run, if it is not disqualified, depends
only on what it sees in the graph there. -/
private theorem surviving_traffic_congr
    (left : RevealStart inputs horizon turns builder bound profile deviator start finish players
      origin donor)
    (right : RevealStart inputs horizon turns builder bound profile deviator start finish others
      origin' donor')
    (deviates : players deviator = others deviator)
    (views : keyView deviator (runKey donor) = keyView deviator (runKey donor'))
    (traffic : bindingTraffic deadlines leaks deviator origin =
      bindingTraffic deadlines leaks deviator origin') :
    ((app).runUntilHorizon builder players
        (fun current => BlockDone finish current.application.config) horizon origin).map
        (fun final => if deviator ∈ final.application.config.disqualified then none else
          some (bindingTraffic deadlines leaks deviator final)) =
      ((app).runUntilHorizon builder others
        (fun current => BlockDone finish current.application.config) horizon origin').map
        (fun final => if deviator ∈ final.application.config.disqualified then none else
          some (bindingTraffic deadlines leaks deviator final)) := by
  have stopped (clients : Player → (app).Policy) (execution : (app).Execution) :=
    ReactiveApplication.runUntil_map_stop_or_absorbing builder clients
      (fun current : (app).Execution => BlockDone finish current.application.config)
      (fun current => deviator ∈ current.application.config.disqualified)
      (fun final => if deviator ∈ final.application.config.disqualified then none else
        some (bindingTraffic deadlines leaks deviator final))
      (fun current failed next moved => Config.Step.path_disqualified_mono
        (reactive_round_graph_steps deadlines leaks builder clients current next moved) failed)
      (fun _ failed => ite_eq_left failed) (horizon - execution.environmentRecall.length) execution
  have erased := congrArg (PMF.map fun seen : BindingTraffic deadlines leaks =>
      if deviator ∈ seen.2.2.2.2.1.observation.disqualified then none else some seen)
    (firstFailure_traffic_congr relaxed timely meets independent opens reveals left right deviates
      views traffic)
  simp only [PMF.map_comp, Function.comp_def] at erased
  exact (stopped players origin).trans (erased.trans (stopped others origin').symm)

/-- **What the deviating client learns from a run of reveals.** Before the run, what this client has
seen of the ledger can be generated from what it sees in the program. Then the same holds after the
run, as long as the client is not disqualified. -/
theorem exists_surviving_traffic_channel {Seed Source View Next NextView : Type}
    {prior : PMF Seed} {source : Seed → Source} {observe : Source → View} {advance : Source → Next}
    {nextView : Next → NextView} {donor : Next → graph.Config}
    {players : Seed → Player → (app).Policy} {execution : Seed → (app).Execution}
    {noise : View → PMF (BindingTraffic deadlines leaks)}
    (factor : prior.map (fun seed =>
        (source seed, bindingTraffic deadlines leaks deviator (execution seed))) =
      (prior.map source).bind fun current =>
        (noise (observe current)).map fun extra => (current, extra))
    (began : ∀ seed ∈ prior.support, RevealStart inputs horizon turns builder bound profile deviator
      start finish (players seed) (execution seed) (donor (advance (source seed))))
    (deviates : ∀ left right, players left deviator = players right deviator)
    (reflects : ∀ left ∈ (prior.map source).support, ∀ right ∈ (prior.map source).support,
      nextView (advance left) = nextView (advance right) → observe left = observe right)
    (visible : ∀ left ∈ prior.support, ∀ right ∈ prior.support,
      nextView (advance (source left)) = nextView (advance (source right)) →
      keyView deviator (runKey (donor (advance (source left)))) =
        keyView deviator (runKey (donor (advance (source right))))) :
    ∃ nextNoise : NextView → PMF (Option (BindingTraffic deadlines leaks)),
      (prior.bind fun seed =>
        ((app).runUntilHorizon builder (players seed)
          (fun current => BlockDone finish current.application.config) horizon (execution seed)).map
            fun final => (advance (source seed),
              if deviator ∈ final.application.config.disqualified then none else
                some (bindingTraffic deadlines leaks deviator final))) =
        ((prior.map source).map advance).bind fun next =>
          (nextNoise (nextView next)).map fun extra => (next, extra) := by
  obtain ⟨nextNoise, law⟩ := exists_updated_observation_kernel_of_readout prior source
    (fun seed => bindingTraffic deadlines leaks deviator (execution seed)) observe noise factor
    (fun _ => PMF.pure ()) (fun current _ => advance current) nextView
    (fun seed _ => ((app).runUntilHorizon builder (players seed)
      (fun current => BlockDone finish current.application.config) horizon (execution seed)).map
        fun final : (app).Execution =>
          if deviator ∈ final.application.config.disqualified then none else
            some (bindingTraffic deadlines leaks deviator final))
    (fun left leftMember _ _ right rightMember _ _ same =>
      reflects left leftMember right rightMember same)
    (fun left leftMember _ _ right rightMember _ _ same traffic =>
      surviving_traffic_congr relaxed timely meets independent opens reveals (began left leftMember)
        (began right rightMember) (deviates left right) (visible left leftMember right rightMember
          same) traffic)
  refine ⟨nextNoise, ?_⟩
  simp only [PMF.pure_bind, PMF.pure_map] at law
  rw [show (prior.map source).bind (fun current => PMF.pure (advance current)) =
    (prior.map source).map advance from PMF.bind_pure_comp advance (prior.map source),
    PMF.map_comp] at law
  simpa only [PMF.map_comp, Function.comp_def] using law

end Vegas
