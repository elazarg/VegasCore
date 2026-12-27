module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.FirstTurnDeadline
public import Vegas.Ledger.Event.AcceptedPublications

@[expose] public section

/-! # Publication deadlines for first-turn clients

Once the owner has had a turn, a fresh call is recorded or the publication
has a persistent reason to stay silent. Protected inclusion covers the first
case. Before that turn the reaction budget covers the ready event.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Publication timeliness follows from the first-turn budget before the
first opportunity and the inclusion guarantee after a fresh call. -/
theorem publication_withinDeadline {horizon : Nat}
    {scheduler : (app).Scheduler}
    {delay bound : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
        (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (rule : PublicationRule reference)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    (count : Nat) (within : count ≤ horizon)
    (execution : (app).Execution)
    (supported : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler players count).support)
    (event : graph.EventId)
    (unique : graph.OwnerSolitary event)
    (owned : graph.actor? event = some owner)
    (ready : execution.application.config.cut.Ready event)
    (publication : (graph.outputLayout event).IsPublication)
    (required : ¬ rule.exempt execution.application.config event) :
    execution.application.WithinDeadline timeouts event := by
  obtain ⟨state, initial, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
  let origin := ReactiveApplication.Execution.initial app state
  have start : origin ∈ ((app).roundsFrom (inputs.map State.initial) scheduler players 0).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨state, initial, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  obtain ⟨trace⟩ := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon
    scheduler players 0 (by omega) origin start
  rw [show horizon - 0 = horizon - count + count by omega] at trace
  refine firstTurn_withinDeadline_runRounds contract timely players owner reference event unique
    follows origin execution trace (by intro _ member; cases member)
    (roundsFrom_activationsAnswered 0 origin start) (by intro _ member; cases member)
    (by intro _ member; cases member) owned (by rintro ⟨_, member, _⟩; cases member)
    ?_ reached ready
  intro config path pending active action supportedAction
  rcases rule.opens config event owner owned publication active pending with
    exception | ⟨holds, opened⟩
  · exact (required (rule.keep (Config.Step.path_store_of_some path) exception)).elim
  rw [actionDistribution_of_actor reference config owned, dite_eq_right active, opened,
    PMF.mem_support_pure_iff] at supportedAction
  subst action
  refine ⟨effectiveAction_of_bindingHolds config event publication holds, ?_⟩
  obtain ⟨_, _, _, _, outputEq, _, node⟩ := exists_resolve_of_publication publication
  simp only [SilentAction, node, openAction_eq_cast_true outputEq, cast_cast, cast_eq,
    Bool.true_eq_false, not_false_eq_true]

/-- A ready, accepted publication of a first-turn effective-opening client
stays within its deadline at scheduler boundaries. -/
theorem effectivePublication_withinDeadline {horizon : Nat}
    {scheduler : (app).Scheduler}
    {delay bound : graph.EventId → Nat}
    (contract : AsyncContract timeouts leaks
        (inputs.map State.initial) horizon scheduler delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (players : Player → (app).Policy) (owner : Player)
    {turns : Nat} (reference : graph.BehavioralProfile)
    (decides : OpensAcceptedPublications reference)
    (follows : players owner = turnPolicy timeouts leaks bound turns
      firstTurnTiming reference owner)
    (count : Nat) (within : count ≤ horizon)
    (execution : (app).Execution)
    (supported : execution ∈ ((app).roundsFrom
      (inputs.map State.initial) scheduler players count).support)
    (event : graph.EventId)
    (unique : graph.OwnerSolitary event)
    (owned : graph.actor? event = some owner)
    (ready : execution.application.config.cut.Ready event)
    (publication : (graph.outputLayout event).IsPublication)
    (accepted : openingAccepted event execution.application.config.store = true) :
    execution.application.WithinDeadline timeouts event := by
  apply publication_withinDeadline contract timely players owner reference
    decides.publicationRule follows count within execution supported event
    unique owned ready publication
  intro rejected
  exact Bool.false_ne_true (rejected.2.symm.trans accepted)

end Vegas
