module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Execution.DisqualificationEvidence
public import Vegas.Ledger.Contract.AutomaticInvariant
public import Vegas.Ledger.Execution.CompletionRecords
public import Vegas.Ledger.Execution.GraphSteps

@[expose] public section

/-! # Why an event of a player is complete

At every legal history of the runtime, under arbitrary responses and every scheduler, a completed
event of a player was completed by an accepted packet of that player, or the player has failed
(`Vegas.actorRecord_history`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- **How an event with an actor completes.** A scheduler command that completes it includes a
packet of the actor that names the event, or the actor has failed after the command. -/
theorem actor_completion_cause (execution next : (application setup timeouts leaks).Execution)
    (command : (application setup timeouts leaks).Command)
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support)
    {event : setup.informationGraph.EventId}
    (open_ : event ∉ execution.application.config.cut.completed)
    (completed : event ∈ next.application.config.cut.completed)
    {actor : Player} (acts : setup.informationGraph.actor? event = some actor) :
    (∃ message ∈ next.network.ledger,
        message.payload.call.event? setup.informationGraph = some event ∧
          message.sender = actor) ∨
      actor ∈ next.application.config.disqualified := by
  obtain ⟨record, present, rfl⟩ :=
    List.mem_map.mp ((next.application.config.history_exact event).mpr completed)
  have fresh : record ∉ execution.application.config.history := fun old =>
    open_ ((execution.application.config.history_exact record.event).mp (List.mem_map_of_mem old))
  rcases reactive_new_completion_cases timeouts leaks execution next command reached record fresh
    present with accepted | ⟨rfl, _⟩ | ownerless | ⟨native, drained, _, _, _, _, owner, owned, gone⟩
  · obtain ⟨message, _, _, ledger, _, named, sender, _⟩ := accepted
    exact .inl ⟨message, ledger, named, Option.some.inj (sender.symm.trans acts)⟩
  · obtain ⟨_, performed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    obtain ⟨_, drained, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp performed
    obtain ⟨native, moved, rfl⟩ : ∃ native ∈ (environmentStep timeouts execution.application
        (.expire record.event)).support, native.drain = _ :=
      (PMF.mem_support_map_iff _ _ _).mp drained
    refine .inr ?_
    change actor ∈ native.drain.config.disqualified
    rw [State.drain_disqualified]
    by_contra active
    exact active (DisqualificationEvidence.disqualified_of_expiry_completion timeouts _ native _
      actor acts
      moved open_ ((native.drain_completed_iff_of_active _ actor acts active).mp completed))
  · cases ownerless.symm.trans acts
  · rw [← drained, State.drain_disqualified]
    exact .inr (Option.some.inj (owned.symm.trans acts) ▸ gone)

/-- **The actor record.** Every completed event with an actor was completed by an accepted packet
of that actor that names it, or the actor has failed. -/
def ActorRecord (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∀ event ∈ execution.application.config.cut.completed, ∀ actor,
    setup.informationGraph.actor? event = some actor →
      (∃ message ∈ execution.network.ledger,
        message.payload.call.event? setup.informationGraph = some event ∧
          message.sender = actor) ∨
        actor ∈ execution.application.config.disqualified

/-- The actor record is kept by every response and every scheduler command. -/
theorem actorRecord_serviceInvariant (scheduler : (application setup timeouts leaks).Scheduler) :
    (application setup timeouts leaks).ServiceInvariant scheduler ActorRecord where
  respond execution who action valid := by
    have configEq := (reactive_respond_application timeouts leaks execution who action).1
    have ledgerEq := (application setup timeouts leaks).respond_ledger execution who action
    unfold ActorRecord at valid ⊢
    rw [configEq, ledgerEq]
    exact valid
  environment execution next command valid _ reached := by
    let app := application setup timeouts leaks
    have ledger : execution.network.ledger ⊆ next.network.ledger := by
      apply app.environmentStep_cases execution next command reached
        (predicate := fun _ next => execution.network.ledger ⊆ next.network.ledger)
      · exact List.Subset.refl _
      · intros; exact List.Subset.refl _
      · intro id
        change execution.network.ledger ⊆ (execution.includePending app id).network.ledger
        rw [app.includePending_network]
        cases found : execution.network.lookup id with
        | none =>
            simp only [MessageNetwork.includePending, found]
            exact List.Subset.refl _
        | some message =>
            simp only [MessageNetwork.includePending, found]
            exact List.subset_append_left _ _
      · intros; exact List.Subset.refl _
    intro event completed actor acts
    by_cases prior : event ∈ execution.application.config.cut.completed
    · rcases valid event prior actor acts with ⟨message, present, named, sender⟩ | gone
      · exact .inl ⟨message, ledger present, named, sender⟩
      · exact .inr (CompletionStep.disqualified_mono_path
          (completionPath_reactive_environmentStep timeouts leaks execution next command reached)
            gone)
    · exact actor_completion_cause execution next command reached prior completed acts

/-- The actor record holds at every legal history of the runtime from its initial law. -/
theorem actorRecord_history (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler)
    {control : (application setup timeouts leaks).Control}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control)) :
    ActorRecord control.execution :=
  (actorRecord_serviceInvariant scheduler).history (initialDistribution setup) horizon
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact fun event completed => (Finset.notMem_empty event completed).elim) trace

end Vegas
