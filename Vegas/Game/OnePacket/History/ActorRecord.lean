module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Execution.DisqualificationEvidence
public import Vegas.Ledger.Contract.AutomaticInvariant
public import Vegas.Ledger.Execution.CompletionRecords
public import Vegas.Ledger.Execution.GraphSteps

@[expose] public section

/-! # Why an event of a player is complete

At every legal history of the ledger, under arbitrary responses and every builder, a completed
event of a player was completed by an accepted packet of that player, or the player has failed
(`Vegas.actorRecord_history`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

/-- **How an event with an actor completes.** A builder command that completes it includes a
packet of the actor that names the event, or the actor has failed after the command. -/
theorem actor_completion_cause (execution next : (application setup deadlines leaks).Execution)
    (command : (application setup deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support)
    {event : setup.programOrderGraph.EventId}
    (open_ : event ∉ execution.application.config.cut.completed)
    (completed : event ∈ next.application.config.cut.completed)
    {actor : Player} (acts : setup.programOrderGraph.actor? event = some actor) :
    (∃ message ∈ next.network.ledger,
        message.payload.packet.event? setup.programOrderGraph = some event ∧
          message.sender = actor) ∨
      actor ∈ next.application.config.disqualified := by
  obtain ⟨record, present, rfl⟩ :=
    List.mem_map.mp ((next.application.config.history_exact event).mpr completed)
  have fresh : record ∉ execution.application.config.history := fun old =>
    open_ ((execution.application.config.history_exact record.event).mp (List.mem_map_of_mem old))
  rcases reactive_new_completion_cases deadlines leaks execution next command reached record fresh
    present with accepted | ⟨rfl, _⟩ | ownerless |
      ⟨onLedger, drained, _, _, _, _, owner, owned, gone⟩
  · obtain ⟨message, _, _, ledger, _, named, sender, _⟩ := accepted
    exact .inl ⟨message, ledger, named, Option.some.inj (sender.symm.trans acts)⟩
  · obtain ⟨_, performed, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
    obtain ⟨_, drained, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp performed
    obtain ⟨onLedger, moved, rfl⟩ : ∃ onLedger ∈ (environmentStep deadlines execution.application
        (.expire record.event)).support, onLedger.drain = _ :=
      (PMF.mem_support_map_iff _ _ _).mp drained
    refine .inr ?_
    change actor ∈ onLedger.drain.config.disqualified
    rw [State.drain_disqualified]
    by_contra active
    exact active (DisqualificationEvidence.disqualified_of_expiry_completion deadlines _ onLedger _
      actor acts
      moved open_ ((onLedger.drain_completed_iff_of_active _ actor acts active).mp completed))
  · cases ownerless.symm.trans acts
  · rw [← drained, State.drain_disqualified]
    exact .inr (Option.some.inj (owned.symm.trans acts) ▸ gone)

/-- **The actor record.** Every completed event with an actor was completed by an accepted packet
of that actor that names it, or the actor has failed. -/
def ActorRecord (execution : (application setup deadlines leaks).Execution) : Prop :=
  ∀ event ∈ execution.application.config.cut.completed, ∀ actor,
    setup.programOrderGraph.actor? event = some actor →
      (∃ message ∈ execution.network.ledger,
        message.payload.packet.event? setup.programOrderGraph = some event ∧
          message.sender = actor) ∨
        actor ∈ execution.application.config.disqualified

/-- The actor record is kept by every response and every builder command. -/
theorem actorRecord_runInvariant (builder : (application setup deadlines leaks).Builder) :
    (application setup deadlines leaks).RunInvariant builder ActorRecord where
  respond execution who action valid := by
    have configEq := (reactive_respond_application deadlines leaks execution who action).1
    have ledgerEq := (application setup deadlines leaks).respond_ledger execution who action
    unfold ActorRecord at valid ⊢
    rw [configEq, ledgerEq]
    exact valid
  environment execution next command valid _ reached := by
    let app := application setup deadlines leaks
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
          (completionPath_reactive_environmentStep deadlines leaks execution next command reached)
            gone)
    · exact actor_completion_cause execution next command reached prior completed acts

/-- The actor record holds at every legal history of the ledger from its initial law. -/
theorem actorRecord_history (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder)
    {control : (application setup deadlines leaks).Control}
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control)) :
    ActorRecord control.execution :=
  (actorRecord_runInvariant builder).history (initialDistribution setup) horizon
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact fun event completed => (Finset.notMem_empty event completed).elim) trace

end Vegas
