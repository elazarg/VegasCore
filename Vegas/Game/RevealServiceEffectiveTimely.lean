module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealServiceTimely
public import Vegas.Pending.AcceptedPublications

@[expose] public section

/-! # Honest accepted openings never expire

A first-turn client of a reference that opens a publication exactly when the
opening would be accepted sends a fresh opening at its first turn at each ready
publication whose opening is accepted, and stays silent at a rejected one. A
rejected opening stays rejected while the stored fields are kept. So an honest
owner's ready publication with an accepted opening is always within its
deadline at a scheduler boundary when the event is its actor's unique ready turn.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-- A publication's opening is rejected: its read footprint is stored and the
opening would not be accepted. -/
def OpeningRejected (config : (serviceGraph setup deps).Config)
    (event : (serviceGraph setup deps).EventId) : Prop :=
  (∀ field ∈ ((serviceGraph setup deps).nodes event).readFields,
    (config.store field).isSome) ∧ openingAccepted event config.store = false

variable {setup leaks}

/-- A rejected opening stays rejected while stored fields are kept. -/
theorem OpeningRejected.keep {before after : (serviceGraph setup deps).Config}
    {event : (serviceGraph setup deps).EventId}
    (kept : ∀ field value, before.store field = some value → after.store field = some value)
    (rejected : OpeningRejected setup before event) : OpeningRejected setup after event := by
  obtain ⟨available, notAccepted⟩ := rejected
  have agree : Store.AgreeOn after.store before.store
      ((serviceGraph setup deps).nodes event).readFields := by
    intro field read
    obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (available field read)
    rw [kept field value stored, stored]
  refine ⟨fun field read => ?_, by rw [openingAccepted_congr event agree, notAccepted]⟩
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (available field read)
  rw [kept field value stored]
  rfl

/-- An accepted opening's binding holds a value. -/
theorem bindingHolds_of_openingAccepted (config : (serviceGraph setup deps).Config)
    (event : (serviceGraph setup deps).EventId)
    (accepted : openingAccepted event config.store = true) : BindingHolds config event := by
  unfold BindingHolds
  unfold openingAccepted at accepted
  cases view : nodeView (serviceGraph setup deps) event with
  | resolve owner payload binding checks outputEq codeEq =>
      rw [view] at accepted
      dsimp only at accepted ⊢
      cases bound : binding.get? config.store with
      | none => simp [EventCode.resolveOutput?, bound] at accepted
      | some result =>
          cases result with
          | success value => exact ⟨value, rfl⟩
          | failure =>
              exfalso
              cases checked : GuardCheck.allAccepted? checks config.store .failure with
              | none => simp [EventCode.resolveOutput?, bound, checked] at accepted
              | some passed =>
                  cases passed <;>
                    simp [EventCode.resolveOutput?, bound, checked] at accepted
  | bind => trivial
  | sample => trivial

/-- An effective opening is required precisely when the ready publication
would be accepted. -/
private def effectivePublicationRule (reference : (serviceGraph setup deps).BehavioralProfile)
    (decides : OpensAcceptedPublications reference) : PublicationRule reference where
  exempt := OpeningRejected setup
  keep := fun kept rejected => OpeningRejected.keep kept rejected
  opens config event owner owned publication active ready := by
    obtain ⟨actorName, payload, binding, checks, outputEq, codeEq, node⟩ :=
      exists_resolve_of_publication publication
    have actorSame : actorName = owner :=
      Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
    subst actorName
    cases acceptedEq : openingAccepted event config.store
    · exact Or.inl ⟨fun field read => config.read_available ready read, acceptedEq⟩
    refine Or.inr ⟨bindingHolds_of_openingAccepted config event acceptedEq, ?_⟩
    rw [decides config event owner payload binding checks outputEq codeEq node owned active,
      acceptedEq, openAction_eq_cast_true outputEq publication]

/-- A ready, accepted publication of a first-turn effective-opening client
stays within its deadline at scheduler boundaries. -/
theorem effectivePublication_withinDeadline {horizon : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
        (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (owner : Player)
    {turns : Nat} (reference : (serviceGraph setup deps).BehavioralProfile)
    (decides : OpensAcceptedPublications reference)
    (follows : players owner = turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
      (firstTurnTiming setup turns deps) reference owner)
    (count : Nat) (within : count ≤ horizon)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (supported : execution ∈ ((serviceApplication setup deps duration leaks).roundsFrom
      (serviceInitialDistribution setup deps) scheduler players count).support)
    (event : (serviceGraph setup deps).EventId)
    (unique : (serviceGraph setup deps).OwnerSolitary event)
    (owned : (serviceGraph setup deps).actor? event = some owner)
    (ready : execution.application.config.cut.Ready event)
    (publication : ((serviceGraph setup deps).outputLayout event).IsPublication)
    (accepted : openingAccepted event execution.application.config.store = true) :
    execution.application.WithinDeadline (serviceTimeouts setup deps duration) event := by
  apply publication_withinDeadline contract timely players owner reference
    (effectivePublicationRule reference decides) follows count within execution supported event
    unique owned ready publication
  intro rejected
  exact Bool.false_ne_true (rejected.2.symm.trans accepted)

end Vegas
