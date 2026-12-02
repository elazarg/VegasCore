module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.LateCertificate

@[expose] public section

/-! # The owner shape after a response at a first activation

At a first activation of `who` for its pending event, the response `who` makes
there is recorded by an entry whose view has the event as `who`'s turn
(`Vegas.respondEntry_activatedAt`). So every later decision of `who` whose recall
extends the site's recall by that entry is a late delivery of the event: from
it, a profile assembled from the certificate's components with any law
installed at the site plays the late owner shape, the late component of the
key's weights while `who` has sent nothing for the event
(`Vegas.certificate_firstActivation_lateOwnerShape`). The site itself is not
covered: there the installed law is played, and other first activations with
the site's recall are not late deliveries. With the late component of an option
or silence installed at the site, the profile plays the late owner shape from
the site's execution, the installed law at the site and the late component
after a response there
(`Vegas.certificate_firstActivation_lateOwnerShapeFrom`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

omit [Fintype Player] [(application setup timeouts leaks).FiniteNature
    (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)] in
/-- The entry recording a response at a view whose turn is `event` activates
`event`. -/
theorem respondEntry_activatedAt {who : Player} {execution : (application setup timeouts
  leaks).Execution}
    {event : setup.informationGraph.EventId}
    (turn : execution.application.publicView.ownTurn? who = some event)
    (response : (application setup timeouts leaks).Action) :
    ActivatedAt setup timeouts leaks who event (respondEntry timeouts leaks execution who
      response) :=
  turn

/-- **The owner shape after a response at a first activation.** At a forced
history of a site of `who` with `event` pending, a profile assembled from the
certificate's components with any law installed at the site plays the late
owner shape from the site's recall extended by the entry of a response there:
every later decision of `who` with that recall and nothing sent for the event
plays the late component of the key's weights. -/
theorem certificate_firstActivation_lateOwnerShape
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (onePacketN).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos
      scale_le_one weights targetSequence) (n : ℕ) {who : Player}
    (site : (onePacketN).InformationSite who) {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (law : PMF ((onePacketN).Choice who site.1))
    (history : (onePacketN).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (forced : ForcedState setup timeouts leaks who history.1.state)
    (response : (application setup timeouts leaks).Action) :
    LateOwnerShape setup timeouts leaks bounds horizon scheduler (sequence n) (scale_pos n).le
      (scale_le_one n) slots
      (Profile.update (sig := (onePacketN).behavioralSignature) (targetSequence n).strategy who
        (((targetSequence n).strategy who).withLaw site.1 law)) who event
      execution.application.config
      (execution.logs who ++ [respondEntry timeouts leaks execution who response]) := by
  intro later laterRemaining reached state holds
  obtain ⟨atSent, extends_, unrecordedHere⟩ := (by simpa only [state] using holds :
    LateUnsent setup timeouts leaks who event execution.application.config
      (execution.logs who ++ [respondEntry timeouts leaks execution who response])
      (some ⟨laterRemaining, some who, reached⟩))
  unfold LateOwnerChoiceLaw
  rw [Profile.update_same]
  -- The later recall is longer than the site's, so the decision is not the site's.
  have notSite : (some (reached.logs who, reached.observe (application setup timeouts leaks) who) :
      (application setup timeouts leaks).Info) ≠ site.1 := by
    intro same
    rw [atSite, Option.some.injEq, Prod.mk.injEq] at same
    have longer := extends_.length_le
    rw [same.1, List.length_append, List.length_singleton] at longer
    omega
  rw [BehavioralPolicy.withLaw_of_ne _ _ _ notSite]
  left
  have forcedHere : ForcedState setup timeouts leaks who later.state := by
    rw [current] at forced
    obtain ⟨forcedRank, forcedPoint, forcedOrdered, forcedDecoded, forcedHolds⟩ := forced
    rw [state]
    exact ⟨forcedRank, forcedPoint, by rw [atSent]; exact forcedOrdered,
      by rw [atSent]; exact forcedDecoded, forcedHolds⟩
  rw [atSite] at pending
  obtain ⟨turn, readyView, _, _⟩ := pendingEvent_spec (timeouts := timeouts) pending
  have ready : reached.application.config.cut.Ready event := by
    rw [atSent]
    exact (execution.application.publicView_eventReady event).mp readyView
  have activated : ∃ entry ∈ reached.logs who, ActivatedAt setup timeouts leaks who event entry :=
    ⟨respondEntry timeouts leaks execution who response,
      extends_.subset (List.mem_append_right _ (List.mem_singleton_self _)),
      respondEntry_activatedAt setup timeouts leaks turn response⟩
  exact ⟨_, (certificate_strategyShape setup timeouts leaks bounds horizon scheduler sequence scale
    scale_pos scale_le_one weights targetSequence assembled n who later laterRemaining reached
    event state forcedHere ready activated).1 unrecordedHere⟩

/-- **The owner shape from a first activation.** At a forced history of a site
of `who` with `event` pending, a profile assembled from the certificate's
components with the late component of an option or silence installed at the
site plays the late owner shape from the site's execution: the installed law at
the site itself, and the late component of the key's weights at every later
decision whose recall extends the site's by the entry of a response there. -/
theorem certificate_firstActivation_lateOwnerShapeFrom
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (onePacketN).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos
      scale_le_one weights targetSequence) (n : ℕ) {who : Player}
    (site : (onePacketN).InformationSite who) {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (law : PMF ((onePacketN).Choice who site.1))
    (lawShape : (∃ option : LateOption slots, law = onePacketLate setup timeouts leaks bounds
      horizon
        scheduler sequence scale scale_pos scale_le_one n ((onePacketN).agentAt site) option) ∨
      law = PMF.pure (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
        scheduler who
        site.1))
    (history : (onePacketN).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (forced : ForcedState setup timeouts leaks who history.1.state) :
    LateOwnerShapeFrom setup timeouts leaks bounds horizon scheduler (sequence n) (scale_pos n).le
      (scale_le_one n) slots
      (Profile.update (sig := (onePacketN).behavioralSignature) (targetSequence n).strategy who
        (((targetSequence n).strategy who).withLaw site.1 law)) who event execution := by
  intro later laterRemaining reached state holds sameView extended
  by_cases sameRecall : reached.logs who = execution.logs who
  · -- The site itself: the installed late option or silence.
    unfold LateOwnerChoiceLaw
    rw [Profile.update_same]
    have same : (some (reached.logs who, reached.observe (application setup timeouts leaks) who) :
        (application setup timeouts leaks).Info) = site.1 := by
      rw [atSite, sameRecall, sameView sameRecall]
    obtain ⟨siteInfo, decision⟩ := site
    change _ = siteInfo at same
    subst same
    rw [BehavioralPolicy.withLaw_self]
    rcases lawShape with ⟨option, lawEq⟩ | lawEq
    · left
      refine ⟨PMF.pure option, ?_⟩
      rw [lawEq, PMF.pure_bind]
      rfl
    · right
      exact lawEq
  · -- Later: the late component, after a response at the site.
    obtain ⟨response, extends_⟩ := extended sameRecall
    have unsent : LateUnsent setup timeouts leaks who event execution.application.config
        (execution.logs who ++ [respondEntry timeouts leaks execution who response])
        later.state := by
      rw [state] at holds ⊢
      exact ⟨holds.1, extends_, holds.2.2⟩
    exact certificate_firstActivation_lateOwnerShape setup timeouts leaks bounds horizon scheduler
      sequence scale scale_pos scale_le_one weights targetSequence assembled n site pending law
      history current atSite forced response later laterRemaining reached state unsent

end Vegas
