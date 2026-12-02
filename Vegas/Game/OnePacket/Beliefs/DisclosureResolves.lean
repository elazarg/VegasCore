module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.IntendedForPlayer
public import Vegas.Game.SourcePrefixPublications
public import Vegas.Game.OnePacket.Choice.PrescribedSupport
public import Vegas.Game.OnePacket.Choice.IntendedProjection
public import Vegas.Pending.ReactiveDisclosure
public import Vegas.EventGraph.ResolutionProvenance

@[expose] public section

/-! # Disclosures resolve at states forced for the observer

From a point intended for a player at which no reveal of the player has failed,
a step in which the player discloses leaves no failed reveal of the player
(`Vegas.SourceProgram.ProtocolState.not_revealFailed_step`). The source action
decoded from a disclosure discloses
(`Vegas.SourceProgram.decodeEventAction_disclosure_true`), and a point decoded
past a reveal whose stored publication is a failure shows that reveal failed
(`Vegas.SourceProgram.ProtocolState.revealFailed_of_decode_failure`).

For a well-formed setup, along every history the configuration decodes to a
point intended for a given player or at which it owes a failed reveal
(`Vegas.decodedState_intendedFor_or_owes`). At a state forced for the observer,
another player owes no failed reveal, so its point is intended for it; were its
disclosure's resolution a failure, completing the reveal by disclosing would
decode to a failed reveal of a disclosing player intended for, which cannot be.
So every other player's canonical disclosure resolves
(`Vegas.disclosureResolves_of_forced`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The source action decoded from a disclosure discloses. -/
theorem decodeEventAction_disclosure_true {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) :
    ∀ (count : Nat) (bound : count < eventCount program) {payload : L.Ty}
      (outputEq : outputLayout program ⟨count, bound⟩ = .publication payload),
      OwnAction.disclosure (decodeEventAction program ⟨count, bound⟩
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)) = true := by
  induction program with
  | ret _ =>
      intro count bound
      simp [eventCount] at bound
  | sample _ _ _ next ih =>
      intro count bound payload outputEq
      cases count with
      | zero => cases outputEq
      | succ count => exact ih count (Nat.lt_of_succ_lt_succ bound) outputEq
  | commit name commitOwner fresh guard next ih =>
      intro count bound payload outputEq
      cases count with
      | zero => cases outputEq
      | succ count => exact ih count (Nat.lt_of_succ_lt_succ bound) outputEq
  | reveal published revealOwner name fresh source unresolved next ih =>
      intro count bound payload outputEq
      cases count with
      | zero => rfl
      | succ count => exact ih count (Nat.lt_of_succ_lt_succ bound) outputEq

namespace ProtocolState

/-- **A disclosing player's reveals stay successful.** From a point intended for
a player at which no reveal of the player has failed, a step in which the
player discloses at its reveals leaves no failed reveal of the player. -/
theorem not_revealFailed_step (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    (joint : Player → Option (OwnAction Player L)) → (target : ProtocolState program) →
    IntendedFor who program state → ¬ RevealFailed who program state →
    OwnAction.disclosure (joint who) = true →
    target ∈ (step program state joint).support → ¬ RevealFailed who program target
  | _, _, .ret _, _, _, _, _, clean, _, reached => by
      rw [step, PMF.mem_support_pure_iff] at reached
      rw [reached]
      exact clean
  | _, _, .sample _ _ _ next, state, joint, target, intended, clean, discloses, reached => by
      cases state with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image] at reached
          obtain ⟨value, _, rfl⟩ := reached
          exact not_revealFailed_entry who next _
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨after, supported, rfl⟩ := reached
          exact not_revealFailed_step who next rest joint after intended clean discloses supported
  | _, _, .commit _ _ _ _ next, state, joint, target, intended, clean, discloses, reached => by
      cases state with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          exact not_revealFailed_entry who next _
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨after, supported, rfl⟩ := reached
          exact not_revealFailed_step who next rest joint after intended clean discloses supported
  | _, _, .reveal published owner name fresh source _ next, state, joint, target, intended,
      clean, discloses, reached => by
      cases state with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          rintro (⟨same, failed⟩ | later)
          · subst same
            rw [discloses] at failed
            obtain ⟨_, value, opened⟩ := Config.IntendedFor.reveal_own intended fresh source
            rw [base_entry, opened] at failed
            cases failed
          · exact not_revealFailed_entry who next _ later
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨after, supported, rfl⟩ := reached
          rintro (⟨same, failed⟩ | later)
          · exact clean (Or.inl ⟨same, (base_step next rest joint after supported) ▸ failed⟩)
          · exact not_revealFailed_step who next rest joint after intended
              (fun earlier => clean (Or.inr earlier)) discloses supported later


end ProtocolState

end Vegas.SourceProgram

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- Being intended for a player or owing a failed reveal is closed under every
source step. -/
theorem intendedForOrOwes_stepClosed (who : Player) :
    StepClosed setup (fun point => ProtocolState.IntendedFor who setup.program point ∨
      ProtocolState.OwesFailure who setup.program point) :=
  fun state joint target holds reached =>
    ProtocolState.intendedForOrOwes_step who setup.program state joint target holds reached

/-- **Intended for a player or owing along every history.** For a well-formed
setup, along every history of a response menu of the supplied runtime, under any
scheduler, the configuration decodes to a point intended for the player or at
which the player owes a failed reveal. -/
theorem decodedState_intendedFor_or_owes (wellFormed : setup.WellFormed) (who : Player)
    (profile : BehavioralProfile setup.program)
    (menu : (application setup timeouts leaks).ResponseMenu) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) :
    ∀ {state} (_ : (menu.protocol (initialDistribution setup) horizon scheduler).Trace state)
      (control : (application setup timeouts leaks).Control), state = some control →
      DecodedState setup timeouts leaks profile (fun point =>
        ProtocolState.IntendedFor who setup.program point ∨
          ProtocolState.OwesFailure who setup.program point) (some control) := by
  intro state trace control current
  refine decodedState_history_of_stepClosed (intendedForOrOwes_stepClosed
    who) ?_
    menu horizon scheduler trace control current
  intro initial member
  exact Or.inl (ProtocolState.intendedFor_entry setup.program _
    ((setup.initialConfig_intended wellFormed member).intendedFor who))

variable {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- A ready reveal has a transmitting canonical disclosure whenever its
resolution cannot fail. It suffices to exclude failure for both values of the
disclosure bit, since an available reveal always fails at `false`. -/
theorem disclosureResolves_of_no_failing_reveal
    {control : (application setup timeouts leaks).Control}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control)) (who : Player)
    (notFailing : ∀ {event : setup.informationGraph.EventId}
      {payload : L.Ty}
      {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding who payload)}
      {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
      {outputEq : setup.informationGraph.outputLayout event = .publication payload}
      {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
        (setup.informationGraph.nodes event) = .resolve who payload binding checks},
      nodeView setup.informationGraph event = .resolve who payload binding checks outputEq codeEq →
      control.execution.application.config.cut.Ready event →
      who ∉ control.execution.application.config.defaulted →
      ¬ (∀ disclose, EventGraph.EventCode.resolveOutput? binding checks disclose
        control.execution.application.config.store = some .failure)) :
    DisclosureResolves setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) := by
  intro event pending owner payload binding checks outputEq codeEq node
  obtain ⟨turn, _, owned, _⟩ := pendingEvent_spec (timeouts := timeouts) (setup := setup) pending
  have ownerEq : owner = who :=
    Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
  subst ownerEq
  have facts := legalFacts setup leaks horizon scheduler control trace
  have ready : control.execution.application.config.cut.Ready event :=
    (control.execution.application.publicView_eventReady event).mp
      (PublicView.ownTurn?_spec _ owner event turn).1
  have fieldsAvailable : ∀ field ∈ insert binding.field
      (EventGraph.GuardCheck.listReadFields checks),
      (control.execution.application.config.store field).isSome = true := by
    intro field member
    apply control.execution.application.config.read_available ready
    rw [← EventGraph.EventCode.readFields_cast outputEq (setup.informationGraph.nodes event),
      codeEq]
    exact member
  have active := control.execution.application.active_of_ready_owned facts.quiescent ready owned
  obtain ⟨result, resolved⟩ := Option.isSome_iff_exists.mp
    (EventGraph.EventCode.resolveOutput?_isSome binding checks true _ fieldsAvailable)
  have discloses : (cast (congrArg EventGraph.EventField.Action outputEq)
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true) : Bool) = true := by
    simp
  cases result with
  | success value =>
      have stored := EventGraph.EventCode.binding_success_of_resolve_success binding checks true
        control.execution.application.config.store value resolved
      obtain ⟨candidate, accepted, candidateOwner, _verified, _packet⟩ :=
        EventGraphRuntime.reactiveResolutionPacket_provenance timeouts leaks
          control.execution.application facts.binding owner event payload binding checks outputEq
          _ active discloses value stored
      apply (canonicalServiceDecision_openable timeouts) leaks owner
        (control.execution.logs owner)
        (control.execution.observe (application setup timeouts leaks) owner) event owner payload
          binding checks outputEq codeEq node active value _ candidate accepted candidateOwner
      change binding.get? (setup.informationGraph.playerStore owner
        control.execution.application.config.store) = _
      rw [EventGraph.FieldRef.get?_playerStore binding owner _ rfl, stored]
  | failure =>
      exact (notFailing node ready active fun disclose => by
        cases disclose
        · exact EventGraph.EventCode.resolveOutput?_false_eq_failure binding checks _
            fieldsAvailable
        · exact resolved).elim

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph}

/-- At a decoded point with no reveal debt or earlier failed reveal for a
player, its canonical disclosure at a ready reveal transmits. -/
theorem disclosureResolves_of_decoded_debtFree (wellFormed : setup.WellFormed)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) {rank : Nat} {point : ProtocolState setup.program}
    (ordered : control.execution.application.config.cut.IsPrefix rank)
    (decoded : sourceServicePrefix? setup rank control.execution.application.config = some point)
    (notOwed : ¬ ProtocolState.OwesFailure who setup.program point)
    (clean : ¬ ProtocolState.RevealFailed who setup.program point) :
    DisclosureResolves setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) := by
  have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace
    (initialDistribution setup) horizon scheduler trace
  apply disclosureResolves_of_no_failing_reveal rawTrace who
  intro event payload binding checks outputEq codeEq _node ready active failing
  have resolved := failing true
  obtain ⟨foundRank, ⟨residual⟩, holds⟩ := decodedState_intendedFor_or_owes (timeouts := timeouts)
    wellFormed who (failureProfile setup.program) _ horizon scheduler trace control rfl
  have sameRank := EventOrder.Cut.IsPrefix.unique ordered residual.checkpoint.ordered
  subst foundRank
  have pointEq : residual.lift (ProtocolState.entry residual.program residual.source) = point :=
    Option.some.inj (residual.decode.symm.trans decoded)
  have intended : ProtocolState.IntendedFor who setup.program point :=
    (holds _ decoded).resolve_right notOwed
  have owned := nodeView_resolve_actor outputEq codeEq
  have stepEq := control.execution.application.config.step_eq_map_of_code event ready
    outputEq _ codeEq true (PMF.pure .failure)
    (by
      simp only [EventGraph.EventCode.effectiveAction, EventGraph.EventCode.actor,
        ite_eq_right active]
      rw [EventGraph.EventCode.resolve_eval?, resolved]
      rfl)
  rw [PMF.pure_map] at stepEq
  have member : control.execution.application.config.complete event ready
      (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)
      (cast (congrArg EventGraph.EventField.Value outputEq.symm)
        (PublicationResult.failure : PublicationResult (L.Val payload))) ∈
      (control.execution.application.config.step event ready
        (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)).support := by
    rw [stepEq]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨next, reached⟩ := residual.step event ready _ _ member
  rw [pointEq] at reached
  have atEvent : control.execution.application.config.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun query =>
      setup.informationGraph.sequentialize_mem_completed_iff_lt_of_ready _ ready⟩
  have atRank := atEvent.unique ordered
  subst atRank
  have nextDecoded := next.decode
  unfold sourceServicePrefix? serviceSourcePrefix? at nextDecoded
  have failedNext := ProtocolState.revealFailed_of_decode_failure setup.program event.val
    (event.val + 1) (ContextRefs.initial setup.context (outputLayout setup.program)) []
    (Revelations.initial setup.context) (outputRef setup.program) _ _ _ _ event.isLt
    (Nat.lt_succ_self _) who payload outputEq nextDecoded
    ((eventOwner?_eq_actor setup.program event).trans owned)
    (by
      change (control.execution.application.config.complete event ready _ _).outputs
        event = _
      rw [EventGraph.Config.complete_output_same])
  exact ProtocolState.not_revealFailed_step who setup.program _ _ _ intended clean
    (decodeEventAction_disclosure_true setup.program event.val event.isLt outputEq)
    reached failedNext

/-- **Disclosures resolve at states forced for the observer.** For a
well-formed setup, along every history of the one-packet game at a state forced
for the observer, every other player's canonical disclosure at its pending
reveal transmits: the player owes no failed reveal, so the decoded point is
intended for it, and its disclosure there publishes a value. -/
theorem disclosureResolves_of_forced (wellFormed : setup.WellFormed)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who actor : Player) (forced : ForcedState setup timeouts leaks who (some control))
    (other : actor ≠ who) :
    DisclosureResolves setup timeouts leaks actor (control.execution.logs actor)
      (control.execution.observe (application setup timeouts leaks) actor) := by
  obtain ⟨rank, point, ordered, decoded, forcedPoint⟩ := forced
  obtain ⟨notExcluded, notOwed⟩ := forcedPoint.2 actor other
  have publicationProvenance := publicationsDefaulted_of_decode
    (menu := bounds.onePacketMenu timeouts leaks) ⟨some control, trace⟩ control rfl ordered decoded
  apply disclosureResolves_of_decoded_debtFree wellFormed trace actor ordered decoded notOwed
  exact fun failed => notExcluded
    (ProtocolState.RevealFailed.excluded setup.program _ publicationProvenance failed)

end Vegas
