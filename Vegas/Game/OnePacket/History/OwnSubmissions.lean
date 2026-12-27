module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Game.OnePacket.Choice.PendingEvent
public import Vegas.Game.OnePacket.History.ActorRecord
public import Vegas.Game.OnePacket.History.OperationalReads
public import Vegas.Game.Replay.Points

@[expose] public section

/-! # A player submits once, at its turn

A response of the one-packet game carries the credential of its event, which is issued only when all
earlier events are complete. So until a player fails, every packet of it was sent at its turn
(`Vegas.onePacket_ownSubmissionsAtTurn`). The menu offers no second packet for an event
(`Vegas.onePacket_recorded_not_offered`). So a player without a pending event can only be silent
(`Vegas.onePacket_response_eq_silence_of_no_pending`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section OwnTurn

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

variable (setup deadlines leaks) in
/-- **The own-turn record.** Every own submission of a player was made at its turn at its event, or
the player has failed. -/
def OwnTurnRecord (execution : (application setup deadlines leaks).Execution) : Prop :=
  ∀ who, ∀ entry ∈ execution.logs who, ∀ event,
    (submittedEvent? deadlines) leaks entry.action = some event →
      entry.beforeView.application.publicView.ownTurn? who = some event ∨
        who ∈ execution.application.config.disqualified

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph)

variable {bounds} in
open EventGraph in
/-- A one-packet submission names the event at its sender's turn, or a completed
event of the sender for which the sender has no packet on the ledger. -/
theorem submission_atTurn_or_unsent {horizon remaining : Nat} {who : Player}
    {builder : (application setup deadlines leaks).Builder}
    {execution : (application setup deadlines leaks).Execution}
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace
      (some ⟨remaining, some who, execution⟩))
    (action : (application setup deadlines leaks).Action)
    (member : action ∈ bounds.onePacketActions deadlines leaks who (execution.logs who)
      (execution.observe (application setup deadlines leaks) who))
    (event : setup.programOrderGraph.EventId)
    (submitted : (submittedEvent? deadlines) leaks action = some event) :
    execution.application.publicView.ownTurn? who = some event ∨
      (event ∈ execution.application.config.cut.completed ∧
        setup.programOrderGraph.actor? event = some who ∧
        ∀ message ∈ execution.network.ledger, message.sender = who →
          message.payload.packet.event? setup.programOrderGraph ≠ some event) := by
  let app := application setup deadlines leaks
  rcases ((bounds.mem_onePacketActions deadlines leaks who _ _ action).mp member).2 with
    silent | ⟨material, transmits, permitted⟩
  · unfold Ledger.submittedEvent? at submitted
    rw [silent] at submitted
    cases submitted
  have materialNamed : material.prepared.packet.event? setup.programOrderGraph = some event := by
    unfold Ledger.submittedEvent? at submitted
    rw [transmits] at submitted
    exact submitted
  obtain ⟨inputRecall, serialRecall, _⟩ := countRecall_history deadlines leaks trace
  have facts := legalFacts _ leaks _ horizon builder ⟨remaining, some who, execution⟩ trace
  set envelope := localEnvelope deadlines leaks who (execution.logs who)
    (execution.observe app who) material with envelopeEq
  obtain ⟨credentialValid, correct, first⟩ := (countPermits_eq_true_iff _ _).mp permitted
  obtain ⟨named, namedEvent, credentialEq⟩ := (EnvelopeContent.credentialValid_iff _).mp
    credentialValid
  have sameEvent : named = event := by
    have call : envelope.payload.packet = material.prepared.packet := rfl
    rw [call, materialNamed] at namedEvent
    exact (Option.some.inj namedEvent).symm
  subst sameEvent
  have sender : envelope.sender = who := rfl
  have actor := correct.actor namedEvent
  rw [sender] at actor
  have issued : ∀ predecessor ∈ setup.programOrderGraph.order.predecessors named,
      predecessor ∈ execution.application.config.cut.completed := by
    have credential : execution.application.publicView.credentialFor envelope.payload.packet =
        some ⟨named⟩ := credentialEq
    unfold PublicView.credentialFor at credential
    rw [namedEvent, Option.bind_some] at credential
    obtain ⟨_, complete⟩ := (PublicView.readinessCredential?_eq_some_iff _ named ⟨named⟩).mp
      credential
    intro predecessor predecessorMember
    exact (execution.application.config.history_exact predecessor).mp
      (complete predecessor predecessorMember)
  by_cases completed : named ∈ execution.application.config.cut.completed
  · refine Or.inr ⟨completed, actor, fun message onLedger messageSender messageNamed => ?_⟩
    obtain ⟨entry, recorded, material, _transmission, emitted, _packet⟩ :=
      facts.provenance.ledger message onLedger
    have recalled : message ∈ app.outputs (execution.logs who) := by
      exact List.mem_filterMap.mpr ⟨entry, messageSender ▸ recorded, emitted⟩
    have emitted : message ∈ execution.network.inputs := by
      rw [← inputRecall who] at recalled
      exact (List.mem_filter.mp recalled).1
    have lower : message.id.2 < envelope.id.2 := by
      have bound := facts.serials.inputs message emitted
      change message.id.2 < execution.network.nextSerial message.sender at bound
      rw [messageSender, serialRecall who] at bound
      exact bound
    exact first message ⟨recalled, messageSender.trans sender.symm, lower⟩
      (messageNamed.trans namedEvent.symm)
  · left
    have ready : execution.application.config.cut.Ready named := ⟨completed, issued⟩
    refine PublicView.ownTurn?_of_ownTurn _ who named
      ⟨(execution.application.publicView_eventReady named).mpr ready, actor,
        fun other otherReady _ => ?_⟩
    exact setup.programOrderGraph.sequentialize_ready_unique _
      ((execution.application.publicView_eventReady other).mp otherReady) ready

/-- **A one-packet submission is at its owner's turn**, unless the owner has failed. -/
theorem onePacket_submission_atTurn {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    {remaining : Nat} {who : Player} {execution : (application setup deadlines leaks).Execution}
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace
      (some ⟨remaining, some who, execution⟩))
    (action : (application setup deadlines leaks).Action)
    (member : action ∈ bounds.onePacketActions deadlines leaks who (execution.logs who)
      (execution.observe (application setup deadlines leaks) who))
    (event : setup.programOrderGraph.EventId)
    (submitted : (submittedEvent? deadlines) leaks action = some event) :
    execution.application.publicView.ownTurn? who = some event ∨
      who ∈ execution.application.config.disqualified := by
  rcases submission_atTurn_or_unsent (deadlines := deadlines) trace action member
    event submitted with
    turn | ⟨completed, actor, unsent⟩
  · exact .inl turn
  · refine .inr ((actorRecord_history horizon builder trace event completed who
      actor).resolve_left ?_)
    rintro ⟨message, onLedger, named, sender⟩
    exact unsent message onLedger sender named

/-- **The own-turn record holds along one-packet histories.** At every history of the one-packet
game, under every builder, every own submission of a player was made at its turn at its event, or
the player has failed. -/
theorem ownTurnRecord_history (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder) :
    ∀ {state} (_ : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup)
        horizon builder).Trace state) (control : (application setup deadlines leaks).Control),
      state = some control → OwnTurnRecord setup deadlines leaks control.execution := by
  let app := application setup deadlines leaks
  let menu := bounds.onePacketMenu deadlines leaks
  intro state trace
  induction trace with
  | start => intro _ initialized; cases initialized
  | @extend before after prior joint legal realized ih =>
      intro control current
      subst current
      cases before with
      | none =>
          change some control ∈ ((initialDistribution setup).map fun state =>
            some ⟨horizon, none, ReactiveApplication.Execution.initial app state⟩).support
            at realized
          obtain ⟨state, _, same⟩ := PMF.support_map .. ▸ realized
          cases Option.some.inj same
          exact fun _ _ member => (List.not_mem_nil member).elim
      | some previous =>
          have record := ih previous rfl
          have rawPrior := menu.toRawTrace (initialDistribution setup) horizon builder prior
          rcases previous with ⟨remaining, actor, execution⟩
          cases actor with
          | some who =>
              have localLegal := legal.2 who
              cases selected : joint who with
              | none =>
                  simp [selected, ReactiveApplication.ResponseMenu.protocol,
                    ReactiveApplication.actor] at localLegal
              | some action =>
                  rw [selected] at localLegal
                  have chosen : action ∈ bounds.onePacketActions deadlines leaks who
                      (execution.logs who) (execution.observe app who) := localLegal.2
                  have responded : some control = some (⟨remaining, none,
                      execution.respond app who action⟩ : app.Control) := by
                    change some control ∈ (PMF.pure (some (⟨remaining, none,
                      execution.respond app who ((joint who).getD ⟨none⟩)⟩ : app.Control))).support
                      at realized
                    rw [selected, Option.getD_some, PMF.mem_support_pure_iff] at realized
                    exact realized
                  cases Option.some.inj responded
                  have configEq :=
                    (reactive_respond_application deadlines leaks execution who action).1
                  intro observer entry entryMember event submitted
                  change entry ∈ (execution.respond app who action).logs observer at entryMember
                  change _ ∨ _ ∈ (execution.respond app who action).application.config.disqualified
                  rw [configEq]
                  rw [respond_recall deadlines leaks execution who observer action]
                    at entryMember
                  split at entryMember
                  · rename_i same
                    subst same
                    rcases List.mem_append.mp entryMember with old | new
                    · exact record observer entry old event submitted
                    · cases List.mem_singleton.mp new
                      exact onePacket_submission_atTurn (deadlines := deadlines) bounds rawPrior
                        action chosen event submitted
                  · exact record observer entry entryMember event submitted
          | none =>
              cases remaining with
              | zero =>
                  cases (PMF.mem_support_pure_iff _ _).mp realized
                  exact record
              | succ remaining =>
                  obtain ⟨command, _, moved⟩ :=
                    Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ realized)
                  obtain ⟨next, reached, nextEq⟩ := PMF.support_map .. ▸ moved
                  cases nextEq
                  intro who entry entryMember event submitted
                  change entry ∈ next.logs who at entryMember
                  rw [app.environmentStep_recall execution next command reached] at entryMember
                  exact (record who entry entryMember event submitted).imp_right fun gone =>
                    CompletionStep.disqualified_mono_path (completionPath_reactive_environmentStep
                      deadlines leaks execution next command reached) gone

/-- **Until a player fails, it submits only at its turns.** -/
theorem onePacket_ownSubmissionsAtTurn {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    {who : Player} (active : who ∉ control.execution.application.config.disqualified) :
    OwnSubmissionsAtTurn deadlines leaks control.execution who :=
  fun entry member event submitted => (ownTurnRecord_history (deadlines := deadlines) bounds horizon
    builder trace control rfl who entry member event submitted).resolve_right active

end OwnTurn

section Silence

variable {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  [Fintype Player] {bounds : MessageBounds setup.programOrderGraph}
  {initial : PMF (application setup deadlines leaks).State} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **No second packet.** Along every history of the one-packet game, the menu
offers no packet naming an event the player's recall has submitted for. -/
theorem onePacket_recorded_not_offered {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) (event : setup.programOrderGraph.EventId)
    (recorded : eventRecorded deadlines leaks (control.execution.logs who) event = true)
    (response : (application setup deadlines leaks).Action)
    (named : (submittedEvent? deadlines) leaks response = some event) :
    response ∉ bounds.onePacketActions deadlines leaks who (control.execution.logs who)
      (control.execution.observe (application setup deadlines leaks) who) := by
  intro member
  have rawTrace : ((application setup deadlines leaks).protocol (initialDistribution setup) horizon
    builder).Trace
      (some control) :=
    (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup) horizon builder
      trace
  unfold Ledger.submittedEvent? at named
  cases sends : response.transmission with
  | none =>
      rw [sends] at named
      cases named
  | some material =>
      rw [sends] at named
      dsimp only at named
      obtain ⟨entry, entryMember, submitted⟩ := List.any_eq_true.mp recorded
      have submittedEq := of_decide_eq_true submitted
      unfold Ledger.submittedEvent? at submittedEq
      cases transmits : entry.action.transmission with
      | none =>
          rw [transmits] at submittedEq
          cases submittedEq
      | some earlier =>
          rw [transmits] at submittedEq
          dsimp only at submittedEq
          obtain ⟨message, emits, call⟩ := (transmissionsEmitted_runInvariant (deadlines :=
            deadlines) builder).history
            (initialDistribution setup) horizon (fun _ _ _ _ member =>
              (List.not_mem_nil member).elim)
            rawTrace who entry entryMember earlier transmits
          have output : message ∈ (application setup deadlines leaks).outputs
              (control.execution.logs who) :=
            List.mem_filterMap.mpr ⟨entry, entryMember, emits⟩
          obtain ⟨_, permitted⟩ := (bounds.mem_onePacketActions deadlines leaks who _ _
            response).mp member
          have verdict : CountPermits ((application setup deadlines leaks).outputs
              (control.execution.logs who))
              (localEnvelope deadlines leaks who (control.execution.logs who)
                (control.execution.observe (application setup deadlines leaks) who) material) := by
            rcases permitted with silent | ⟨other, otherSends, counted⟩
            · rw [sends] at silent
              cases silent
            · rw [sends] at otherSends
              cases Option.some.inj otherSends
              exact (countPermits_eq_true_iff _ _).mp counted
          have recalled := countRecall_history deadlines leaks rawTrace
          have packetEq : (localEnvelope deadlines leaks who (control.execution.logs who)
              (control.execution.observe (application setup deadlines leaks) who)
                material).payload.packet =
              material.prepared.packet := rfl
          have first := verdict.2.2 message
          rw [localEnvelope_eq_of_recall deadlines leaks control.execution recalled.1
            recalled.2.1 who material] at first
          apply first (earlierOwnPacket_of_output rawTrace who _ message output)
          rw [call, submittedEq]
          rw [localEnvelope_eq_of_recall deadlines leaks control.execution recalled.1
            recalled.2.1 who material] at packetEq
          rw [packetEq, named]

end Silence

section Choices

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph}

local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup deadlines leaks)
    (fun next : Ledger.State setup.programOrderGraph =>
      EventGraph.Config.disqualified (Ledger.State.config next) = ∅)

/-- If a player has not failed and no event of its is pending, then the one-packet menu forces
silence. This holds for every legal policy at the input. -/
theorem onePacket_response_eq_silence_of_no_pending
    {horizon : Nat} {builder : (application setup deadlines leaks).Builder}
    {remaining : Nat} {owner : Player} {execution : (application setup deadlines leaks).Execution}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace
      (some ⟨remaining, some owner, execution⟩))
    (active : owner ∉ execution.application.config.disqualified)
    (noPending : pendingEvent setup deadlines leaks owner (some (execution.logs owner,
      execution.observe (application setup deadlines leaks) owner)) = none)
    (response : (application setup deadlines leaks).Action)
    (offered : response ∈ bounds.onePacketActions deadlines leaks owner
      (execution.logs owner) (execution.observe (application setup deadlines leaks) owner)) :
    response = ⟨none⟩ := by
  have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup)
    horizon builder trace
  have records : ∀ event, execution.application.publicView.ownTurn? owner = some event →
      eventRecorded deadlines leaks (execution.logs owner) event = true := by
    intro event turn
    cases actual : eventRecorded deadlines leaks (execution.logs owner) event with
    | true => rfl
    | false =>
        have pending : pendingEvent setup deadlines leaks owner (some (execution.logs owner,
            execution.observe (application setup deadlines leaks) owner)) = some event :=
          pendingEvent_of_spec (deadlines := deadlines) turn actual
        rw [noPending] at pending
        cases pending
  have silent : response.transmission = none := by
    rcases ((bounds.mem_onePacketActions deadlines leaks owner _ _ response).mp
      offered).2 with
      silent | ⟨material, transmits, permitted⟩
    · exact silent
    · exfalso
      have valid := ((countPermits_eq_true_iff _ _).mp permitted).1
      obtain ⟨event, named, _⟩ := (EnvelopeContent.credentialValid_iff _).mp valid
      have submitted : (submittedEvent? deadlines) leaks response = some event := by
        unfold Ledger.submittedEvent?
        rw [transmits]
        exact named
      have turn := (onePacket_submission_atTurn (deadlines := deadlines) bounds rawTrace response
        offered event submitted).resolve_right active
      exact onePacket_recorded_not_offered (deadlines := deadlines) trace owner event
        (records event turn) response submitted offered
  cases response
  cases silent
  rfl

end Choices

end Vegas
