module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.FreshSlots
public import Vegas.Game.OnePacket.History.OwnerView
public import Vegas.Game.OnePacket.Protocol

@[expose] public section

/-! # What a player's recall records along one-packet histories

Along every history of the one-packet game:

* every initial handle carries the meaning of its input
  (`Vegas.initialCandidates_of_trace`): a one-packet commitment names a
  prepared handle, so no submission and no inclusion touches an initial one;
* each recalled entry of a player was taken at an application state that the
  current state grows from (`Vegas.StateGrows`: stored values and completions
  persist and fixed meanings stay), at which the player's prepared handles were
  fresh exactly when unnamed by its packets before that entry, and its recorded
  response is recorded at the current state (`Vegas.recallRecord_of_trace`):
  the response emits its packet, its certificate request is the canonical request of
  the emitted certificate, and a commitment's handle holds the value it prepared.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

section Transitions

/-- **A one-packet transition** is a one-packet response of the actor, a
builder command, or a stutter. -/
theorem onePacket_transition_cases {current next : (application setup deadlines leaks).Control}
    {joint : Player → Option (application setup deadlines leaks).Action}
    (legal : (onePacketProtocol setup deadlines leaks bounds horizon builder).Legal (some current)
      joint)
    (reached : some next ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup) horizon
      builder (some current) joint).support) :
    (∃ who action, action ∈ bounds.onePacketActions deadlines leaks who
        (current.execution.logs who) (current.execution.observe (application setup deadlines
          leaks) who) ∧
      next.execution = current.execution.respond (application setup deadlines leaks) who action) ∨
    (∃ command, next.execution ∈
      (current.execution.environmentStep (application setup deadlines leaks) command).support) ∨
    next.execution = current.execution := by
  rcases current with ⟨remaining, actor, execution⟩
  cases actor with
  | some who =>
      have localLegal := legal.2 who
      cases selected : joint who with
      | none =>
          simp only [selected] at localLegal
          exact absurd rfl localLegal
      | some action =>
          rw [selected] at localLegal
          have nextEq := Option.some.inj ((PMF.mem_support_pure_iff _ _).mp reached)
          refine Or.inl ⟨who, action, localLegal.2, ?_⟩
          rw [nextEq]
          simp only [selected, Option.getD_some]
  | none =>
      cases remaining with
      | zero =>
          right; right
          rw [Option.some.inj ((PMF.mem_support_pure_iff _ _).mp reached)]
      | succ remaining =>
          obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
          obtain ⟨after, supported, same⟩ := PMF.support_map .. ▸ moved
          cases Option.some.inj same
          exact Or.inr (Or.inl ⟨command, supported⟩)

/-- A one-packet commitment names a prepared handle of its sender. -/
theorem onePacket_commitment_handle {who : Player}
    {past : List (application setup deadlines leaks).PlayerEntry}
    {view : (application setup deadlines leaks).PlayerView} {response : (application setup deadlines
      leaks).Action}
    (member : response ∈ bounds.onePacketActions deadlines leaks who past view)
    {material : (application setup deadlines leaks).Submission}
    (sends : response.transmission = some material) {event : setup.programOrderGraph.EventId}
    {handle : Handle setup.programOrderGraph} (packet : material.prepared.packet = .commitment event
      handle) :
    ∃ serial, handle = (who, .prepared serial) := by
  obtain ⟨_, permitted⟩ := (bounds.mem_onePacketActions deadlines leaks who _ _
    response).mp member
  rcases permitted with silent | ⟨other, otherSends, counted⟩
  · rw [sends] at silent
    cases silent
  rw [sends] at otherSends
  cases Option.some.inj otherSends
  have correct := ((countPermits_eq_true_iff _ _).mp counted).2.1
  have packetEq : (localEnvelope deadlines leaks who past view material).payload.packet =
      material.prepared.packet := rfl
  unfold CountPacketCorrect at correct
  rw [packetEq, packet] at correct
  obtain ⟨_, _, owner, ⟨serial, prepared⟩, _⟩ := correct
  exact ⟨serial, Prod.ext owner prepared⟩

end Transitions

section Initial

omit [Fintype Player] in
/-- Registering a submission keeps every initial handle. -/
private theorem register_lookup_initial (submission : PreparedPacket setup.programOrderGraph)
    (state : Ledger.State setup.programOrderGraph) (who player : Player)
    (input : setup.programOrderGraph.InputId) :
    (submission.register state who).candidates.lookup (player, .initial input) =
      state.candidates.lookup (player, .initial input) := by
  rcases submission with ⟨packet, opening⟩
  unfold PreparedPacket.register
  split
  · split
    · apply CommitmentCandidates.lookup_prepare_other
      intro same
      cases congrArg Prod.snd same
    · rfl
  · rfl

/-- A one-packet response keeps every initial handle. -/
theorem respond_lookup_initial (execution : (application setup deadlines leaks).Execution) (who :
  Player)
    (action : (application setup deadlines leaks).Action)
    (member : action ∈ bounds.onePacketActions deadlines leaks who (execution.logs who)
      (execution.observe (application setup deadlines leaks) who))
    (player : Player) (input : setup.programOrderGraph.InputId) :
    (execution.respond (application setup deadlines leaks) who action).application.candidates.lookup
        (player, .initial input) =
      execution.application.candidates.lookup (player, .initial input) := by
  rcases action with ⟨transmission⟩
  cases transmission with
  | none => rfl
  | some material =>
      change (submitStep (material.prepared.register execution.application who) who
        material.prepared.packet).candidates.lookup (player, .initial input) = _
      rw [← register_lookup_initial material.prepared execution.application who player input]
      cases packet : material.prepared.packet with
      | opening | malformed => simp only [submitStep]
      | commitment event handle =>
          obtain ⟨serial, rfl⟩ := onePacket_commitment_handle (deadlines := deadlines) member rfl
            packet
          simp only [submitStep, ↓reduceIte]
          apply CommitmentCandidates.lookup_freeze_other
          intro same
          cases congrArg Prod.snd same

omit [Fintype Player] in
/-- A builder command of the one-packet game keeps every initial handle. -/
theorem environment_lookup_initial (execution next : (application setup deadlines leaks).Execution)
    (command : (application setup deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support)
    (facts : SettledFacts execution)
    (clean : CountClean deadlines leaks execution)
    (player : Player) (input : setup.programOrderGraph.InputId) :
    next.application.candidates.lookup (player, .initial input) =
      execution.application.candidates.lookup (player, .initial input) := by
  apply environment_lookup_of_freeze deadlines leaks execution next command reached
  intro message present event handle packet _handleOwner
  have input' := facts.carried.pending message present
  have correct := ((countPermits_eq_true_iff _ _).mp (clean.2 message input')).2.1
  unfold CountPacketCorrect at correct
  rw [packet] at correct
  obtain ⟨_, _, _, ⟨serial, prepared⟩, _⟩ := correct
  apply CommitmentCandidates.lookup_freeze_other
  intro same
  rw [← same] at prepared
  cases prepared

/-- **Initial handles carry their inputs** along every history of the one-packet
game. -/
theorem initialCandidates_of_trace {state}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace state) :
    ∀ control : (application setup deadlines leaks).Control, state = some control →
      InitialCandidates setup control.execution.application := by
  induction trace with
  | start => intro _ initialized; cases initialized
  | @extend before after prior joint legal realized ih =>
      intro control initialized
      subst initialized
      cases before with
      | none =>
          change some control ∈ ((application setup deadlines leaks).transition
            (initialDistribution setup)
            horizon builder none joint).support at realized
          rw [ReactiveApplication.transition, PMF.support_map] at realized
          obtain ⟨drawn, drawnMember, drawnEq⟩ := realized
          cases Option.some.inj drawnEq
          have drawnSupport : drawn ∈ (initialDistribution setup).support := drawnMember
          rw [initialDistribution, ledgerInitialDistribution, PMF.support_map] at drawnSupport
          obtain ⟨initial, _, rfl⟩ := drawnSupport
          intro player input
          exact State.initial_candidate _ player (.initial input)
      | some current =>
          have previous := ih current rfl
          have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace
            (initialDistribution setup) horizon builder prior
          have path := reactive_protocol_graph_steps deadlines leaks (initialDistribution setup)
            horizon builder current control joint realized
          have sameInputs := EventGraph.Config.Step.path_inputs_eq path
          intro player input
          rw [sameInputs, ← previous player input]
          rcases onePacket_transition_cases (deadlines := deadlines) legal realized with
            ⟨who, action, member, nextEq⟩ | ⟨command, moved⟩ | same
          · rw [nextEq]
            exact respond_lookup_initial (deadlines := deadlines) current.execution who action
              member player input
          · exact environment_lookup_initial (deadlines := deadlines) current.execution _ command
              moved
              (settledFacts_history ((toProgramOrderGraph_barrierOrdered
                setup.program).revealRelaxedOrdered.actorSerial) (initialDistribution setup) horizon
                  builder rawTrace)
              ((bounds.onePacketMenu_countClean deadlines leaks builder).history
                (initialDistribution setup) horizon
                (fun state _ => countClean_initial deadlines leaks state) prior)
              player input
          · rw [same]

end Initial

section Grows

omit [Fintype Player] in
/-- Every transition of the supplied ledger grows the application state. -/
theorem stateGrows_transition {current next : (application setup deadlines leaks).Control}
    {joint : Player → Option (application setup deadlines leaks).Action}
    (reached : some next ∈ ((application setup deadlines leaks).transition
      (initialDistribution setup) horizon
      builder (some current) joint).support) :
    StateGrows setup current.execution.application next.execution.application := by
  refine ⟨(keepsStore_step deadlines leaks).transition (initialDistribution setup) horizon builder
      current next joint reached,
    (keepsFixedCandidates_step deadlines leaks).transition (initialDistribution setup) horizon
      builder current next joint reached, ?_⟩
  exact EventGraph.Config.Step.path_history_prefix
    (reactive_protocol_graph_steps deadlines leaks (initialDistribution setup) horizon builder
      current next joint reached)

omit [Fintype Player] in
/-- A recorded response stays recorded as the state grows. -/
theorem RecordedResponse.grow {who : Player} {before after : Ledger.State
  setup.programOrderGraph}
    {known : List (Message Player (EnvelopeContent setup.programOrderGraph))}
    {entry : (application setup deadlines leaks).PlayerEntry}
    (recorded : RecordedResponse (deadlines := deadlines) who before known entry)
    (keeps : KeepsFixedCandidates before after) : RecordedResponse (deadlines := deadlines) who
      after known entry := by
  rcases entry with ⟨view, ⟨transmission⟩, emitted⟩
  cases transmission with
  | none => exact recorded
  | some submission =>
      rcases submission with ⟨⟨packet, opening⟩, request⟩
      obtain ⟨message, sent, call, evidence, prepared⟩ := recorded
      refine ⟨message, sent, call, evidence, ?_⟩
      cases packet with
      | commitment event handle =>
          obtain ⟨serial, handleEq, meaning⟩ := prepared
          refine ⟨serial, handleEq, ?_⟩
          change before.candidates.lookup handle = _ at meaning
          rw [keeps handle (by rw [meaning]; cases opening <;> simp), meaning]
      | opening | malformed => exact prepared

end Grows

section Record

/-- Along every history, a player's prepared handles are fresh exactly when
unnamed by its own packets. -/
theorem freshExact_of_trace {control : (application setup deadlines leaks).Control}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some control))
    (player : Player) (serial : Nat) :
    control.execution.application.candidates.lookup (player, .prepared serial) = .fresh ↔
      ¬ NamedSlot player ((application setup deadlines leaks).outputs (control.execution.logs
        player))
        serial := by
  have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup)
    horizon builder trace
  have recalled := countRecall_history deadlines leaks rawTrace
  rw [preparedFresh_history (deadlines := deadlines) horizon builder rawTrace player serial]
  apply not_congr
  rw [← recalled.1 player]
  constructor
  · rintro ⟨message, member, sender, event, call⟩
    exact ⟨message, List.mem_filter.mpr ⟨member, by simpa using sender⟩, event, call⟩
  · rintro ⟨message, member, event, call⟩
    obtain ⟨present, sender⟩ := List.mem_filter.mp member
    exact ⟨message, present, by simpa using sender, event, call⟩

/-- **A response is recorded.** The entry a one-packet response appends to the
responder's recall is recorded at the state after the response. -/
theorem recordedResponse_respond {control : (application setup deadlines leaks).Control}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some control))
    (who : Player) (action : (application setup deadlines leaks).Action)
    (member : action ∈ bounds.onePacketActions deadlines leaks who
      (control.execution.logs who) (control.execution.observe (application setup deadlines leaks)
        who)) :
    RecordedResponse (deadlines := deadlines) who (control.execution.respond (application setup
      deadlines leaks) who
        action).application
      (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who))
      ⟨control.execution.observe (application setup deadlines leaks) who, action,
        action.transmission.map fun material =>
          ⟨(who, control.execution.network.nextSerial who), (application setup deadlines
            leaks).packet
            ((application setup deadlines leaks).submit control.execution.application who material)
              who
              (control.execution.network.known who) material⟩⟩ := by
  have rawTrace := (bounds.onePacketMenu deadlines leaks).toRawTrace (initialDistribution setup)
    horizon builder trace
  have recalled := countRecall_history deadlines leaks rawTrace
  obtain ⟨effective, _⟩ := (bounds.mem_onePacketActions deadlines leaks who _ _
    action).mp member
  have normal := (reactiveNormalization deadlines leaks).menu_normal
    (bounds.rawMenu deadlines leaks) who _ _ action effective
  rcases action with ⟨transmission⟩
  cases transmission with
  | none => rfl
  | some material =>
      have materialNormal : material.normalizeReactive who
          (control.execution.observe (application setup deadlines leaks) who).application
          (ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
            (control.execution.observe (application setup deadlines leaks) who)) = material :=
        Option.some.inj (congrArg ReactiveApplication.Action.transmission normal)
      have known : control.execution.network.known who =
          ReactiveApplication.ResponseMenu.knownPackets (control.execution.logs who)
            (control.execution.observe (application setup deadlines leaks) who) :=
        (application setup deadlines leaks).known_from_recall control.execution who recalled.1
      have candidates : (fun slot => ((application setup deadlines leaks).submit
          control.execution.application who material).candidates.lookup (who, slot)) =
          material.prepared.candidateAfter who
            (fun slot => control.execution.application.candidates.lookup (who, slot)) :=
        funext (material.prepared.candidateAfter_eq who control.execution.application)
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · have evidence := congrArg Submission.certificate materialNormal
        change CertificateRequest.canonical _ (material.certificate.resolve who
          (material.prepared.candidateAfter who
            (fun slot => control.execution.application.candidates.lookup (who, slot))) _) =
          material.certificate at evidence
        change material.certificate = CertificateRequest.canonical _
          (material.emit ((application setup deadlines leaks).submit
            control.execution.application who
            material) who (control.execution.network.known who)).certificate
        rw [Submission.emit_eq_resolve, candidates, known]
        exact evidence.symm
      · have call := congrArg Submission.prepared materialNormal
        change material.prepared.normalizeReactive who _ = material.prepared at call
        have openingEq := congrArg PreparedPacket.opening call
        change PreparationRecorded who ((application setup deadlines leaks).submit
          control.execution.application who material) material.prepared
        cases packet : material.prepared.packet with
        | commitment event handle =>
            obtain ⟨serial, rfl⟩ := onePacket_commitment_handle (deadlines := deadlines) member rfl
              packet
            have fresh := (onePacket_commitment_fresh (deadlines := deadlines) trace who _ member
              material rfl packet).1
            unfold PreparationRecorded
            rw [packet]
            refine ⟨serial, rfl, ?_⟩
            have after := material.prepared.candidateAfter_eq who control.execution.application
              (.prepared serial)
            change (submitStep (material.prepared.register control.execution.application who) who
              material.prepared.packet).candidates.lookup (who, .prepared serial) = _
            rw [after]
            unfold PreparedPacket.candidateAfter
            rw [packet]
            simp only [true_and, ↓reduceIte, fresh]
            cases material.prepared.opening <;> rfl
        | opening event handle raw =>
            unfold PreparationRecorded
            rw [packet]
            rw [← openingEq]
            simp only [PreparedPacket.normalizeReactive, packet, openingEffective, ↓reduceIte]
        | malformed raw =>
            unfold PreparationRecorded
            rw [packet]
            rw [← openingEq]
            simp only [PreparedPacket.normalizeReactive, packet, openingEffective, ↓reduceIte]

/-- **The current state is the last of the earlier ones.** -/
theorem OwnerEarlier.now {control : (application setup deadlines leaks).Control}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace (some control))
    (who : Player) :
    OwnerEarlier who ((application setup deadlines leaks).outputs (control.execution.logs who))
      control.execution.application control.execution.application :=
  ⟨.refl _, freshExact_of_trace trace who, initialCandidates_of_trace trace control rfl⟩

variable (setup deadlines leaks) in
/-- **An entry of a player's recall is recorded** at the current state: the player saw an
earlier state, by which it had sent the packets of the entries before, and its response is
recorded. -/
def RecalledAt (player : Player) (past : List (application setup deadlines leaks).PlayerEntry)
    (entry : (application setup deadlines leaks).PlayerEntry)
    (current : Ledger.State setup.programOrderGraph) : Prop :=
  ∃ before : Ledger.State setup.programOrderGraph,
    entry.beforeView.application = before.playerView player ∧
    OwnerEarlier player ((application setup deadlines leaks).outputs past) before current ∧
    RecordedResponse (deadlines := deadlines) player current
      (ReactiveApplication.ResponseMenu.knownPackets past entry.beforeView) entry

omit [Fintype Player] in
theorem RecalledAt.grow {player : Player}
    {past : List (application setup deadlines leaks).PlayerEntry}
    {entry : (application setup deadlines leaks).PlayerEntry}
    {current next : Ledger.State setup.programOrderGraph}
    (recalled : RecalledAt setup deadlines leaks player past entry current)
    (grows : StateGrows setup current next) :
    RecalledAt setup deadlines leaks player past entry next := by
  obtain ⟨before, view, earlier, recorded⟩ := recalled
  exact ⟨before, view, ⟨earlier.grows.trans grows, earlier.fresh, earlier.initial⟩,
    recorded.grow grows.2.1⟩

omit [DecidableEq Player] [Fintype Player] [IExpr.ResultTypes L] in
private theorem forall_take_append {α : Type} {property : List α → α → Prop} {list : List α}
    {last : α} (old : ∀ k (inside : k < list.length), property (list.take k) list[k])
    (new : property list last) :
    ∀ k (inside : k < (list ++ [last]).length),
      property ((list ++ [last]).take k) (list ++ [last])[k] := by
  intro k inside
  by_cases lower : k < list.length
  · rw [List.getElem_append_left lower, List.take_append_of_le_length lower.le]
    exact old k lower
  · have equal : k = list.length := by
      simp only [List.length_append, List.length_singleton] at inside
      omega
    subst equal
    rw [List.getElem_append_right (Nat.le_refl _), List.take_left' rfl]
    simpa using new

/-- **Every recall entry is recorded** along every history of the one-packet
game. -/
theorem recallRecord_of_trace {state}
    (trace : (onePacketProtocol setup deadlines leaks bounds horizon builder).Trace state) :
    ∀ control : (application setup deadlines leaks).Control, state = some control →
      ∀ player k (inside : k < (control.execution.logs player).length),
        RecalledAt setup deadlines leaks player ((control.execution.logs player).take k)
          (control.execution.logs player)[k] control.execution.application := by
  induction trace with
  | start => intro _ initialized; cases initialized
  | @extend before after prior joint legal realized ih =>
      intro control initialized
      subst initialized
      cases before with
      | none =>
          change some control ∈ ((application setup deadlines leaks).transition
            (initialDistribution setup)
            horizon builder none joint).support at realized
          rw [ReactiveApplication.transition, PMF.support_map] at realized
          obtain ⟨drawn, _, drawnEq⟩ := realized
          cases Option.some.inj drawnEq
          intro player k inside
          exact absurd inside (Nat.not_lt_zero _)
      | some current =>
          have previous := ih current rfl
          have grows := stateGrows_transition (deadlines := deadlines) (horizon := horizon) realized
          have kept : ∀ player k (inside : k < (current.execution.logs player).length),
              RecalledAt setup deadlines leaks player ((current.execution.logs player).take k)
                (current.execution.logs player)[k] control.execution.application :=
            fun player k inside => (previous player k inside).grow grows
          rcases onePacket_transition_cases (deadlines := deadlines) legal realized with
            ⟨who, action, member, nextEq⟩ | ⟨command, moved⟩ | same
          · intro player
            have recallEq := respond_recall deadlines leaks current.execution who player
              action
            rw [← nextEq] at recallEq
            rw [recallEq]
            split
            · rename_i same
              subst same
              apply forall_take_append (property := fun past entry =>
                RecalledAt setup deadlines leaks player past entry control.execution.application)
                (kept player)
              refine ⟨current.execution.application, rfl,
                { OwnerEarlier.now prior player with grows }, ?_⟩
              rw [nextEq]
              exact recordedResponse_respond (deadlines := deadlines) prior player action member
            · exact kept player
          · intro player
            rw [(application setup deadlines leaks).environmentStep_recall _ _ command moved]
            exact kept player
          · intro player
            rw [same]
            exact previous player

end Record

end Vegas
