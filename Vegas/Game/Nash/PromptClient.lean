module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Client
public import Vegas.Game.Ledger.CanonicalSlots
public import Vegas.Game.OnePacket.Delivery.Fidelity
public import Vegas.Game.OnePacket.History.OwnSubmissions
public import Vegas.Ledger.Client.TurnActionDistribution

@[expose] public section

/-! # The compiled client gives up after a missed chance

The compiler sends each choice of the program at the player's first turn for the event
(`Vegas.compiledClient`). In the one-packet game this is a client of the source strategy
(`GameTheory.Protocol.InformationModel.Delivery.client`): wherever the rules of a client apply, it
sends what the client says, if the client never sends after a missed chance
(`Vegas.compiledClient_eq_client`, `Vegas.restrict_compiledClient_eq_client`).

This is an equation at every input to which the rules apply, reached or not. So it does not matter
who has deviated to bring the input about, and it also holds after the player itself has omitted an
action or missed a chance. Players may omit actions or not. At the other inputs the compiled client
goes on with the program as if nothing had happened. That is one filling.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

section Turn

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

/-- The compiled client is silent if no event waits for a packet of the player. -/
theorem compiledClient_of_no_pending (profile : BehavioralProfile setup.program)
    (bound : setup.programOrderGraph.EventId → Nat) (turns : Nat) {who : Player}
    {past : List (application setup deadlines leaks).PlayerEntry}
    {view : (application setup deadlines leaks).PlayerView}
    (idle : pendingEvent setup deadlines leaks who (some (past, view)) = none) :
    compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound turns
      firstTurnTiming profile who past view = PMF.pure ⟨none⟩ := by
  change turnPolicy deadlines leaks bound turns firstTurnTiming
    (compileEventProfile setup.program profile) who past view = _
  cases own : view.application.publicView.ownTurn? who with
  | none => simp only [turnPolicy, own]; rfl
  | some event =>
      have owned := (view.application.publicView.ownTurn?_spec who event own).2
      by_cases first : turnIndex deadlines leaks who event past view = some 0
      · have sent : eventRecorded deadlines leaks past event = true := by
          by_contra unsent
          cases idle.symm.trans (pendingEvent_of_spec own (Bool.not_eq_true _ ▸ unsent))
        rw [turnPolicy_first owned first, referenceTurn, ite_eq_left sent]
        rfl
      · exact turnPolicy_later owned own first

/-- The compiled graph law at a ready owner event decodes to the owner's
source response law at the actual source prefix. -/
theorem actionDistribution_map_decode_of_prefix
    (profile : BehavioralProfile setup.program) {rank : Nat}
    {config : setup.programOrderGraph.Config} (ordered : config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank config = some point)
    (event : setup.programOrderGraph.EventId) (ready : config.cut.Ready event)
    (who : Player) (owned : setup.programOrderGraph.actor? event = some who)
    (active : who ∉ config.disqualified) :
    (EventGraph.actionDistribution (compileEventProfile setup.program profile) config event).map
        (decodeEventAction setup.program event) =
      (profile who).protocolAction setup.program
        (ProtocolState.observe who setup.program point) := by
  have readyPrefix : config.cut.IsPrefix event.val :=
    ⟨event.isLt.le, fun _ => config.cut.mem_completed_iff_lt_of_ready ready⟩
  have atRank : event.val = rank := readyPrefix.unique ordered
  change decodeSourcePrefix? setup.program _ _ _ _ rank config.store
    (decodeHistory setup.program config.history) config.disqualifications = some point at decoded
  have read := decodeViewPrefix?_eq_observe who rank setup.program _ _ _ _
    config.store (decodeHistory setup.program config.history) config.disqualifications point decoded
  rw [← decodeViewPrefix?_playerStore (graph := setup.programOrderGraph)] at read
  have law := compilePolicyTable_map_decodeEventAction who setup.program _ _ (profile who)
    event (setup.programOrderGraph.playerStore who config.store) config.disqualifications
    (decodeHistory setup.program config.history who) _
    ((eventOwner?_eq_actor setup.program event).trans owned) active (atRank.symm ▸ read)
  rw [EventGraph.actionDistribution_of_actor _ _ owned, dite_eq_right active]
  exact law

/-- **At a first turn the compiled client sends the canonical packet** for the choice of the
source policy at the player's view of the program. -/
theorem compiledClient_of_first (profile : BehavioralProfile setup.program)
    (bound : setup.programOrderGraph.EventId → Nat) (turns : Nat)
    (current : (application setup deadlines leaks).Execution) {who : Player}
    {event : setup.programOrderGraph.EventId} {point : ProtocolState setup.program}
    (decoded : decodedPoint setup current.application.config = some point)
    (active : who ∉ current.application.config.disqualified)
    (first : turnIndex deadlines leaks who event (current.logs who)
      (current.observe (application setup deadlines leaks) who) = some 0)
    (fresh : eventRecorded deadlines leaks (current.logs who) event = false)
    (fits : current.application.publicView.InclusionFitsDeadline deadlines bound event) :
    compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound turns
        firstTurnTiming profile who (current.logs who)
          (current.observe (application setup deadlines leaks) who) =
      ((profile who).protocolAction setup.program
        (ProtocolState.observe who setup.program point)).map
          (choiceResponse setup deadlines leaks who (current.logs who)
            (current.observe (application setup deadlines leaks) who) event) := by
  obtain ⟨rank, ordered, read⟩ := decodedPoint_isPrefix decoded
  obtain ⟨ready, owned⟩ := PublicView.ownTurn?_spec _ who event (turnIndex_eq_zero_iff.mp first).1
  rw [← actionDistribution_map_decode_of_prefix profile ordered point read event
    ((current.application.publicView_eventReady event).mp ready) who owned active, PMF.map_comp]
  refine (turnPolicy_first_actionDistribution deadlines leaks
    (compileEventProfile setup.program profile) bound turns who current event first owned fresh
      fits).trans (map_congr_on_support _ fun action _ => ?_)
  cases read : decodeEventAction setup.program event action with
  | none =>
      have owner := decodeEventAction_owner setup.program event action
      rw [read, Option.map_none, eventOwner?_eq_actor, owned] at owner
      cases owner
  | some sourceAction =>
      simp only [Function.comp_def, choiceResponse, read, Option.bind_some,
        encodeEventAction?_decodeEventAction_eq_some setup.program event action sourceAction read]

end Turn

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

local notation "N" => onePacketInformation setup deadlines leaks bounds horizon builder
local notation "D" => delivery O deadlines leaks bounds horizon builder

/-- At a turn, the canonical packet of a choice is what a client sends for it at a first chance. -/
private theorem AtTurn.choiceResponse_eq_or_silent {h : (onePacketProtocol setup deadlines leaks
      bounds horizon builder).History} {control : (application setup deadlines leaks).Control}
    {x : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
    {who : Player} {event : setup.programOrderGraph.EventId}
    (turn : AtTurn O h control x point who event) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount)
    (choice : (setup.offeredModel omits).Choice who (projectView setup deadlines leaks who
      (some (control.execution.logs who, control.execution.observe
        (application setup deadlines leaks) who)))) [Decidable ((D).omission who _ = some choice)] :
    choiceResponse setup deadlines leaks who (control.execution.logs who)
        (control.execution.observe (application setup deadlines leaks) who) event choice.1 =
      (if (D).omission who _ = some choice then (D).silence who (some (control.execution.logs who,
          control.execution.observe (application setup deadlines leaks) who))
        else (D).play who _ .send choice).1.getD ⟨none⟩ := by
  split_ifs with omitted
  · obtain ⟨action, chosen, fails⟩ := (O.omission_iff (x := x) (by
      rw [turn.state]
      exact turn.acts) ((setup.offered_info who x.trace).trans turn.view_eq.symm) choice).mp
        omitted
    rw [chosen, AtTurn.choiceResponse_of_omits turn.owned fails, AtTurn.silence_eq]
    rfl
  · obtain ⟨member, -⟩ := turn.carries covers
      (show choice.1 ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state) from
        turn.view_eq ▸ choice.2)
      (turn.sends_of_ne (bounds := bounds) omitted)
      (turn.slot_lt capacity (TurnAct.send.number_within _))
    rw [turn.choiceResponse_eq (bounds := bounds)]
    exact (congrArg (fun sent : Option (application setup deadlines leaks).Action =>
      sent.getD ⟨none⟩) (AtTurn.play_eq (O := O) (horizon := horizon) (builder := builder) .send
        choice member)).symm

variable (covers : bounds.CoversOutputValues)
  (capacity : ∀ who, bindingEventCount setup.programOrderGraph who < bounds.candidateCount)
  {delay bound : setup.programOrderGraph.EventId → Nat}
  (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
  (meets : MeetsDeadlines deadlines delay bound)
  (admission : AdmissionRules setup.program)
  {strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who}
  {source : Profile (setup.disqualificationModel admission).behavioralSignature}
  (agrees : (setup.offeredRestriction omits admission).ExtendsProfile strategy source)
  (turns : Nat) {who : Player}
  {past : List (application setup deadlines leaks).PlayerEntry}
  {view : (application setup deadlines leaks).PlayerView}
include covers capacity reaction meets agrees

/-- **The compiled client sends what the client says that gives up after a missed chance**, at every
input to which the rules of a client apply. -/
theorem compiledClient_eq_client (laws : (D).Laws)
    {unplanned : (who : Player) → (N).BehavioralPolicy who}
    (asked : (D).Asked who (some (past, view))) :
    compiledClient setup setup.programOrderDependencies deadlines.duration leaks bound turns
        firstTurnTiming (normalizeAttemptProfile setup.program
          (setup.decodeBehavioralProfile admission source)) who past view =
      ((D).client strategy (D).giveUp unplanned who (some (past, view))).map
        fun choice => choice.1.getD ⟨none⟩ := by
  obtain ⟨h, x, d, placed, running, active, same⟩ := id asked
  rcases place_cases placed with ⟨before, _, _⟩ | ⟨control, _, point, stands, rfl⟩
  · rw [before] at active
    cases active
  have acting := stands.active_iff.mp active
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans (stands.info acting)))
  have quiet : (PMF.pure ((D).silence who _)).map
      (fun choice : (N).Choice who (some (control.execution.logs who, control.execution.observe
        (application setup deadlines leaks) who)) => choice.1.getD ⟨none⟩) = PMF.pure ⟨none⟩ := by
    rw [PMF.pure_map, AtTurn.silence_eq]
    rfl
  cases pending : pendingEvent setup deadlines leaks who (some (control.execution.logs who,
      control.execution.observe (application setup deadlines leaks) who)) with
  | none =>
      have idle : (deliveryRecord setup deadlines leaks (some control)).turn = none := by
        by_contra turn
        obtain ⟨other, turn⟩ := Option.ne_none_iff_exists'.mp turn
        obtain ⟨control', _, event, atTurn, -⟩ := atTurn_of_turn placed turn
        obtain rfl := Option.some.inj (stands.current.symm.trans atTurn.current)
        obtain rfl := Option.some.inj (acting.symm.trans atTurn.acting)
        cases pending.symm.trans atTurn.pendingEvent_eq
      rw [compiledClient_of_no_pending _ bound turns pending, Delivery.client_of_asked asked,
        Delivery.carry_of_not_own (same ▸ laws.not_own placed idle), quiet]
  | some event =>
      have turn : AtTurn O h control x point who event := stands.atTurn_of_pending
        ((congrArg (pendingEvent setup deadlines leaks who) (stands.info acting)).trans pending)
      have acts : (D).Acting who h x (deliveryRecord setup deadlines leaks (some control)) :=
        ⟨turn.placed, turn.turn_eq⟩
      have own := acts.own
      rw [same] at own
      by_cases again : (turnKey setup deadlines leaks who (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who)).Again
      · obtain ⟨entry, recalled, activated⟩ := turn.again_iff.mp again
        rw [Delivery.client_giveUp_of_later asked
          ((congrArg (D).prompt turn.key_eq).trans (turn.prompt_of_again again)), quiet]
        exact turnPolicy_later turn.owned turn.own fun first =>
          (turnIndex_eq_zero_iff.mp first).2 entry recalled activated
      · have never : ∀ entry ∈ control.execution.logs who,
            ¬ ActivatedAt setup deadlines leaks who event entry := fun entry recalled activated =>
          again (turn.again_iff.mpr ⟨entry, recalled, activated⟩)
        have prompt := turn.prompt_of_first (bounds := bounds) (O := O) again
        have start : (D).before ((D).keyOf (deliveryRecord setup deadlines leaks
            (some control))) = [] := (laws.before_eq acts).trans (laws.first acts prompt)
        rw [Delivery.client_of_first asked own ((congrArg (D).prompt turn.key_eq).trans prompt)
          ((congrArg (D).before turn.key_eq).trans start), PMF.map_comp]
        have active := turn.active turn.ready turn.owned
        refine (compiledClient_of_first _ bound turns control.execution turn.decoded active
          (turnIndex_eq_zero_iff.mpr ⟨turn.own, never⟩) turn.unrecorded
          (firstActivation_inclusionFits setup deadlines leaks bounds horizon builder delay bound
            reaction meets turn.trace (congrArg (fun actor => some
              (⟨control.remaining, actor, control.execution⟩ : (application setup deadlines
                leaks).Control)) acting) event turn.own never)).trans ?_
        have plays : (source who (setup.protocolObserve who (some point))).map Subtype.val =
            (strategy who (projectView setup deadlines leaks who (some (control.execution.logs who,
              control.execution.observe (application setup deadlines leaks) who)))).map
                Subtype.val := by
          obtain ⟨site, seen, -⟩ := turn.exists_programTurn (bounds := bounds)
          have view := (seen.trans (setup.offered_info who _)).trans turn.view_eq.symm
          rw [← view, ← turn.state, ← setup.offered_info who, ← seen]
          exact (congrArg (PMF.map Subtype.val) (agrees who site)).trans (PMF.map_comp _ _ _)
        rw [setup.protocolAction_normalizeAttemptProfile admission source
          (decodedPoint_staticAt turn.decoded) (turn.sound who fun gone =>
            active ((mem_disqualified_of_decoded turn.decoded).mp gone)), plays, PMF.map_comp]
        classical
        exact congrArg (PMF.map · _) (funext fun choice =>
          turn.choiceResponse_eq_or_silent covers capacity choice)

omit reaction meets agrees in
/-- **The one-packet game admits the compiled client**, also after a mistake of its own. -/
theorem onePacketMenu_admits_compiledClient (profile : BehavioralProfile setup.program)
    (who : Player) : (bounds.onePacketMenu deadlines leaks).Admissible (initialDistribution setup)
      horizon builder who (compiledClient setup setup.programOrderDependencies deadlines.duration
        leaks bound turns firstTurnTiming profile who) := by
  intro control trace _ response supported
  cases sent : response.transmission with
  | none =>
      cases response
      cases sent
      exact bounds.silence_onePacket _ _ who _ _
  | some material =>
      obtain ⟨event, choice, turn, unsent, _, rfl⟩ := compiledClient_submission supported sent
      exact onePacket_canonical_offered covers capacity trace who event turn unsent choice

omit [Fintype Player] covers capacity reaction meets agrees in
/-- A choice at an own turn is a response. -/
private theorem choice_eq_some [Fintype Player]
    (choice : (N).Choice who (some (past, view))) : some (choice.1.getD ⟨none⟩) = choice.1 := by
  obtain ⟨_, action, member, rfl⟩ := choice
  rfl

/-- **As a strategy of the one-packet game the compiled client is a client** that gives up after a
missed chance. -/
theorem restrict_compiledClient_eq_client (laws : (D).Laws) :
    let players := fun who => (bounds.onePacketMenu deadlines leaks).restrictPolicy
      (initialDistribution setup) horizon builder who (compiledClient setup
        setup.programOrderDependencies deadlines.duration leaks bound turns firstTurnTiming
        (normalizeAttemptProfile setup.program (setup.decodeBehavioralProfile admission source))
        who)
    players = (D).client strategy (D).giveUp players := by
  intro players
  refine Delivery.plays_iff_client.mp fun who info asked => ?_
  obtain ⟨h, x, d, placed, running, active, rfl⟩ := id asked
  rcases place_cases placed with ⟨before, _, _⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at active
    cases active
  have acting := stands.active_iff.mp active
  rw [stands.info acting] at asked ⊢
  rw [← Delivery.client_of_asked (unplanned := players) asked]
  apply pmf_map_injective Subtype.val_injective
  refine ((bounds.onePacketMenu deadlines leaks).restrictPolicy_map_val _ _ _ who _ _ _
    (onePacketMenu_admits_compiledClient covers capacity turns _ who control stands.trace
      acting)).trans ?_
  refine (congrArg (PMF.map some) (compiledClient_eq_client (unplanned := players) covers capacity
    reaction meets admission agrees turns laws asked)).trans ((PMF.map_comp _ _ _).trans ?_)
  exact congrArg (PMF.map · _) (funext fun choice => choice_eq_some choice)

end Vegas
