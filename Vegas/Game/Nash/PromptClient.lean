module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Client
public import Vegas.Game.Nash.ReferenceResponse

@[expose] public section

/-! # The first-turn policy is a client that gives up after a missed chance

The Nash theorems are about the policy that decides at its first turn for an event
(`Vegas.compiledTurnPolicy`). In the one-packet game it is a client of the source strategy
(`GameTheory.Protocol.InformationModel.Delivery.client`): wherever the rules of a client apply, it
sends what the client says, if the client never sends after a missed chance
(`Vegas.compiledTurnPolicy_eq_client`).

This is an equation at every input to which the rules apply, reached or not. So it does not matter
who has deviated to bring the input about, and it also holds after the player itself has omitted an
action or missed a chance. Players may omit actions or not. At the other inputs the client does
whatever fills its hole, and nothing is claimed.

`Vegas.compiledClient` has one more clause: it is silent for good after the player has done
something that its strategy excludes. Until then it sends the same
(`Vegas.compiledClient_eq_client`). Runs do not show the difference, also if another player
deviates (`Vegas.compiledClient_deviation_roundsFrom`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

section Silence

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- The first-turn policy is silent if no event waits for a packet of the player. -/
theorem compiledTurnPolicy_of_no_pending (profile : BehavioralProfile setup.program)
    (bound : setup.informationGraph.EventId → Nat) (turns : Nat) {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (idle : pendingEvent setup timeouts leaks who (some (past, view)) = none) :
    compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
      firstTurnTiming profile who past view = PMF.pure ⟨none⟩ := by
  change turnPolicy timeouts leaks bound turns firstTurnTiming
    (compileEventProfile setup.program profile) who past view = _
  cases own : view.application.publicView.ownTurn? who with
  | none => simp only [turnPolicy, own]; rfl
  | some event =>
      have owned := (view.application.publicView.ownTurn?_spec who event own).2
      by_cases first : turnIndex timeouts leaks who event past view = some 0
      · have sent : eventRecorded timeouts leaks past event = true := by
          by_contra unsent
          cases idle.symm.trans (pendingEvent_of_spec own (Bool.not_eq_true _ ▸ unsent))
        rw [turnPolicy_first owned first, referenceOpportunity, ite_eq_left sent]
        rfl
      · exact turnPolicy_later owned own first

end Silence

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {builder : (application setup timeouts leaks).Builder}

local notation "N" => onePacketInformation setup timeouts leaks bounds horizon builder
local notation "D" => delivery O timeouts leaks bounds horizon builder

/-- At a turn, the canonical packet of a choice is what a client sends for it at a first chance. -/
private theorem AtTurn.choiceResponse_eq_or_silent {h : (onePacketProtocol setup timeouts leaks
      bounds horizon builder).History} {control : (application setup timeouts leaks).Control}
    {x : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
    {who : Player} {event : setup.informationGraph.EventId}
    (turn : AtTurn O h control x point who event) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (choice : (setup.offeredModel omits).Choice who (projectView setup timeouts leaks who
      (some (control.execution.logs who, control.execution.observe
        (application setup timeouts leaks) who)))) [Decidable ((D).omission who _ = some choice)] :
    choiceResponse setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) event choice.1 =
      (if (D).omission who _ = some choice then (D).silence who (some (control.execution.logs who,
          control.execution.observe (application setup timeouts leaks) who))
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
    exact (congrArg (fun sent : Option (application setup timeouts leaks).Action =>
      sent.getD ⟨none⟩) (AtTurn.play_eq (O := O) (horizon := horizon) (builder := builder) .send
        choice member)).symm

variable (covers : bounds.CoversOutputValues)
  (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
  {delay bound : setup.informationGraph.EventId → Nat}
  (opportunity : Opportunity timeouts leaks (initialDistribution setup) horizon builder delay)
  (meets : MeetsDeadlines timeouts delay bound)
  (admission : CommitmentInterface setup.program)
  {strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who}
  {source : Profile (setup.informationModel admission).behavioralSignature}
  (agrees : (setup.offeredRestriction omits admission).ExtendsProfile strategy source)
  (turns : Nat) {who : Player}
  {past : List (application setup timeouts leaks).PlayerEntry}
  {view : (application setup timeouts leaks).PlayerView}
include covers capacity opportunity meets agrees

/-- **The first-turn policy sends what the client says that gives up after a missed chance**, at
every input to which the rules of a client apply. -/
theorem compiledTurnPolicy_eq_client (laws : (D).Laws)
    {unplanned : (who : Player) → (N).BehavioralPolicy who}
    (asked : (D).Asked who (some (past, view))) :
    compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming (normalizeDisclosureProfile setup.program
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
        (application setup timeouts leaks) who)) => choice.1.getD ⟨none⟩) = PMF.pure ⟨none⟩ := by
    rw [PMF.pure_map, AtTurn.silence_eq]
    rfl
  cases pending : pendingEvent setup timeouts leaks who (some (control.execution.logs who,
      control.execution.observe (application setup timeouts leaks) who)) with
  | none =>
      have idle : (deliveryRecord setup timeouts leaks (some control)).turn = none := by
        by_contra turn
        obtain ⟨other, turn⟩ := Option.ne_none_iff_exists'.mp turn
        obtain ⟨control', _, event, atTurn, -⟩ := atTurn_of_turn placed turn
        obtain rfl := Option.some.inj (stands.current.symm.trans atTurn.current)
        obtain rfl := Option.some.inj (acting.symm.trans atTurn.acting)
        cases pending.symm.trans atTurn.pendingEvent_eq
      rw [compiledTurnPolicy_of_no_pending _ bound turns pending, Delivery.client_of_asked asked,
        Delivery.carry_of_not_own (same ▸ laws.not_own placed idle), quiet]
  | some event =>
      have turn : AtTurn O h control x point who event := stands.atTurn_of_pending
        ((congrArg (pendingEvent setup timeouts leaks who) (stands.info acting)).trans pending)
      have acts : (D).Acting who h x (deliveryRecord setup timeouts leaks (some control)) :=
        ⟨turn.placed, turn.turn_eq⟩
      have own := acts.own
      rw [same] at own
      by_cases again : (turnKey setup timeouts leaks who (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who)).Again
      · obtain ⟨entry, recalled, activated⟩ := turn.again_iff.mp again
        rw [Delivery.client_giveUp_of_later asked
          ((congrArg (D).prompt turn.key_eq).trans (turn.prompt_of_again again)), quiet]
        exact turnPolicy_later turn.owned turn.own fun first =>
          (turnIndex_eq_zero_iff.mp first).2 entry recalled activated
      · have never : ∀ entry ∈ control.execution.logs who,
            ¬ ActivatedAt setup timeouts leaks who event entry := fun entry recalled activated =>
          again (turn.again_iff.mpr ⟨entry, recalled, activated⟩)
        have prompt := turn.prompt_of_first (bounds := bounds) (O := O) again
        have start : (D).before ((D).keyOf (deliveryRecord setup timeouts leaks
            (some control))) = [] := (laws.before_eq acts).trans (laws.first acts prompt)
        rw [Delivery.client_of_first asked own ((congrArg (D).prompt turn.key_eq).trans prompt)
          ((congrArg (D).before turn.key_eq).trans start), PMF.map_comp]
        have active := turn.active turn.ready turn.owned
        refine (compiledTurnPolicy_of_first _ bound turns control.execution turn.decoded active
          (turnIndex_eq_zero_iff.mpr ⟨turn.own, never⟩) turn.unrecorded
          (firstActivation_inclusionFits setup timeouts leaks bounds horizon builder delay bound
            opportunity meets turn.trace (congrArg (fun actor => some
              (⟨control.remaining, actor, control.execution⟩ : (application setup timeouts
                leaks).Control)) acting) event turn.own never)).trans ?_
        have plays : (source who (setup.protocolObserve who (some point))).map Subtype.val =
            (strategy who (projectView setup timeouts leaks who (some (control.execution.logs who,
              control.execution.observe (application setup timeouts leaks) who)))).map
                Subtype.val := by
          obtain ⟨site, seen, -⟩ := turn.exists_programTurn (bounds := bounds)
          have view := (seen.trans (setup.offered_info who _)).trans turn.view_eq.symm
          rw [← view, ← turn.state, ← setup.offered_info who, ← seen]
          exact (congrArg (PMF.map Subtype.val) (agrees who site)).trans (PMF.map_comp _ _ _)
        rw [setup.protocolAction_normalizeDisclosureProfile admission source
          (decodedPoint_staticAt turn.decoded) (turn.sound who fun gone =>
            active ((mem_disqualified_of_decoded turn.decoded).mp gone)), plays, PMF.map_comp]
        classical
        exact congrArg (PMF.map · _) (funext fun choice =>
          turn.choiceResponse_eq_or_silent covers capacity choice)

/-- **The Nash client sends what the client says that gives up after a missed chance**, as long as
the player has done only what its strategy allows. -/
theorem compiledClient_eq_client (laws : (D).Laws)
    {unplanned : (who : Player) → (N).BehavioralPolicy who}
    (asked : (D).Asked who (some (past, view)))
    (consistent : (compiledTurnPolicy setup setup.informationDependencies timeouts.duration leaks
      bound turns firstTurnTiming (normalizeDisclosureProfile setup.program
        (setup.decodeBehavioralProfile admission source)) who).Consistent past) :
    compiledClient setup setup.informationDependencies timeouts.duration leaks bound turns
        firstTurnTiming (normalizeDisclosureProfile setup.program
          (setup.decodeBehavioralProfile admission source)) who past view =
      ((D).client strategy (D).giveUp unplanned who (some (past, view))).map
        fun choice => choice.1.getD ⟨none⟩ :=
  (ReactiveApplication.Policy.recover_eq _ _ _ _ consistent).trans
    (compiledTurnPolicy_eq_client covers capacity opportunity meets admission agrees turns
      laws asked)

end Vegas
