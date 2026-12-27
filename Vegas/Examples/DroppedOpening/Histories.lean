module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Decisions
public import Vegas.Examples.DroppedOpening.Steps

@[expose] public section

/-! # The histories in which Bob has seen a late opening

Alice misses her first turn, and opens her bit at the second. Bob sees the opening while it is
pending. Then the scheduler includes it with probability `q`. If it does not, then Alice's time
is up. Bob's next turn is his turn to bet.

Every history with this record is one of these. So whatever Bob believes about Alice's label, he
believes the same if the opening has been included and if it has been dropped
(`Vegas.Examples.DroppedOpening.label_belief_eq`).
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability LateOpeningRuntimeSource
  LateOpeningLedger

variable {q : Chance} {h : (ledger q).History} {n k : Nat} {actor : Option Player}
  {e : app.Execution}

section Opening

variable {b : Bool} {l : Fin 3}

local notation "Logs" => ReactiveApplication.Execution.logs (firstLateDecision b l) alice
local notation "Sees" => ReactiveApplication.Execution.observe app (firstLateDecision b l) alice

private theorem opening_eq : opening b =
    canonicalServiceDecision deadlines leaks alice Logs Sees aliceEvent true := by
  have node := nodeView_eq_resolve (graph := nativeGraph) (event := aliceEvent) (owner := alice)
    (payload := .bool) (binding := aliceBinding) (checks := []) rfl rfl
  have active : alice ∉ (Sees).application.publicView.observation.disqualified :=
    (by decide : alice ∉ (∅ : Finset Player))
  have packet := reactiveResolutionPacket_openable alice aliceEvent .bool aliceBinding [] rfl
    (Sees).application active b rfl aliceCandidate rfl rfl
  have known : ReactiveApplication.ResponseMenu.knownPackets Logs Sees = [] := rfl
  have normal := disclosureSubmission_normalize_opening alice (Sees).application aliceEvent
    aliceCandidate ⟨.bool, b⟩ rfl rfl
  unfold canonicalServiceDecision canonicalReactiveDecision
  rw [ite_eq_right active, node]
  dsimp only
  change _ = ReactiveApplication.SubmissionNormalization.action _ _ _ _
    ⟨(reactiveResolutionPacket alice aliceEvent .bool aliceBinding [] rfl
      (cast (congrArg EventField.Action rfl) true) (Sees).application).map _⟩
  rw [packet, Option.map_some, normal]
  change _ = (⟨some ((disclosureSubmission _).normalizeReactive alice (Sees).application
    (ReactiveApplication.ResponseMenu.knownPackets Logs Sees))⟩ : app.Action)
  rw [known, normal]
  rfl

private theorem alice_turn :
    (firstLateDecision b l).application.publicView.ownTurn? alice = some aliceEvent :=
  (firstLateDecision b l).application.ownTurn?_of_ready
    (EventGraph.sequentialize_solitary _ aliceEvent).ownerSolitary (initial_opening_ready b l) rfl

/-- The opening of the bit is offered to Alice, and it is the only packet for it. -/
theorem opening_offered (ends : Ends h ⟨n, some alice, firstLateDecision b l⟩) :
    opening b ∈ bounds.onePacketActions deadlines leaks alice Logs Sees ∧
      ∀ response ∈ bounds.onePacketActions deadlines leaks alice Logs Sees,
        ∀ material, response.transmission = some material →
          material.call.packet.event? nativeGraph = some aliceEvent → response = opening b := by
  have trace : (ledger q).Trace (some ⟨n, some alice, firstLateDecision b l⟩) :=
    ends.current ▸ h.trace
  have node := nodeView_eq_resolve (graph := nativeGraph) (event := aliceEvent) (owner := alice)
    (payload := .bool) (binding := aliceBinding) (checks := []) rfl rfl
  constructor
  · rw [opening_eq (l := l)]
    exact onePacket_disclosure_offered bounds_cover trace alice aliceEvent alice_turn rfl node _
      (congrArg ReactiveApplication.Action.transmission opening_eq).symm
  · intro response member material sends named
    rw [opening_eq (l := l)]
    exact onePacket_opening_eq_disclosure trace alice aliceEvent node _
      (congrArg ReactiveApplication.Action.transmission opening_eq).symm response member material
      sends named

/-- Alice's opening is the choice of the program with which she opens. -/
theorem placed_of_opening (moved : h ≠ (ledger q).initHistory)
    (ends : Ends h.prior ⟨n, some alice, firstLateDecision b l⟩)
    (state : h.state = some (answered setup deadlines leaks ⟨n, some alice, firstLateDecision b l⟩
      alice (opening b))) : Placed h := by
  obtain ⟨y, d, placed⟩ := placed_of_empty ends rfl
  obtain ⟨_, x, point, stands⟩ := place_eq_some ends.current placed
  obtain ⟨event, turn, named, _⟩ := stands.atTurn_of_submits
    (by decide : alice ∉ (∅ : Finset Player)) rfl (opening_offered ends).1 rfl
  have there := stands.place_later moved rfl
  have here : y.state = drawnState b l :=
    (turn.state.trans turn.decoded.symm).trans (decoded_drawn b l)
  obtain ⟨z, ahead, _⟩ := ahead?_of_offered (O := leaving) turn.state turn.acts
    (choice := some (.reveal alice 0 true)) (here ▸ (aliceMove b l true).2)
  exact ⟨_, _, there.trans ((congrArg (stand leaving) state).trans
    ((turn.submitted named).trans (congrArg (Option.map _) ahead)))⟩

end Opening

private theorem length_start (ends : Ends h ⟨n, none, e⟩) (slot : e.environmentRecall.length = 0) :
    h.trace.length = 1 := by
  by_cases begun : h.prior.state = none
  · obtain ⟨state, trace⟩ := h
    cases trace with
    | start => cases ends.current
    | @extend before _ prior joint legal reached =>
        change before = none at begun
        cases prior with
        | start => rfl
        | @extend source _ earlier joint' legal' reached' =>
            subst begun
            have moved := History.extend_ne_initHistory ⟨_, earlier⟩ legal' reached'
            cases source with
            | none =>
                obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
                cases same
            | some source =>
                have there : Ends (⟨_, earlier⟩ : (ledger q).History) source := ⟨rfl⟩
                rcases there.later_cases moved rfl with
                  ⟨_, _, _, _, impossible⟩ | ⟨_, _, _, _, _, _, impossible⟩ <;>
                cases impossible
  · obtain ⟨_, ⟨remaining, turn, before⟩, there, step⟩ := last_step ends begun
    rcases step with ⟨rfl, rfl, round, _, stepped, _⟩ | ⟨who, acting, action, _, same⟩
    · have length := congrArg List.length (environmentRecall_step before e round stepped)
      rw [List.length_append, slot] at length
      exact (Nat.succ_ne_zero _ length.symm).elim
    · obtain rfl : turn = some who := acting
      cases same
      replace slot : before.environmentRecall.length = 0 := slot
      have active := active_cursor q _ there.rawTrace who rfl
      unfold DecisionSlot at active
      simp only [Finset.mem_insert, Finset.mem_singleton] at active
      omega

/-- When Alice may first send late, five steps have been made. -/
private theorem length_three (ends : Ends h ⟨23, none, e⟩) : h.trace.length = 5 := by
  have slot : e.environmentRecall.length = 3 := Nat.add_left_cancel (n := 23) (budget ends)
  obtain ⟨moved, _, ends, slot, -⟩ := last_round ends slot (.inr (by simp))
  obtain ⟨moved₁, _, ends, slot, -⟩ := last_round ends slot (.inr (by simp))
  obtain ⟨moved₂, _, ends, _, _, same⟩ := last_answer ends alice (.inl ⟨rfl, by simp [slot]⟩)
  rw [same] at slot
  obtain ⟨moved₃, _, ends, slot, -⟩ := last_round ends (k := 0) slot (.inl nofun)
  rw [History.trace_length_of_prior moved rfl, History.trace_length_of_prior moved₁ rfl,
    History.trace_length_of_prior moved₂ rfl, History.trace_length_of_prior moved₃ rfl,
    length_start ends slot]

/-- After Bob's first turn: he was silent, and has seen the pending opening. -/
private theorem seen_first {bit : Bool} {rep : Fin 3} (ends : Ends h ⟨21, none, e⟩)
    (record : e.logs bob = [bobObservationRecord bit rep true]) :
    (∃ label, e = bobObserved bit label 0 true) ∧ h.trace.length = 9 ∧ Placed h := by
  have slot : e.environmentRecall.length = 5 := Nat.add_left_cancel (n := 21) (budget ends)
  obtain ⟨moved, x4, ends4, r4, member4, same4⟩ := last_answer ends bob (.inr ⟨rfl, slot⟩)
  have slot4 : x4.environmentRecall.length = 5 := by rw [same4] at slot; exact slot
  obtain ⟨moved₁, y4, ends_y4, at4, _, chosen4, step4, -⟩ := last_round ends4 slot4 (.inl nofun)
  obtain ⟨moved₂, x3, ends3, r3, member3, same3⟩ := last_answer ends_y4 alice
    (.inl ⟨rfl, by simp [at4]⟩)
  have slot3 : x3.environmentRecall.length = 4 := by rw [same3] at at4; exact at4
  obtain ⟨moved₃, y3, ends_y3, at3, _, chosen3, step3, -⟩ := last_round ends3 slot3 (.inl nofun)
  have long : h.trace.length = 9 := by
    rw [History.trace_length_of_prior moved rfl, History.trace_length_of_prior moved₁ rfl,
      History.trace_length_of_prior moved₂ rfl, History.trace_length_of_prior moved₃ rfl,
      length_three ends_y3]
  suffices claim : (∃ label, e = bobObserved bit label 0 true) ∧ Placed h from
    ⟨claim.1, long, claim.2⟩
  cases (PMF.mem_support_pure_iff _ _).mp chosen3
  cases (PMF.mem_support_pure_iff _ _).mp chosen4
  rw [recorded_activation] at step3
  have same3' := (PMF.mem_support_pure_iff _ _).mp step3
  rw [ReactiveApplication.Execution.activation_samples] at step4
  obtain ⟨seen, sampled, same4'⟩ := (PMF.mem_support_map_iff _ _ _).mp step4
  obtain ⟨_, log⟩ : ∃ emitted, x4.logs bob ++ [⟨x4.observe app bob, r4, emitted⟩] =
      [] ++ [bobObservationRecord bit rep true] := by
    rw [same4] at record
    exact ⟨_, record⟩
  obtain ⟨before, entry⟩ := List.append_inj' log rfl
  have entry := List.singleton_inj.mp entry
  have viewed : x4.observe app bob = _ := congrArg ReactiveApplication.PlayerEntry.beforeView entry
  have silent : r4 = ⟨none⟩ := congrArg ReactiveApplication.PlayerEntry.action entry
  have empty : y3.receipts = [] := by
    have empty := congrArg ReactiveApplication.PlayerView.receipts viewed
    rw [← same4', same3, same3'] at empty
    exact empty
  obtain ⟨b, l, same⟩ := idle_origin q y3 ends_y3.rawTrace empty
  obtain rfl : x3 = firstLateDecision b l := by rw [same3', same]; rfl
  -- So Alice has sent the opening of the bit.
  have learned := congrArg (fun view : app.PlayerView => view.messages.leaked) viewed
  change x4.network.leaked bob = [openingMessage bit] at learned
  have all := (PMF.mem_support_pure_iff _ _).mp sampled
  obtain ⟨_ | material⟩ := r3
  · rw [← same4', all, same3] at learned
    cases learned
  · have pending : y4.network.pending = [⟨(alice, 0), app.packet
        (app.submit (firstLateDecision b l).application alice material) alice [] material⟩] := by
      rw [same3]
      rfl
    have seen_eq : seen = {(alice, 0)} := by
      have time : (y4.observationContext app).clock = 1 := by
        have time := clock_history q _ ends_y4.rawTrace
        change y4.application.clock = clockAt y4.environmentRecall.length at time
        rw [at4] at time
        exact time.trans (by decide)
      rw [all, ite_eq_left ⟨rfl, time⟩]
      change (y4.network.pending.map Message.id).toFinset = _
      rw [pending]
      rfl
    rw [← same4', seen_eq] at learned
    have packet : (⟨(alice, 0), app.packet (app.submit (firstLateDecision b l).application alice
        material) alice [] material⟩ : Message Player app.Payload) = openingMessage bit := by
      refine List.singleton_inj.mp (Eq.trans ?_ learned)
      rw [same3]
      rfl
    have call : material.call.packet = .opening aliceEvent aliceCandidate ⟨.bool, bit⟩ :=
      congrArg (fun message : Message Player app.Payload => message.payload.call) packet
    have only := (opening_offered ends3).2 _ member3 material rfl (by rw [call]; rfl)
    obtain rfl := Option.some.inj (congrArg ReactiveApplication.Action.transmission only)
    obtain rfl : b = bit := by
      injection call with _ _ raw
      injection raw
    refine ⟨⟨l, ?_⟩, placed_of_silence (who := bob) moved ends4 ?_ (placed_of_round moved₁ ends_y4
      (placed_of_opening moved₂ ends3 ?_))⟩
    · rw [same4, ← same4', seen_eq, same3, silent]
      rfl
    · rw [ends.current, same4, silent]
    · rw [ends_y4.current, same3]
      rfl

/-- Alice has no further packet to send after her opening. -/
private theorem alice_silent {bit : Bool} {label : Fin 3} {action : app.Action}
    (ends : Ends h ⟨n, some alice, secondLateDecision bit label 0 true⟩)
    (member : action ∈ bounds.onePacketActions deadlines leaks alice
      ((secondLateDecision bit label 0 true).logs alice)
      ((secondLateDecision bit label 0 true).observe app alice)) : action = ⟨none⟩ := by
  have trace : (ledger q).Trace (some ⟨n, some alice, secondLateDecision bit label 0 true⟩) :=
    ends.current ▸ h.trace
  refine onePacket_response_eq_silence_of_no_pending trace
    (by decide : alice ∉ (∅ : Finset Player)) ?_ action member
  have turn : ((secondLateDecision bit label 0 true).observe app
      alice).application.publicView.ownTurn? alice = some aliceEvent :=
    (secondLateDecision bit label 0 true).application.ownTurn?_of_ready
      (EventGraph.sequentialize_solitary _ aliceEvent).ownerSolitary
        (initial_opening_ready bit label) rfl
  have sent : eventRecorded deadlines leaks ((secondLateDecision bit label 0 true).logs alice)
      aliceEvent = true := rfl
  exact (congrArg (Option.filter fun event => !eventRecorded deadlines leaks
    ((secondLateDecision bit label 0 true).logs alice) event) turn).trans (by
      simp only [Option.filter_some, sent, Bool.not_true, Bool.false_eq_true, ↓reduceIte])

/-- **What Bob's record says.** If Bob has seen the opening of a bit while it was pending, then
Alice was silent at her first turn, and opened that bit at the second. -/
theorem seen_root {bit : Bool} {rep : Fin 3} (ends : Ends h ⟨18, none, e⟩)
    (record : e.logs bob = [bobObservationRecord bit rep true]) :
    (∃ label, e = beforeLottery bit label 0 true) ∧ h.trace.length = 13 ∧ Placed h := by
  have slot : e.environmentRecall.length = 8 := Nat.add_left_cancel (n := 18) (budget ends)
  obtain ⟨moved, x7, ends7, r7, member7, same7⟩ := last_answer ends alice
    (.inl ⟨rfl, by simp [slot]⟩)
  have slot7 : x7.environmentRecall.length = 8 := by rw [same7] at slot; exact slot
  obtain ⟨moved₁, y7, ends_y7, at7, _, chosen7, step7, -⟩ := last_round ends7 slot7 (.inl nofun)
  obtain ⟨moved₂, y6, ends_y6, at6, _, chosen6, step6, -⟩ := last_round ends_y7 at7 (.inr (by simp))
  obtain ⟨moved₃, y5, ends_y5, at5, _, chosen5, step5, -⟩ := last_round ends_y6 at6 (.inr (by simp))
  have log : y5.logs bob = [bobObservationRecord bit rep true] := by
    rw [← app.environmentStep_recall y5 y6 _ step5, ← app.environmentStep_recall y6 y7 _ step6,
      ← app.environmentStep_recall y7 x7 _ step7]
    rw [same7] at record
    exact record
  obtain ⟨⟨label, rfl⟩, long, placed⟩ := seen_first ends_y5 log
  cases (PMF.mem_support_pure_iff _ _).mp chosen5
  cases (PMF.mem_support_pure_iff _ _).mp chosen6
  cases (PMF.mem_support_pure_iff _ _).mp chosen7
  have quiet : app.includeLatest bob ((bobObserved bit label 0 true).observeEnvironment app) =
      .wait := rfl
  rw [quiet, recorded_wait] at step5
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp step5
  rw [recorded_clock _ rfl] at step6
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp step6
  rw [recorded_activation] at step7
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp step7
  have silent := alice_silent (label := label) ends7 member7
  subst silent
  exact ⟨⟨label, same7⟩, by
    rw [History.trace_length_of_prior moved rfl, History.trace_length_of_prior moved₁ rfl,
      History.trace_length_of_prior moved₂ rfl, History.trace_length_of_prior moved₃ rfl, long],
    placed_of_silence moved ends7 (ends.current.trans (congrArg (fun e : app.Execution =>
      (some ⟨18, none, e⟩ : app.ProtocolState)) same7))
      (placed_of_round moved₁ ends_y7 (placed_of_round moved₂ ends_y6
        (placed_of_round moved₃ ends_y5 placed)))⟩

/-- Bob's turn to bet, after the opening was included or dropped. -/
def betControl (bit : Bool) (label : Fin 3) (published : Bool) : app.Control :=
  ⟨14, some bob, recorded (afterExpiry bit label 0 published) (.activate bob)
    (afterExpiry bit label 0 published).application⟩

private theorem lottery_ne {bit : Bool} {label : Fin 3} :
    acceptedLottery bit label 0 true ≠ omittedLottery bit label 0 true := by
  intro same
  have physical : openedPhysical bit label = { initialPhysical bit label with clock := 2 } := by
    rw [← acceptedLottery_physical bit label 0 true, same]
    exact beforeLottery_physical bit label 0 true
  have done := openedPhysical_done bit label
  rw [physical] at done
  exact (initial_opening_ready bit label).1 done

section Rounds

variable (p : (who : Player) → (ledgerInformation q).BehavioralPolicy who)

/-- One scheduler round, whatever the players plan to do. -/
private theorem idle_law (ends : Ends h ⟨n + 1, none, e⟩) :
    ((ledgerInformation q).runBehavioralFrom p 1 h).map History.state =
      (command q e.environmentRecall.length (e.observeEnvironment app)).bind fun round =>
        (e.environmentStep app round).map fun next => some ⟨n, round.actor? app, next⟩ := by
  have running : ¬ (ledger q).terminal h.state := fun over => by
    cases (ends.terminal_iff.mp over).1
  have idle : ∀ who, ¬ (ledger q).active h.state who := fun who acts => by
    cases ends.active_iff.mp acts
  rw [(ledgerInformation q).runBehavioralFrom_one_of_idle p running idle,
    h.follow_map_state ((ledger q).noop_isLegal running idle)]
  have moves : ∀ (state : app.ProtocolState) (joint : Player → Option app.Action),
      state = some ⟨n + 1, none, e⟩ →
      app.transition initial horizon (scheduler q) state joint =
        (command q e.environmentRecall.length (e.observeEnvironment app)).bind fun round =>
          (e.environmentStep app round).map fun next => some ⟨n, round.actor? app, next⟩ := by
    rintro _ _ rfl
    rfl
  exact moves _ _ ends.current

private theorem idle_sure (ends : Ends h ⟨n + 1, none, e⟩) (slot : e.environmentRecall.length = k)
    {round : app.Command} {next : app.Execution}
    (chosen : command q k (e.observeEnvironment app) = PMF.pure round)
    (moved : e.environmentStep app round = PMF.pure next) {m : Nat} {law : PMF app.ProtocolState}
    (rest : ∀ {later : (ledger q).History}, Ends later ⟨n, round.actor? app, next⟩ →
      ((ledgerInformation q).runBehavioralFrom p m later).map History.state = law) :
    ((ledgerInformation q).runBehavioralFrom p (1 + m) h).map History.state = law := by
  have one := idle_law p ends
  rw [slot, chosen, PMF.pure_bind, moved, PMF.pure_map] at one
  rw [(ledgerInformation q).runBehavioralFrom_add, PMF.map_bind]
  refine (bind_congr_on_support _ fun later member => rest ⟨?_⟩).trans (PMF.bind_const _ _)
  exact (PMF.mem_support_pure_iff _ _).mp
    (one ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, rfl⟩)

/-- The two rounds of Alice's deadline lead to Bob's turn. -/
private theorem deadline_law {bit : Bool} {label : Fin 3} (published : Bool)
    (ends : Ends h ⟨17, none, if published then acceptedLottery bit label 0 true
      else omittedLottery bit label 0 true⟩) :
    ((ledgerInformation q).runBehavioralFrom p 3 h).map History.state =
      PMF.pure (some (betControl bit label published)) := by
  obtain ⟨tick, expire⟩ := deadline_steps bit label 0 published
  have late : (afterExpiry bit label 0 published).application.clock ≠ 1 := by
    rw [expiry_physical]
    change 3 ≠ 1
    decide
  exact idle_sure p (m := 2) ends (k := 9) (by cases published <;> rfl) rfl tick fun ends =>
    idle_sure p (m := 1) ends (k := 10) (by cases published <;> rfl) rfl expire fun ends =>
      idle_sure p (m := 0) ends (k := 11) (by cases published <;> rfl) rfl
        (bob_activation_no_sample _ late) fun ends =>
          (PMF.pure_map _ _).trans (congrArg PMF.pure ends.current)

/-- **The lottery.** From the pending opening, Bob comes to his bet with the opening included, or
with the opening dropped. The probabilities do not depend on what the players plan to do. -/
theorem lottery_law {bit : Bool} {label : Fin 3}
    (ends : Ends h ⟨18, none, beforeLottery bit label 0 true⟩) :
    ((ledgerInformation q).runBehavioralFrom p 4 h).map History.state =
      mix q.1 q.2.1 q.2.2 (PMF.pure (some (betControl bit label true)))
        (PMF.pure (some (betControl bit label false))) := by
  classical
  have included : (beforeLottery bit label 0 true).environmentStep app (.include (alice, 0)) =
      PMF.pure (acceptedLottery bit label 0 true) := by
    rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
    rfl
  have one : ((ledgerInformation q).runBehavioralFrom p 1 h).map History.state =
      mix q.1 q.2.1 q.2.2 (PMF.pure (some ⟨17, none, acceptedLottery bit label 0 true⟩))
        (PMF.pure (some ⟨17, none, omittedLottery bit label 0 true⟩)) := by
    refine (idle_law p ends).trans ?_
    change (command q 8 _).bind _ = _
    rw [lottery_command_law, mix_bind, PMF.pure_bind, PMF.pure_bind, included, recorded_wait,
      PMF.pure_map, PMF.pure_map]
    rfl
  let next (state : app.ProtocolState) : PMF app.ProtocolState := PMF.pure (some
    (betControl bit label (decide (state = some ⟨17, none, acceptedLottery bit label 0 true⟩))))
  have rest : ∀ later ∈ ((ledgerInformation q).runBehavioralFrom p 1 h).support,
      ((ledgerInformation q).runBehavioralFrom p 3 later).map History.state =
        next later.state := by
    intro later member
    have state : later.state ∈ (mix q.1 q.2.1 q.2.2 _ _).support :=
      one ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, rfl⟩
    rcases support_mix_subset _ _ _ _ _ state with same | same
    · replace same := (PMF.mem_support_pure_iff _ _).mp same
      refine (deadline_law p true (label := label) (bit := bit) ⟨same⟩).trans ?_
      simp only [next, same, decide_true]
    · replace same := (PMF.mem_support_pure_iff _ _).mp same
      refine (deadline_law p false (label := label) (bit := bit) ⟨same⟩).trans ?_
      have other : (some ⟨17, none, omittedLottery bit label 0 true⟩ : app.ProtocolState) ≠
          some ⟨17, none, acceptedLottery bit label 0 true⟩ := fun equal =>
        lottery_ne (congrArg ReactiveApplication.Control.execution (Option.some.inj equal)).symm
      simp only [next, same, other, decide_false]
  rw [show 4 = 1 + 3 from rfl, (ledgerInformation q).runBehavioralFrom_add, PMF.map_bind,
    bind_congr_on_support _ rest]
  refine (PMF.bind_map _ _ next).symm.trans ?_
  rw [one, mix_bind, PMF.pure_bind, PMF.pure_bind]
  have other : (some ⟨17, none, omittedLottery bit label 0 true⟩ : app.ProtocolState) ≠
      some ⟨17, none, acceptedLottery bit label 0 true⟩ := fun equal =>
    lottery_ne (congrArg ReactiveApplication.Control.execution (Option.some.inj equal)).symm
  simp only [next, other, decide_true, decide_false]

end Rounds

/-- What Bob knows at his turn to bet. -/
def betInfo (bit : Bool) (label : Fin 3) (published : Bool) : app.Info :=
  some ((betControl bit label published).execution.logs bob,
    (betControl bit label published).execution.observe app bob)

theorem failed_eq (bit : Bool) (label : Fin 3) (published : Bool) :
    (postLotteryState bit label published).publicView.observation.disqualified =
      if published then ∅ else {alice} := by
  cases published <;> rfl

/-- **What Bob knows at his turn to bet determines the past up to the label**: the lottery, and
before it the pending opening. -/
theorem bet_root {bit published : Bool} {rep : Fin 3}
    (info : (ledgerInformation q).infoOf bob h.trace = betInfo bit rep published) :
    ∃ label, h.state = some (betControl bit label published) ∧ h.trace.length = 17 ∧
      Ends h.prior.prior.prior.prior ⟨18, none, beforeLottery bit label 0 true⟩ ∧ Placed h := by
  obtain ⟨⟨remaining, turn, e⟩, ends⟩ : ∃ control, Ends h control := by
    cases current : h.state with
    | some control => exact ⟨control, ⟨current⟩⟩
    | none =>
        have blank := (bounds.onePacketMenu deadlines leaks).info initial horizon (scheduler q) bob
          h.trace
        cases (blank.trans (congrArg (app.observe bob) current)).symm.trans info
  have acting : turn = some bob := by
    by_contra idle
    cases (ends.info_of_idle idle).symm.trans info
  subst acting
  have known := Option.some.inj ((ends.info rfl).symm.trans info)
  have log : e.logs bob = [bobObservationRecord bit rep true] :=
    (congrArg Prod.fst known).trans (expiry_bob_log bit rep 0 published)
  have viewed : e.observe app bob = (afterExpiry bit rep 0 published).observe app bob :=
    congrArg Prod.snd known
  have shows : e.application.publicView = (postLotteryState bit rep published).publicView := by
    rw [← expiry_physical bit rep 0 published]
    exact congrArg (fun view : app.PlayerView => view.application.publicView) viewed
  have total := budget ends
  change remaining + e.environmentRecall.length = 26 at total
  have at_ : e.environmentRecall.length = 12 := by
    have time := clock_history q _ ends.rawTrace
    change e.application.publicView.clock = clockAt e.environmentRecall.length at time
    have order := congrArg (fun view : PublicView nativeGraph =>
      view.observation.completionOrder) shows
    rw [shows] at time
    rcases active_cursor q _ ends.rawTrace bob rfl with ⟨impossible, _⟩ | ⟨_, at_ | ⟨_, done⟩⟩
    · exact ((by decide : bob ≠ alice) impossible).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at at_
      rcases at_ with at_ | at_ | at_
      · rw [at_] at time
        exact ((by decide : (3 : Nat) ≠ clockAt 5) time).elim
      · exact at_
      · rw [at_] at time
        exact ((by decide : (3 : Nat) ≠ clockAt 20) time).elim
    · change bobBindEvent ∈ e.application.publicView.observation.completionOrder at done
      rw [shows] at done
      exact ((by decide : bobBindEvent ∉ [aliceEvent]) done).elim
  obtain rfl : remaining = 14 := by omega
  obtain ⟨moved, x3, ends3, at3, _, chosen3, step3, -⟩ := last_round ends at_ (.inl nofun)
  obtain ⟨moved₁, x2, ends2, at2, _, chosen2, step2, -⟩ := last_round ends3 at3 (.inr (by simp))
  obtain ⟨moved₂, x1, ends1, at1, _, chosen1, step1, -⟩ := last_round ends2 at2 (.inr (by simp))
  obtain ⟨moved₃, x0, ends0, at0, _, chosen0, step0, -⟩ := last_round ends1 at1 (.inr (by simp))
  have log0 : x0.logs bob = [bobObservationRecord bit rep true] := by
    rw [← app.environmentStep_recall x0 x1 _ step0, ← app.environmentStep_recall x1 x2 _ step1,
      ← app.environmentStep_recall x2 x3 _ step2, ← app.environmentStep_recall x3 e _ step3]
    exact log
  obtain ⟨⟨label, same0⟩, long, placed⟩ := seen_root ends0 log0
  subst same0
  obtain ⟨included, same1⟩ : ∃ included : Bool, x1 =
      if included then acceptedLottery bit label 0 true else omittedLottery bit label 0 true := by
    rw [lottery_command_law] at chosen0
    rcases support_mix_subset _ _ _ _ _ chosen0 with same | same
    · cases (PMF.mem_support_pure_iff _ _).mp same
      rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at step0
      exact ⟨true, (PMF.mem_support_pure_iff _ _).mp step0⟩
    · cases (PMF.mem_support_pure_iff _ _).mp same
      rw [recorded_wait] at step0
      exact ⟨false, (PMF.mem_support_pure_iff _ _).mp step0⟩
  obtain ⟨tick, expire⟩ := deadline_steps bit label 0 included
  cases (PMF.mem_support_pure_iff _ _).mp chosen1
  cases (PMF.mem_support_pure_iff _ _).mp chosen2
  cases (PMF.mem_support_pure_iff _ _).mp chosen3
  replace step1 : x2 ∈ ((if included then acceptedLottery bit label 0 true
    else omittedLottery bit label 0 true).environmentStep app
      (.application .advanceClock)).support := same1 ▸ step1
  have same2 := (PMF.mem_support_pure_iff _ _).mp (tick ▸ step1)
  rw [same2] at step2
  have same3 := (PMF.mem_support_pure_iff _ _).mp (expire ▸ step2)
  rw [same3, bob_activation_no_sample _ (by
    rw [expiry_physical]
    change 3 ≠ 1
    decide)] at step3
  have same := (PMF.mem_support_pure_iff _ _).mp step3
  obtain rfl : included = published := by
    have there : e.application.publicView = (postLotteryState bit label included).publicView := by
      rw [same, ← expiry_physical bit label 0 included]
      rfl
    have failed := congrArg (fun view : PublicView nativeGraph => view.observation.disqualified)
      (there.symm.trans shows)
    rw [failed_eq, failed_eq] at failed
    revert failed
    cases included <;> cases published <;> decide
  refine ⟨label, ?_, ?_, ends0, placed_of_round moved ends3 (placed_of_round moved₁ ends2
    (placed_of_round moved₂ ends1 (placed_of_round moved₃ ends0 placed)))⟩
  · rw [ends.current, same]
    rfl
  · rw [History.trace_length_of_prior moved rfl, History.trace_length_of_prior moved₁ rfl,
      History.trace_length_of_prior moved₂ rfl, History.trace_length_of_prior moved₃ rfl, long]

end Vegas.Examples.DroppedOpening
