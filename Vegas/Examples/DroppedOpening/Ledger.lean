module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Beliefs
public import Vegas.Examples.LateOpeningLedger.Opportunity
public import Vegas.Game.OnePacket.Delivery.Fidelity
public import Vegas.Game.OnePacket.Delivery.Payoffs

@[expose] public section

/-! # What Bob's bet pays on the ledger

After Alice's event only Bob is asked to act. So once he has sent a bet, he ends with what it pays,
or he fails (`Vegas.Examples.DroppedOpening.settles_of_bet`).
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability LateOpeningRuntimeSource LateOpeningLedger

variable {q : Chance} {h later : (ledger q).History} {x y : (setup.offeredProtocol true).History}
  {value : ℝ}

local notation "D" => delivery leaving deadlines leaks bounds horizon (scheduler q)

theorem capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount := by
  decide

/-- The ledger delivers the program. -/
theorem ledger_laws (q : Chance) :
    (delivery leaving deadlines leaks bounds horizon (scheduler q)).Laws :=
  delivery_laws bounds_cover capacity (opportunity q) (inclusion q) (completes q) service_timely

/-- The payoffs of the ledger game. -/
abbrev ledgerPays (q : Chance) (who : Player) (final : (ledger q).History) : ℝ :=
  disqualificationBase setup deadlines parameter utility exitPayoff leaks final.state who

/-- Whatever happens after the history, the payoff is `value`, or Bob fails and gets `-2`. -/
def Settles {S : ExecutionProtocol Player} (payoff : S.History → ℝ) (value : ℝ)
    (h : S.History) : Prop :=
  ∀ n later, S.ReachesWithin n h later → S.terminal later.state →
    payoff later = -2 ∨ payoff later = value

theorem Settles.next {S : ExecutionProtocol Player} {payoff : S.History → ℝ} {h later : S.History}
    (settles : Settles payoff value h) (moved : later ≠ S.initHistory) (prior : later.prior = h) :
    Settles payoff value later := by
  have long : 0 < later.trace.length := by
    rw [History.trace_length_of_prior moved prior]
    omega
  intro n final reaches
  exact settles _ final ((prior ▸ later.prior_reachesWithin_one long).trans reaches)

theorem settles_of_lost {S : ExecutionProtocol Player} {payoff : S.History → ℝ} {h : S.History}
    (lost : Delivery.Lost payoff (-2) h) : Settles payoff value h :=
  fun n later reaches over => .inl (lost n later reaches over)

/-- Steps of the program that do not matter do not change what is settled. -/
theorem Settles.settle (settles : Settles (pays bob) value x) :
    Settles (pays bob) value ((D).settle x) := by
  have passes := Outline.passes_settle (O := (D).toOutline) x
  generalize (D).settle x = y at passes
  induction passes with
  | refl => exact settles
  | tail _ step ih => exact ih.next step.prior.1 step.prior.2

theorem Settles.onward (settles : Settles (pays bob) value x)
    (onward : (D).Onward x y) : Settles (pays bob) value y := by
  obtain ⟨next, moved, prior, rfl⟩ := onward
  exact (settles.next moved prior).settle

/-- After Bob has bet in the program, he gets what the bet pays, or he fails. -/
theorem settles_sealed {bit : Bool} {label : Fin 3} {opens : Bool} {answer : Answer}
    (inside : Sealed bit label opens (some (.success answer)) x.state) :
    Settles (pays bob) (bet label answer) x := by
  intro n final reaches over
  replace inside : Sealed bit label opens (some (.success answer)) final.state := by
    induction reaches with
    | refl => exact inside
    | step joint legal reached _ ih => exact ih (sealed_closed _ _ legal _ inside reached) over
  rcases bob_pays over inside with lost | ⟨_, same, paid⟩
  · exact .inl lost
  · cases same
    exact .inr paid

/-! ## Only Bob is asked -/

/-- Alice's event is over. -/
def Betting (h : (ledger q).History) : Prop :=
  ∃ control : app.Control, h.state = some control ∧ control.remaining ≤ 14

theorem Betting.asked (betting : Betting h) {who : Player}
    (active : (ledger q).active h.state who) : who = bob := by
  obtain ⟨control, current, short⟩ := betting
  have ends : Ends h control := ⟨current⟩
  have long := budget ends
  rcases active_cursor q _ ends.rawTrace who (ends.active_iff.mp active) with
    ⟨_, positions⟩ | ⟨same, _⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at positions
    omega
  · exact same

theorem Betting.next (betting : Betting h) (moved : later ≠ (ledger q).initHistory)
    (prior : later.prior = h) : Betting later := by
  obtain ⟨control, current, short⟩ := betting
  rcases (⟨current⟩ : Ends h control).later_cases moved prior with ⟨_, _, _, _, state⟩ |
    ⟨remaining, _, _, _, rfl, _, state⟩
  · exact ⟨_, state, short⟩
  · exact ⟨_, state, (Nat.le_succ remaining).trans short⟩

/-! ## One step -/

/-- **What Bob's answer at a turn does.** He keeps silent, or makes the choice that he says, or
fails. -/
theorem answer_cases {d : (D).Record} (acts : (D).Acting bob h x d)
    {choice : (ledgerInformation q).Choice bob ((ledgerInformation q).infoOf bob h.trace)}
    (member : later ∈ (h.follow ((ledger q).singletonJoint bob choice.1)).support) :
    (choice.1.bind (spoken setup deadlines leaks) = none ∧
        (D).place later = some (x, (D).kept d x)) ∨
      (∃ way y, ∃ carried : (setup.offeredModel true).Choice bob
          ((setup.offeredModel true).infoOf bob x.trace),
        carried.1 = choice.1.bind (spoken setup deadlines leaks) ∧
          y ∈ ((D).advance x ((setup.offeredProtocol true).singletonJoint bob carried.1)).support ∧
            (D).place later = some (y, (D).sent d way y)) ∨
        Delivery.Lost (ledgerPays q bob) (-2) later := by
  have laws := ledger_laws q
  obtain ⟨running, active, -⟩ := laws.acting acts
  have here := (PMF.mem_support_map_iff (D).place _ _).mpr ⟨later, member, rfl⟩
  obtain ⟨control, _, _, turn, _⟩ := atTurn_of_turn acts.1 acts.2
  by_cases stray : (D).Stray bob ((ledgerInformation q).infoOf bob h.trace) choice
  · have alone : ∀ who, (ledger q).active h.state who → who = bob := fun _ other =>
      laws.alone' other active
    have legal := (ledgerInformation q).legal_singletonJoint running alone choice
    obtain ⟨moved, prior⟩ := History.prior_of_mem_follow legal member
    exact .inr (.inr (delivery_forfeits parameter utility exitPayoff (completes q) acts.1 moved
      prior (laws.strays acts.1 running active choice stray later member) (.inl acts.2)))
  · have regular : choice = (D).silence bob _ ∨ ∃ way carried,
        (D).omission bob _ ≠ some carried ∧ (D).play bob _ way carried = choice := by
      by_contra none'
      push Not at none'
      exact stray ⟨none'.1, fun _ way carried => none'.2 way carried⟩
    rcases regular with rfl | ⟨way, carried, different, rfl⟩
    · rw [laws.silent acts, PMF.mem_support_pure_iff] at here
      refine .inl ⟨?_, here⟩
      rw [turn.info turn.acting, AtTurn.silence_eq]
      rfl
    · rw [laws.plays acts way carried different] at here
      obtain ⟨y, reached, here⟩ := (PMF.mem_support_map_iff _ _ _).mp here
      have speaks : ∀ info, info = some (control.execution.logs bob, control.execution.observe app
          bob) → ∀ carried, (D).omission bob ((D).view bob info) ≠ some carried →
            ((D).play bob info way carried).1.bind (spoken setup deadlines leaks) = carried.1 := by
        rintro _ rfl carried different
        exact turn.spoken_play bounds_cover capacity way different
      have cast : ∀ info, info = (setup.offeredModel true).infoOf bob x.trace →
          ∀ choice : (setup.offeredModel true).Choice bob info,
            ∃ same : (setup.offeredModel true).Choice bob
              ((setup.offeredModel true).infoOf bob x.trace), same.1 = choice.1 := by
        rintro _ rfl choice
        exact ⟨choice, rfl⟩
      obtain ⟨same, value⟩ := cast _ (laws.view_eq acts) carried
      refine .inr (.inl ⟨way, y, same, ?_, value ▸ reached, here.symm⟩)
      exact value.trans (speaks _ (turn.info turn.acting) carried different).symm

/-- The history stands at a history of the program at which Bob's payoff is settled, or Bob has
failed on the ledger. -/
def SettledAt (value : ℝ) (h : (ledger q).History) : Prop :=
  (∃ x d, (D).place h = some (x, d) ∧ (∀ who, (D).late d = some who → who = bob) ∧
    Settles (pays bob) value x) ∨ Settles (ledgerPays q bob) value h

/-- **After Alice's event nothing that the players do can change what is settled.** -/
theorem SettledAt.next (betting : Betting h) (running : ¬ (ledger q).terminal h.state)
    (settled : SettledAt value h) {profile : (who : Player) → (ledgerInformation q).BehavioralPolicy
      who} (member : later ∈ ((ledgerInformation q).runBehavioralFrom profile 1 h).support) :
    SettledAt value later := by
  have laws := ledger_laws q
  obtain ⟨moved, prior⟩ := (ledgerInformation q).prior_of_mem_runBehavioralFrom_one profile running
    member
  obtain ⟨x, d, placed, late, settles⟩ | settles := settled
  swap
  · exact .inr (settles.next moved prior)
  have reaches {p} (possible : (D).Possible x d p) {y r} (here : (D).place later = some (y, r))
      (leads : (D).Leads p x y r) (settles : Settles (pays bob) value y)
      (turns : ∀ who, (D).turn d = some who → who = bob) : SettledAt value later :=
    .inl ⟨y, r, here, fun who late' => (laws.punctual possible leads late').elim (late who)
      (turns who), settles⟩
  cases turn : (D).turn d with
  | some who =>
      have acts : (D).Acting who h x d := ⟨placed, turn⟩
      obtain ⟨_, active, going, active'⟩ := laws.acting acts
      obtain rfl := betting.asked active
      have turns : ∀ who, (D).turn d = some who → who = bob := fun who other =>
        (Option.some.inj (turn.symm.trans other)).symm
      rw [laws.step_of_active profile running active] at member
      obtain ⟨choice, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
      rcases answer_cases acts member with ⟨_, here⟩ | ⟨way, y, carried, _, reached, here⟩ | lost
      · exact reaches (laws.possible_act acts none) here ⟨rfl, rfl⟩ settles turns
      · have onward := laws.onward going active' carried reached
        exact reaches (laws.possible_act acts (some way)) here ⟨onward, rfl⟩
          (settles.onward onward) turns
      · exact .inr (settles_of_lost lost)
  | none =>
      have turns : ∀ who, (D).turn d = some who → who = bob := fun who other => by
        cases turn.symm.trans other
      let quiet (who : Player) : (ledgerInformation q).BehavioralPolicy who := fun info =>
        PMF.pure ((D).silence who info)
      have still : later ∈ ((ledgerInformation q).runBehavioralFrom quiet 1 h).support ∨
          SettledAt value later := by
        by_cases asked : ∃ who, (ledger q).active h.state who
        · obtain ⟨who, active⟩ := asked
          obtain rfl := betting.asked active
          rw [laws.step_of_active profile running active] at member
          obtain ⟨choice, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
          by_cases silent : choice = (D).silence bob _
          · rw [laws.step_of_active quiet running active, PMF.pure_bind]
            exact .inl (silent ▸ member)
          · have lost := delivery_speaks parameter utility exitPayoff (completes q) placed active
              turn choice silent (later := h) rfl
            exact .inr (.inr ((settles_of_lost lost).next moved prior))
        · rw [(ledgerInformation q).runBehavioralFrom_one_of_idle _ running
            fun who active => asked ⟨who, active⟩] at member ⊢
          exact .inl member
      obtain member | settled := still
      swap
      · exact settled
      have here := (PMF.mem_support_map_iff (D).place _ _).mpr ⟨later, member, rfl⟩
      rw [laws.passes placed running turn quiet fun _ _ => rfl] at here
      obtain ⟨p, chosen, arrived⟩ := (PMF.mem_support_bind_iff _ _ _).mp here
      have possible : (D).Possible x d p := ⟨⟨h, placed, running⟩, .inl ⟨turn, chosen⟩⟩
      cases p with
      | fails => cases (laws.fails possible).2 bob none
      | stays next =>
          exact reaches possible ((PMF.mem_support_pure_iff _ _).mp arrived) ⟨rfl, rfl⟩ settles
            turns
      | moves next =>
          obtain ⟨y, reached, here⟩ := (PMF.mem_support_map_iff _ _ _).mp arrived
          have onward := laws.onward_of_idle turn possible reached
          exact reaches possible here.symm ⟨onward, rfl⟩ (settles.onward onward) turns
      | drops back next =>
          have here := (PMF.mem_support_pure_iff _ _).mp arrived
          obtain ⟨⟨who, late'⟩, fresh⟩ := laws.drops possible
          obtain rfl := late who late'
          exact .inl ⟨_, _, here, fun who late => (nomatch fresh.symm.trans late),
            settles_of_lost (lost_of_dropped parameter utility exitPayoff possible late')⟩

/-- What is settled is paid at the end. -/
theorem SettledAt.paid (betting : Betting h) (settled : SettledAt value h)
    {profile : (who : Player) → (ledgerInformation q).BehavioralPolicy who}
    {ends : (ledger q).WellFoundedHistories} {final : (ledger q).History}
    (member : final ∈ ((ledgerInformation q).runBehavioralTerminalFrom ends profile h).support) :
    ledgerPays q bob final = -2 ∨ ledgerPays q bob final = value := by
  have over := (ledgerInformation q).runBehavioralTerminalFrom_support_terminal ends profile h
    final member
  have runs : ∀ n {later : (ledger q).History},
      later ∈ ((ledgerInformation q).runBehavioralFrom profile n h).support →
        Betting later ∧ SettledAt value later := by
    intro n
    induction n with
    | zero =>
        intro later member
        cases (PMF.mem_support_pure_iff _ _).mp member
        exact ⟨betting, settled⟩
    | succ n ih =>
        intro later member
        rw [(ledgerInformation q).runBehavioralFrom_add, PMF.mem_support_bind_iff] at member
        obtain ⟨before, reached, member⟩ := member
        obtain ⟨betting, settled⟩ := ih reached
        by_cases over : (ledger q).terminal before.state
        · rw [(ledgerInformation q).runBehavioralFrom_of_terminal _ _ over,
            PMF.mem_support_pure_iff] at member
          exact member ▸ ⟨betting, settled⟩
        · obtain ⟨moved, prior⟩ := (ledgerInformation q).prior_of_mem_runBehavioralFrom_one profile
            over member
          exact ⟨betting.next moved prior, settled.next betting over member⟩
  rw [(ledgerInformation q).runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends
    ((bounds.onePacketMenu deadlines leaks).bounded initial horizon (scheduler q))] at member
  rcases (runs _ member).2 with ⟨x, _, placed, _, settles⟩ | settles
  · rw [show ledgerPays q bob final = pays bob x from
      delivery_pays parameter utility exitPayoff (completes q) placed over]
    exact settles 0 x (.refl 0 x) ((ledger_laws q).finished placed over).1
  · exact settles 0 final (.refl 0 final) over

/-! ## Bob's turn to bet -/

/-- **After Alice's event it is Bob's first turn to bet.** -/
theorem bet_turn {bit : Bool} {label : Fin 3} {published : Bool}
    (current : h.state = some (betControl bit label published)) (placed : Placed h) :
    ∃ x d, (D).Acting bob h x d ∧ (D).late d = none ∧ x.state = betState bit label published ∧
      FirstActivation setup deadlines leaks bob ((ledgerInformation q).infoOf bob h.trace) := by
  obtain ⟨x, d, placed⟩ := placed
  obtain ⟨rfl, _, point, stands⟩ := place_eq_some current placed
  have ends : Ends h (betControl bit label published) := ⟨current⟩
  have info : (ledgerInformation q).infoOf bob h.trace =
      some ([bobObservationRecord bit label true],
        (afterExpiry bit label 0 published).observe app bob) :=
    (ends.info rfl).trans (congrArg (fun log => some (log,
      (afterExpiry bit label 0 published).observe app bob)) (expiry_bob_log bit label 0 published))
  have own : ((afterExpiry bit label 0 published).observe app
      bob).application.publicView.ownTurn? bob = some bobBindEvent := by
    change (afterExpiry bit label 0 published).application.publicView.ownTurn? bob = _
    rw [expiry_physical]
    cases published <;> rfl
  have pending : pendingEvent setup deadlines leaks bob
      ((ledgerInformation q).infoOf bob h.trace) = some bobBindEvent := by
    rw [info]
    exact (congrArg (Option.filter _) own).trans rfl
  have never : ∀ entry ∈ [bobObservationRecord bit label true],
      ¬ ActivatedAt setup deadlines leaks bob bobBindEvent entry := by
    intro entry member
    obtain rfl := List.mem_singleton.mp member
    intro activated
    cases activated
  have turn := stands.atTurn_of_pending pending
  have first : FirstActivation setup deadlines leaks bob
      ((ledgerInformation q).infoOf bob h.trace) := ⟨_, _, _, info, pending, never⟩
  refine ⟨x, _, ⟨placed, turn.turn_eq⟩, ?_, ?_, first⟩
  · refine Option.eq_none_iff_forall_ne_some.mpr fun who late => ?_
    obtain ⟨event, _, opened, acts, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    obtain rfl := PublicView.eventReady_unique opened (PublicView.ownTurn?_spec _ _ _ turn.own).1
    obtain rfl := Option.some.inj (acts.symm.trans turn.owned)
    have there := of_decide_eq_true (List.find?_some (p := fun turn : TurnRecord setup deadlines
      leaks => decide (turn.1.1.ownTurn? bob = some bobBindEvent)) found)
    obtain ⟨entry, recorded, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    refine never entry ?_ there
    exact (expiry_bob_log bit label 0 published) ▸ recorded
  · refine turn.state.trans (turn.decoded.symm.trans ?_)
    change decodedPoint setup (afterExpiry bit label 0 published).application.config = _
    rw [expiry_physical]
    exact decoded_bet bit label published

/-- **Once Bob has sent his bet, he ends with what it pays, or he fails.** -/
theorem settles_of_bet {bit : Bool} {label : Fin 3} {published : Bool} {answer : Answer}
    (current : h.state = some (betControl bit label published)) (placed : Placed h)
    {choice : (ledgerInformation q).Choice bob ((ledgerInformation q).infoOf bob h.trace)}
    (bets : choice.1.bind (spoken setup deadlines leaks) =
      some (.commit bob 3 (.range 0 5) (some (.success answer))))
    (member : later ∈ (h.follow ((ledger q).singletonJoint bob choice.1)).support) :
    Betting later ∧ SettledAt (bet label answer) later := by
  have laws := ledger_laws q
  obtain ⟨x, d, acts, late, here, _⟩ := bet_turn current placed
  obtain ⟨running, active, going, active'⟩ := laws.acting acts
  have betting : Betting h := ⟨_, current, le_rfl⟩
  have legal := (ledgerInformation q).legal_singletonJoint running
    (fun _ other => laws.alone' other active) choice
  obtain ⟨moved, prior⟩ := History.prior_of_mem_follow legal member
  refine ⟨betting.next moved prior, ?_⟩
  rcases answer_cases acts member with ⟨silent, _⟩ | ⟨way, y, carried, said, reached, there⟩ | lost
  · cases bets.symm.trans silent
  · have onward := laws.onward going active' carried reached
    refine .inl ⟨y, _, there, fun who late' => ?_, ?_⟩
    · rcases laws.punctual (laws.possible_act acts (some way)) ⟨onward, rfl⟩ late' with
        before | turn
      · cases late.symm.trans before
      · exact (Option.some.inj (acts.2.symm.trans turn)).symm
    · obtain ⟨next, moves, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      have legal := (setup.offeredModel true).legal_singletonJoint going
        (fun _ other => laws.alone other active') carried
      obtain ⟨target, stepped, rfl⟩ := (History.mem_follow_support legal).mp moves
      refine (settles_sealed (bit := bit) (opens := published) (.inl ?_)).settle
      change target = _
      obtain ⟨state, trace⟩ := x
      obtain rfl : state = betState bit label published := here
      refine (bet_step legal stepped).trans ?_
      rw [ExecutionProtocol.singletonJoint_self, said, bets, OwnAction.binding_commit]
  · exact .inr (settles_of_lost lost)

end Vegas.Examples.DroppedOpening
