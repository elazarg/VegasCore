module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Program
public import Vegas.Game.Program.IntendedPreservation
public import GameTheory.Analysis.Protocol.BeliefTransport
public import GameTheoryExtensions.Analysis.Protocol.Beliefs.ReachBounds
public import GameTheoryExtensions.Protocol.SingleStep

@[expose] public section

/-! # The decisions of the program

In every sequential equilibrium of the program, Alice opens exactly if her label is good
(`Vegas.Examples.DroppedOpening.alice_opens`). So Bob knows how good it is after her decision, and
bets on it (`Vegas.Examples.DroppedOpening.bob_bets`).
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability LateOpeningSource

local notation "P" => setup.offeredProtocol true
local notation "M" => setup.offeredModel true

variable {bit : Bool} {label : Fin 3} {opens : Bool}

instance finiteHistories : Finite (P).History :=
  setup.offered_finite_history true finiteBindingTypes

/-- The equilibria of the program. -/
abbrev Equilibrium (assessment : (M).BehavioralAssessment) : Prop :=
  assessment.IsSequentialEquilibrium
    (setup.offeredModel_decisionRecall true).decisionInformationAntichain
    (setup.offered_bounded true).wellFoundedHistories pays

/-- A history has not begun, or is at Alice's decision, or later. -/
theorem history_state (h : (P).History) : h.state = none ∨
    (∃ bit label, h.state = drawnState bit label) ∨
      ∃ bit label opens, Later bit label opens h.state := by
  obtain ⟨state, trace⟩ := h
  change state = none ∨ (∃ bit label, state = drawnState bit label) ∨
    ∃ bit label opens, Later bit label opens state
  induction trace with
  | start => exact .inl rfl
  | extend prior joint legal reached before =>
      rcases before with rfl | ⟨bit, label, rfl⟩ | ⟨bit, label, opens, inside⟩
      · obtain ⟨initial, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨bit, label, rfl⟩ := (initialDistribution_support _).mp supported
        exact .inr (.inl ⟨bit, label, rfl⟩)
      · exact .inr (.inr ⟨bit, label, _, .inl (drawn_step legal reached)⟩)
      · exact .inr (.inr ⟨bit, label, opens, later_closed _ _ legal _ inside reached⟩)

/-- Alice knows the whole state. -/
theorem drawn_of_alice {h : (P).History}
    (seen : (M).infoOf alice h.trace = setup.protocolObserve alice (drawnState bit label)) :
    h.state = drawnState bit label := by
  rw [setup.offered_info] at seen
  rcases history_state h with same | ⟨other, mark, same⟩ | ⟨other, mark, opens, inside⟩
  · rw [same] at seen; cases seen
  · rw [same] at seen ⊢
    have view := congrArg DecisionView.observation (Sum.inl.inj (Option.some.inj seen))
    have bits : (sourceInitial other mark).get .here = (sourceInitial bit label).get .here :=
      sourceObserve_ownCommitment_eq view .here
    have labels : some ((sourceInitial other mark).get (.there .here)) =
        some ((sourceInitial bit label).get (.there .here)) :=
      congrArg (fun observation => observation.cells 1 (.privateInput alice (.range 0 2))
        (.there .here)) view
    have equal : sourceInitial other mark = sourceInitial bit label := by
      funext name cell member
      cases member with
      | here => exact bits
      | there member => cases member with
        | here => exact Option.some.inj labels
        | there member => cases member
    rw [drawnState, drawnState, equal]
  · rcases inside with same | ⟨choice, same⟩ | ⟨choice, shown, same⟩ <;>
      (rw [same] at seen; cases seen)

theorem betState_injective {other : Bool} {mark : Fin 3} {left : Bool}
    (same : betState bit label opens = betState other mark left) :
    bit = other ∧ label = mark ∧ opens = left := by
  have configs : afterAliceConfig bit label opens = afterAliceConfig other mark left :=
    Sum.inl.inj (Sum.inr.inj (Option.some.inj same))
  have bits := congrArg (fun config => config.state.get (.there .here)) configs
  have labels := congrArg (fun config => (config.state.get (.there (.there .here))).val) configs
  have gone := congrArg (fun config => alice ∈ config.disqualified) configs
  refine ⟨PublicationResult.success.inj bits, Fin.ext ?_, ?_⟩
  · change (label.val : Int) = (mark.val : Int) at labels
    exact_mod_cast labels
  · have left_iff (bit : Bool) (label : Fin 3) (opens : Bool) :
        alice ∈ (afterAliceConfig bit label opens).disqualified ↔ opens = false := by
      cases opens
      · exact iff_of_true (by decide : alice ∈ ({alice} : Finset Player)) rfl
      · exact iff_of_false (by decide : alice ∉ (∅ : Finset Player)) nofun
    simp only [left_iff, eq_iff_iff] at gone
    cases opens <;> cases left <;> simp_all

/-- Bob sees whether Alice has opened, and the bit if she has. He does not see the label. -/
theorem bob_view {other : Bool} (mark : Fin 3) (known : opens = true → bit = other) :
    setup.protocolObserve bob (betState bit label opens) =
      setup.protocolObserve bob (betState other mark opens) := by
  change some (Sum.inr (Sum.inl ((afterAliceConfig bit label opens).view bob))) =
    some (Sum.inr (Sum.inl ((afterAliceConfig other mark opens).view bob)))
  refine congrArg (fun view => some (Sum.inr (Sum.inl view))) ?_
  cases opens
  · unfold Config.view
    congr 1
    apply congrArg SourceObservation.mk
    funext name cell member
    cases member with
    | here => rfl
    | there member => cases member with
      | here => rfl
      | there member => cases member with
        | here => rfl
        | there member => cases member
  · cases known rfl
    exact bob_afterAlice_view bit label mark

/-- What Bob does not know when he bets. -/
theorem bet_of_bob {h : (P).History}
    (seen : (M).infoOf bob h.trace = setup.protocolObserve bob (betState bit label opens)) :
    ∃ other mark, h.state = betState other mark opens := by
  rw [setup.offered_info] at seen
  rcases history_state h with same | ⟨other, mark, same⟩ | ⟨other, mark, left, inside⟩
  · rw [same] at seen; cases seen
  · rw [same] at seen; cases seen
  · rcases inside with same | ⟨choice, same⟩ | ⟨choice, shown, same⟩
    · rw [same] at seen
      have view := congrArg DecisionView.observation
        (Sum.inl.inj (Sum.inr.inj (Option.some.inj seen)))
      have results := sourceObserve_publication_eq view .here
      refine ⟨other, mark, ?_⟩
      rw [same]
      cases left <;> cases opens <;> first | rfl | cases results
    · rw [same] at seen; cases seen
    · rw [same] at seen; cases seen

/-- The action of opening or leaving. -/
def aliceMove (bit : Bool) (label : Fin 3) (opens : Bool) :
    (M).Choice alice (setup.protocolObserve alice (drawnState bit label)) :=
  ⟨some (.reveal alice 0 opens), rfl, opens, fun _ => rfl, rfl⟩

/-- The action of betting. -/
def bobMove (bit : Bool) (label : Fin 3) (opens : Bool) (answer : Answer) :
    (M).Choice bob (setup.protocolObserve bob (betState bit label opens)) :=
  ⟨some (.commit bob 3 (.range 0 5) (some (.success answer))), by
    cases opens <;> exact ⟨rfl, some answer, fun _ _ _ => rfl, nofun, rfl⟩⟩

theorem alice_choice
    (choice : (M).Choice alice (setup.protocolObserve alice (drawnState bit label))) :
    ∃ opens, choice.1 = some (.reveal alice 0 opens) := by
  obtain ⟨chosen, allowed⟩ := choice
  cases chosen with
  | none => exact (allowed rfl).elim
  | some action =>
      obtain ⟨_, opens, _, rfl⟩ := allowed
      exact ⟨opens, rfl⟩

/-- The history at which Alice decides. -/
def aliceHistory (bit : Bool) (label : Fin 3) : (P).History :=
  (P).initHistory.extend (joint := fun _ => none) (target := drawnState bit label)
    ⟨not_false, fun _ => not_false⟩ ((PMF.mem_support_map_iff _ _ _).mpr
      ⟨sourceInitial bit label, (initialDistribution_support _).mpr ⟨_, _, rfl⟩, rfl⟩)

/-- Alice's decision. -/
def aliceSite (bit : Bool) (label : Fin 3) : (M).InformationSite alice :=
  ⟨setup.protocolObserve alice (drawnState bit label),
    ⟨aliceHistory bit label, setup.offered_info alice (aliceHistory bit label).trace⟩, not_false, _,
      (aliceMove bit label true).2⟩

open Classical in
/-- **Alice opens exactly if her label is good.** -/
theorem alice_opens {assessment : (M).BehavioralAssessment} (equilibrium : Equilibrium assessment)
    {choice : (M).Choice alice (setup.protocolObserve alice (drawnState bit label))}
    (chosen : choice ∈ (assessment.strategy alice
      (setup.protocolObserve alice (drawnState bit label))).support) :
    choice.1 = some (.reveal alice 0 (decide (label ≠ 0))) := by
  let site := aliceSite bit label
  let ends := (setup.offered_bounded true).wellFoundedHistories
  have here (h : (M).InformationHistory alice site.1) : h.1.state = drawnState bit label :=
    drawn_of_alice h.2
  have running : InformationSite.AllNonterminal (M) site := fun h => by
    rw [here h]; exact not_false
  obtain ⟨h, possible⟩ := (assessment.belief alice site).support_nonempty
  have enters (h : (M).InformationHistory alice site.1) (opens : Bool) (joint)
      (legal : (P).Legal h.1.state joint) (move : joint alice = some (.reveal alice 0 opens))
      (target) (reached : target ∈ ((P).step h.1.state ⟨joint, legal⟩).support) :
      Later bit label opens target := by
    obtain ⟨⟨state, trace⟩, member⟩ := h
    obtain rfl : state = drawnState bit label := here ⟨⟨state, trace⟩, member⟩
    have next := drawn_step legal reached
    rw [move] at next
    exact .inl next
  obtain ⟨opens, move⟩ := alice_choice choice
  obtain ⟨final, ended, inside, best⟩ := assessment.choice_attains ends (pays alice) site running
    (equilibrium.1 alice site) (if label = 0 then 0 else 1) (fun h _ final reached => by
      have closed := (M).runBehavioralTerminalFrom_support_closed ends assessment.strategy
        (fun state => state = drawnState bit label ∨ ∃ opens, Later bit label opens state)
        (fun state joint legal target before moved => by
          rcases before with rfl | ⟨opens, before⟩
          · exact .inr ⟨_, .inl (drawn_step legal moved)⟩
          · exact .inr ⟨opens, later_closed _ _ legal _ before moved⟩)
        h.1 (.inl (here h)) final reached
      have ended := (M).runBehavioralTerminalFrom_support_terminal ends _ _ final reached
      rcases closed with same | ⟨opens, inside⟩
      · rw [same] at ended; exact ended.elim
      · rw [alice_pays ended inside]
        cases opens <;> by_cases bad : label = 0 <;> norm_num [bad])
    ((assessment.strategy alice).commit site.1 (aliceMove bit label (decide (label ≠ 0))))
    (fun h _ final reached => by
      obtain ⟨inside, ended⟩ := (M).runBehavioralTerminalFrom_commit_closed ends
        assessment.strategy alice (aliceMove bit label (decide (label ≠ 0))) h.1 h.2 (running h)
        (Later bit label (decide (label ≠ 0))) (fun _ _ legal => later_closed _ _ legal)
        (enters h _) final reached
      rw [alice_pays ended inside]
      by_cases bad : label = 0 <;> norm_num [bad])
    chosen possible (Later bit label opens) (fun _ _ legal => later_closed _ _ legal)
    fun joint legal same => enters h opens joint legal (same.trans move)
  rw [alice_pays ended inside] at best
  rw [move]
  cases opens <;> by_cases bad : label = 0 <;> norm_num [bad] at best <;> simp [bad]

private theorem alone_drawn (who : Player) (acts : (P).active (drawnState bit label) who) :
    who = alice := by
  change some alice = some who at acts
  exact (Option.some.inj acts).symm

private theorem alone_bet (who : Player) (acts : (P).active (betState bit label opens) who) :
    who = bob := by
  have turn : some bob = some who := by
    cases opens <;> exact acts
  exact (Option.some.inj turn).symm

private theorem alice_step {assessment : (M).BehavioralAssessment}
    (equilibrium : Equilibrium assessment) {before after : (P).History}
    (here : before.state = drawnState bit label)
    (reached : after ∈ ((M).runBehavioralFrom assessment.strategy 1 before).support) :
    after.state = betState bit label (decide (label ≠ 0)) := by
  obtain ⟨state, trace⟩ := before
  obtain rfl : state = drawnState bit label := here
  rw [(M).runBehavioralFrom_one_of_active assessment.strategy (h := ⟨_, trace⟩) not_false
    alone_drawn] at reached
  obtain ⟨choice, chosen, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  have move : choice.1 = some (.reveal alice 0 (decide (label ≠ 0))) := by
    clear reached
    revert choice
    change ∀ choice ∈ (assessment.strategy alice ((M).infoOf alice trace)).support, _
    rw [setup.offered_info alice trace]
    exact fun choice chosen => alice_opens equilibrium chosen
  obtain ⟨target, moved, rfl⟩ := (History.mem_follow_support ((M).legal_singletonJoint
    (h := ⟨_, trace⟩) not_false alone_drawn choice)).mp reached
  refine (drawn_step _ moved).trans ?_
  rw [ExecutionProtocol.singletonJoint_self, move]
  rfl

/-- **What Bob can conclude.** If play can get to Bob's bet, then Alice has opened exactly if her
label is good. -/
theorem reached_label {assessment : (M).BehavioralAssessment}
    (equilibrium : Equilibrium assessment) {h : (P).History}
    (reached : (M).historyReachWeight assessment.strategy h ≠ 0)
    (here : h.state = betState bit label opens) : opens = decide (label ≠ 0) := by
  obtain ⟨state, trace⟩ := h
  cases trace with
  | start => cases here
  | @extend before _ prior joint legal moved =>
      rw [(M).historyReachWeight_eq_prior_mul _ _ (by exact Nat.succ_pos _)] at reached
      have possible := (PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul reached)
      change _ ∈ ((M).runBehavioralFrom assessment.strategy 1 ⟨before, prior⟩).support at possible
      rcases history_state ⟨before, prior⟩ with same | ⟨other, mark, same⟩ |
          ⟨other, mark, left, same | ⟨choice, same⟩ | ⟨choice, shown, same⟩⟩ <;>
        change before = _ at same <;> subst same
      · obtain ⟨initial, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
        cases same.trans here
      · obtain ⟨_, rfl, rfl⟩ :=
          betState_injective ((alice_step equilibrium rfl possible).symm.trans here)
        rfl
      · cases (bet_step legal moved).symm.trans here
      · cases (sealed_step legal moved).symm.trans here
      · exact (legal.1 (over_terminal ..)).elim

/-- Play can get to Bob's bet with every label, if Alice does what is best for her. -/
theorem exists_reached {assessment : (M).BehavioralAssessment}
    (equilibrium : Equilibrium assessment) (bit : Bool) (label : Fin 3) :
    ∃ h : (P).History, (M).historyReachWeight assessment.strategy h ≠ 0 ∧
      h.state = betState bit label (decide (label ≠ 0)) := by
  have drawn : (M).historyReachWeight assessment.strategy (aliceHistory bit label) ≠ 0 := by
    rw [(M).historyReachWeight_eq_prior_mul _ _ (by exact Nat.succ_pos _)]
    refine mul_ne_zero ?_ ?_
    · change (M).historyReachWeight assessment.strategy (P).initHistory ≠ 0
      rw [(M).historyReachWeight_initHistory]
      exact one_ne_zero
    · change (M).runBehavioralFrom assessment.strategy 1 (P).initHistory _ ≠ 0
      rw [(M).runBehavioralFrom_one_of_idle assessment.strategy (h := (P).initHistory) not_false
        fun _ => not_false]
      exact (PMF.mem_support_iff _ _).mp ((History.mem_follow_support (h := (P).initHistory)
        (joint := (P).noop) ⟨not_false, fun _ => not_false⟩).mpr ⟨_, _, rfl⟩)
  obtain ⟨h, next⟩ := ((M).runBehavioralFrom assessment.strategy 1
    (aliceHistory bit label)).support_nonempty
  obtain ⟨later, prior⟩ := (M).prior_of_mem_runBehavioralFrom_one assessment.strategy
    (h := aliceHistory bit label) not_false next
  refine ⟨h, ?_, alice_step equilibrium rfl next⟩
  rw [← (M).reach_mul_step assessment.strategy later prior]
  exact mul_ne_zero drawn ((PMF.mem_support_iff _ _).mp next)

/-- Bob bets on the answer, and opens the bet. -/
def betAction (answer : Answer) : setup.ProtocolView bob → Option (OwnAction Player simpleExpr)
  | some (.inr (.inl observed)) =>
      if bob ∉ observed.disqualified then
        some (.commit bob 3 (.range 0 5) (some (.success answer))) else none
  | some (.inr (.inr (.inl observed))) =>
      if bob ∉ observed.disqualified then some (.reveal bob 3 true) else none
  | _ => none

theorem betAction_mem (answer : Answer) (view : setup.ProtocolView bob) :
    betAction answer view ∈ setup.offeredMenu true bob view := by
  rcases view with _ | (view | (view | (view | view)))
  · exact rfl
  · exact fun acts => (by decide : bob ≠ alice) (ProtocolView.turn_iff.mp acts).1
  · simp only [betAction]
    split_ifs with failed
    · exact fun acts => (ProtocolView.turn_iff.mp acts).2 failed
    · exact ⟨ProtocolView.turn_iff.mpr ⟨rfl, failed⟩, some answer, fun _ _ _ => rfl, nofun, rfl⟩
  · simp only [betAction]
    split_ifs with failed
    · exact fun acts => (ProtocolView.turn_iff.mp acts).2 failed
    · exact ⟨ProtocolView.turn_iff.mpr ⟨rfl, failed⟩, true, nofun, rfl⟩
  · intro acts; cases acts

/-- The plan of Bob to bet on the answer. -/
def betPlan (answer : Answer) : (M).BehavioralPolicy bob :=
  fun view => PMF.pure ⟨betAction answer view, betAction_mem answer view⟩

private theorem alone_sealed {answer : Answer} (who : Player)
    (acts : (P).active (sealedState bit label opens (some (.success answer))) who) :
    who = bob := by
  have turn : some bob = some who := by
    cases opens <;> exact acts
  exact (Option.some.inj turn).symm

private theorem plan_step {profile : (who : Player) → (M).BehavioralPolicy who} {answer : Answer}
    (plan : profile bob = betPlan answer) {before after : (P).History}
    (here : before.state = betState bit label opens)
    (reached : after ∈ ((M).runBehavioralFrom profile 1 before).support) :
    after.state = sealedState bit label opens (some (.success answer)) := by
  obtain ⟨state, trace⟩ := before
  obtain rfl : state = betState bit label opens := here
  rw [(M).runBehavioralFrom_one_of_active profile (h := ⟨_, trace⟩) not_false alone_bet, plan]
    at reached
  obtain ⟨choice, chosen, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
  obtain ⟨target, moved, rfl⟩ := (History.mem_follow_support ((M).legal_singletonJoint
    (h := ⟨_, trace⟩) not_false alone_bet _)).mp reached
  refine (bet_step _ moved).trans ?_
  rw [ExecutionProtocol.singletonJoint_self]
  change sealedState bit label opens (OwnAction.binding (L := simpleExpr) bob 3
    (.range 0 5) (betAction answer ((M).infoOf bob trace))) = _
  rw [setup.offered_info bob trace]
  cases opens <;> exact congrArg _ (OwnAction.binding_commit (L := simpleExpr) bob 3 (.range 0 5) _)

private theorem plan_opens {profile : (who : Player) → (M).BehavioralPolicy who} {answer : Answer}
    (plan : profile bob = betPlan answer) {before after : (P).History}
    (here : before.state = sealedState bit label opens (some (.success answer)))
    (reached : after ∈ ((M).runBehavioralFrom profile 1 before).support) :
    after.state = overState bit label opens (some (.success answer)) true := by
  obtain ⟨state, trace⟩ := before
  obtain rfl : state = sealedState bit label opens (some (.success answer)) := here
  rw [(M).runBehavioralFrom_one_of_active profile (h := ⟨_, trace⟩) not_false alone_sealed, plan]
    at reached
  obtain ⟨choice, chosen, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
  obtain ⟨target, moved, rfl⟩ := (History.mem_follow_support ((M).legal_singletonJoint
    (h := ⟨_, trace⟩) not_false alone_sealed _)).mp reached
  refine (sealed_step _ moved).trans ?_
  rw [ExecutionProtocol.singletonJoint_self]
  change overState bit label opens _ (OwnAction.disclosure
    (betAction answer ((M).infoOf bob trace))) = _
  rw [setup.offered_info bob trace]
  cases opens <;> rfl

/-- A bet that Bob opens pays what it is worth, whatever the others do. -/
theorem plan_pays {profile : (who : Player) → (M).BehavioralPolicy who} {answer : Answer}
    (plan : profile bob = betPlan answer) {start final : (P).History}
    (here : start.state = betState bit label opens)
    (reached : final ∈ ((M).runBehavioralTerminalFrom
      (setup.offered_bounded true).wellFoundedHistories profile start).support) :
    pays bob final = bet label answer := by
  let ends := (setup.offered_bounded true).wellFoundedHistories
  change final ∈ ((M).runBehavioralTerminalFrom ends profile start).support at reached
  rw [(M).runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends profile 1] at reached
  obtain ⟨next, first, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  rw [(M).runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends profile 1] at reached
  obtain ⟨last, second, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  have over := plan_opens plan (plan_step plan here first) second
  rw [InformationModel.runBehavioralTerminalFrom, (P).randomizedBackwardLaw_of_terminal
    (by rw [over]; exact over_terminal ..), PMF.mem_support_pure_iff] at reached
  exact bob_pays_opened (reached ▸ over)

/-- The bet on the label that Alice's decision shows. -/
def rightBet (opens : Bool) : Answer := answerValue (if opens then 2 else 1)

private theorem bet_le (label : Fin 3) (answer : Answer) : bet label answer ≤ 1 := by
  unfold bet
  split_ifs <;> norm_num

private theorem bet_right (label : Fin 3) : bet label (rightBet (decide (label ≠ 0))) = 1 := by
  by_cases bad : label = 0 <;> simp [bet, rightBet, answerValue, bad]

private theorem right_of_bet {answer : Answer} (wins : bet label answer = 1) :
    answer = rightBet (decide (label ≠ 0)) := by
  refine Subtype.ext ?_
  unfold bet at wins
  by_cases bad : label = 0 <;> simp only [bad, ↓reduceIte] at wins <;>
    split_ifs at wins with one two
  all_goals first | (norm_num at wins; done) | simp [rightBet, answerValue, *]

theorem bob_choice
    (choice : (M).Choice bob (setup.protocolObserve bob (betState bit label opens))) :
    ∃ answer : Option Answer,
      choice.1 = some (.commit bob 3 (.range 0 5) (answer.map .success)) := by
  obtain ⟨chosen, allowed⟩ := choice
  cases chosen with
  | none => exact (allowed (by cases opens <;> rfl)).elim
  | some action =>
      obtain ⟨_, answer, _, _, rfl⟩ := allowed
      exact ⟨answer, rfl⟩

/-- Bob believes only what Alice's decision shows. -/
theorem bob_believes {assessment : (M).BehavioralAssessment} (equilibrium : Equilibrium assessment)
    {site : (M).InformationSite bob}
    (seen : site.1 = setup.protocolObserve bob (betState bit label opens))
    {h : (M).InformationHistory bob site.1} (possible : h ∈ (assessment.belief bob site).support) :
    ∃ other mark, h.1.state = betState other mark opens ∧ opens = decide (mark ≠ 0) := by
  let likely : Fin 3 := if opens then 1 else 0
  have shows : decide (likely ≠ 0) = opens := by cases opens <;> rfl
  obtain ⟨start, weight, here⟩ := exists_reached equilibrium bit likely
  rw [shows] at here
  have member : (M).infoOf bob start.trace = site.1 := by
    rw [setup.offered_info, here, seen]
    exact bob_view label fun _ => rfl
  have positive : 0 < (M).informationMass assessment.strategy bob site :=
    ((M).informationMass_pos_iff ..).mpr ⟨⟨start, member⟩, pos_iff_ne_zero.mpr weight⟩
  have bayes := equilibrium.2.isBayesConsistent _ bob site positive h
  obtain ⟨other, mark, same⟩ := bet_of_bob (h.2.trans seen)
  refine ⟨other, mark, same, reached_label equilibrium (h := h.1) (fun zero => ?_) same⟩
  rw [zero, ENNReal.zero_div] at bayes
  exact (PMF.mem_support_iff _ _).mp possible bayes

open Classical in
/-- **Bob bets on a good label if Alice has opened, and on a bad one if she has left.** -/
theorem bob_bets {assessment : (M).BehavioralAssessment} (equilibrium : Equilibrium assessment)
    {site : (M).InformationSite bob}
    (seen : site.1 = setup.protocolObserve bob (betState bit label opens))
    {choice : (M).Choice bob site.1}
    (chosen : choice ∈ (assessment.strategy bob site.1).support) :
    choice.1 = some (.commit bob 3 (.range 0 5) (some (.success (rightBet opens)))) := by
  let ends := (setup.offered_bounded true).wellFoundedHistories
  have running : InformationSite.AllNonterminal (M) site := fun h => by
    obtain ⟨other, mark, same⟩ := bet_of_bob (h.2.trans seen)
    rw [same]; exact not_false
  obtain ⟨h, possible⟩ := (assessment.belief bob site).support_nonempty
  obtain ⟨other, mark, here, shows⟩ := bob_believes equilibrium seen possible
  obtain ⟨answer, move⟩ : ∃ answer : Option Answer,
      choice.1 = some (.commit bob 3 (.range 0 5) (answer.map .success)) := by
    obtain ⟨info, exists_history⟩ := site
    obtain rfl : info = _ := seen
    exact bob_choice choice
  obtain ⟨final, ended, inside, best⟩ := assessment.choice_attains ends (pays bob) site running
    (equilibrium.1 bob site) 1 (fun h _ final reached => by
      obtain ⟨other, mark, same⟩ := bet_of_bob (h.2.trans seen)
      have closed := (M).runBehavioralTerminalFrom_support_closed ends assessment.strategy
        (fun state => state = betState other mark opens ∨
          ∃ choice, Sealed other mark opens choice state)
        (fun state joint legal target before moved => by
          rcases before with rfl | ⟨choice, before⟩
          · exact .inr ⟨_, .inl (bet_step legal moved)⟩
          · exact .inr ⟨choice, sealed_closed _ _ legal _ before moved⟩)
        h.1 (.inl same) final reached
      have ended := (M).runBehavioralTerminalFrom_support_terminal ends _ _ final reached
      rcases closed with same | ⟨choice, inside⟩
      · rw [same] at ended; exact ended.elim
      · rcases bob_pays ended inside with lost | ⟨answer, _, paid⟩
        · rw [lost]; norm_num
        · rw [paid]; exact bet_le ..)
    (betPlan (rightBet opens)) (fun h possible final reached => by
      obtain ⟨other, mark, same, shows⟩ := bob_believes equilibrium seen possible
      rw [plan_pays (Function.update_self ..) same reached, shows, bet_right])
    chosen possible (Sealed other mark opens (answer.map .success))
    (fun _ _ legal => sealed_closed _ _ legal) fun joint legal same target reached => by
      obtain ⟨⟨state, trace⟩, member⟩ := h
      obtain rfl : state = betState other mark opens := here
      refine .inl ((bet_step legal reached).trans ?_)
      rw [same, move, OwnAction.binding_commit]
  rcases bob_pays ended inside with lost | ⟨bid, sent, paid⟩
  · norm_num [lost] at best
  · rw [move, sent, right_of_bet (paid.symm.trans best), shows]

end Vegas.Examples.DroppedOpening
