module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Auction.BoundedPrivateValueAuctionEconomic
public import Vegas.Game.Program.AbstractHistory
public import Vegas.Source.Language.FiniteSupport
public import GameTheoryExtensions.Analysis.Protocol.Beliefs.ConsistencyCompletion

@[expose] public section

/-! # Truthful sequential equilibrium with private values

Truthful reports maximize continuation payoff at every genuine abstract history,
including histories off the truthful path. The strategy is therefore sequentially
rational under every belief on those histories. A finite uniform perturbation
supplies a consistent assessment for every prior on the two private values.
-/

noncomputable section

namespace Vegas.Examples.BoundedPrivateValueAuction

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
open CommitRevealAuction (Player)

variable (prior : PMF (Player → Bid))

private theorem bid_predicted {Γ : SourceCtx Player simpleExpr}
    (value : Bid) (who owner : Player) (name : VarId)
    (view : SourceObservation simpleExpr who Γ) :
    value ∈ predictedValues who (BoundedPaymentAuction.acceptGuard owner name) view := by
  intro same
  cases same
  let clause : SourceClause simpleExpr Γ who name (.range 0 6) :=
    (BoundedPaymentAuction.acceptGuard who name).clauses.head (List.cons_ne_nil _ _)
  let env : Env simpleExpr.Val [(name, .range 0 6)] := Env.cons value (Env.empty _)
  exact (SourceGuard.predicts_single clause _ _).trans
    (GuardCode.accepts_eval clause.toGuardCode env _ fun var _ => nomatch var)

def abstractBidAction (value : Bid) (who : Player) (view : (setup prior).ProtocolView who) :
    Option (OwnAction Player simpleExpr) :=
  match view with
  | none => none
  | some (.inl view) => if who = .alice ∧ Player.alice ∉ view.disqualified then
      some (.commit .alice 0 (.range 0 6) (some (.success value))) else none
  | some (.inr (.inl view)) => if who = .bob ∧ Player.bob ∉ view.disqualified then
      some (.commit .bob 1 (.range 0 6) (some (.success value))) else none
  | some (.inr (.inr (.inl view))) => if who = .alice ∧ Player.alice ∉ view.disqualified then
      some (.reveal .alice 0 true) else none
  | some (.inr (.inr (.inr (.inl view)))) => if who = .bob ∧ Player.bob ∉ view.disqualified then
      some (.reveal .bob 1 true) else none
  | some (.inr (.inr (.inr (.inr _)))) => none

theorem abstractBidAction_mem (value : Bid) (who : Player)
    (view : (setup prior).ProtocolView who) :
    abstractBidAction prior value who view ∈ (setup prior).abstractMenu who view := by
  rcases view with _ | (view | (view | (view | (view | view))))
  all_goals
    simp only [abstractBidAction]
    try split_ifs with turn
  all_goals
    first
    | exact ⟨ProtocolView.turn_iff.mpr turn, some value,
        fun _ same => Option.some.inj same ▸ bid_predicted _ _ _ _ _, nofun, rfl⟩
    | exact ⟨ProtocolView.turn_iff.mpr turn, true, nofun, rfl⟩
    | exact fun acts => turn (ProtocolView.turn_iff.mp acts)
    | (intro acts; cases acts)
    | rfl

def abstractBidChoice (value : Bid) (who : Player) (view : (setup prior).ProtocolView who) :
    (setup prior).abstractModel.Choice who view :=
  ⟨abstractBidAction prior value who view, abstractBidAction_mem prior value who view⟩

theorem abstractBidChoice_surjective (who : Player) (view : (setup prior).ProtocolView who) :
    Function.Surjective (fun value => abstractBidChoice prior value who view) := by
  rintro ⟨selected, legal⟩
  suffices ∃ value, abstractBidAction prior value who view = selected by
    obtain ⟨value, same⟩ := this
    exact ⟨value, Subtype.ext same⟩
  change Option (OwnAction Player simpleExpr) at selected
  change selected ∈ (setup prior).abstractMenu who view at legal
  rcases view with _ | (view | (view | (view | (view | view)))) <;>
    rcases selected with _ | action
  all_goals
    first
    | exact ⟨default, rfl⟩
    | exact ⟨default, ite_eq_right fun turn => legal (ProtocolView.turn_iff.mpr turn)⟩
    | obtain ⟨acts, _ | value, _, forced, rfl⟩ := legal
      · exact absurd ((forced rfl).resolve_left nofun)
          (Set.ne_empty_iff_nonempty.mpr ⟨default, bid_predicted _ _ _ _ _⟩)
      · exact ⟨value, ite_eq_left (ProtocolView.turn_iff.mp acts)⟩
    | obtain ⟨acts, _ | _, must, rfl⟩ := legal
      · exact nomatch must rfl
      · exact ⟨default, ite_eq_left (ProtocolView.turn_iff.mp acts)⟩
    | exact False.elim legal.2
    | cases legal

/-- A bidder that follows the rules always does something at its turn. -/
private theorem abstractBid_sent {who : Player} (view : (setup prior).ProtocolView who)
    (choice : (setup prior).abstractModel.Choice who view) :
    ∀ action ∈ choice.1, action.sent ≠ none := by
  obtain ⟨value, rfl⟩ := abstractBidChoice_surjective prior who view choice
  change ∀ action ∈ abstractBidAction prior value who view, action.sent ≠ none
  rcases view with _ | (view | (view | (view | (view | view))))
  all_goals
    simp only [abstractBidAction]
    try split_ifs
  all_goals
    rintro _ ⟨⟩
  all_goals exact nofun

def ownValue (who : Player) (view : (setup prior).ProtocolView who) : Bid :=
  match view with
  | some (.inl view) => (view.observation.vars.get .here).getD default
  | some (.inr (.inl view)) =>
      (view.observation.vars.get (.there (.there .here))).getD default
  | _ => default

def truthfulProfile : (who : Player) → (setup prior).abstractModel.BehavioralPolicy who :=
  fun who view => PMF.pure (abstractBidChoice prior (ownValue prior who view) who view)

def uniformProfile : (who : Player) → (setup prior).abstractModel.BehavioralPolicy who :=
  fun who view => (uniformLaw Bid).map (fun value => abstractBidChoice prior value who view)

theorem uniformProfile_fullSupport (who : Player) (view : (setup prior).ProtocolView who)
    (choice : (setup prior).abstractModel.Choice who view) :
    choice ∈ (uniformProfile prior who view).support := by
  obtain ⟨value, rfl⟩ := abstractBidChoice_surjective prior who view choice
  rw [uniformProfile, PMF.support_map]
  exact ⟨value, mem_support_uniformLaw value, rfl⟩

instance : Finite (setup prior).abstractProtocol.History :=
  (setup prior).abstract_finite_history finiteBindingTypes

theorem exists_consistent_truthful_assessment :
    ∃ assessment : (setup prior).abstractModel.BehavioralAssessment,
      assessment.strategy = truthfulProfile prior ∧
        assessment.IsSequentiallyConsistent (setup prior).abstract_decision_antichain := by
  let reference := (setup prior).abstractModel.bayesAssessment (uniformProfile prior)
    (fun who site => uniformProfile_fullSupport prior who site.1)
    (setup prior).abstract_decision_antichain
  exact InformationModel.BehavioralAssessment.exists_consistent_completion reference
    (fun who site => uniformProfile_fullSupport prior who site.1)
    (setup prior).abstract_decision_antichain (truthfulProfile prior)

def truthfulAssessment : (setup prior).abstractModel.BehavioralAssessment :=
  Classical.choose (exists_consistent_truthful_assessment prior)

theorem truthfulAssessment_strategy : (truthfulAssessment prior).strategy = truthfulProfile prior :=
  (Classical.choose_spec (exists_consistent_truthful_assessment prior)).1

theorem truthfulAssessment_consistent : (truthfulAssessment prior).IsSequentiallyConsistent
    (setup prior).abstract_decision_antichain :=
  (Classical.choose_spec (exists_consistent_truthful_assessment prior)).2

private def sourceProfile (prior : PMF (Player → Bid))
    (profile : Profile (setup prior).abstractModel.behavioralSignature) :
    BehavioralProfile program :=
  (setup prior).decodeBehavioralProfile (.values program)
    ((setup prior).abstractSourceProfile (.values program) profile)

private theorem sourceProfile_truthful :
    sourceProfile prior (truthfulProfile prior) = truthful := by
  funext who
  cases who
  all_goals
    dsimp only [sourceProfile, Setup.decodeBehavioralProfile, Setup.behavioralPolicyEquiv,
      Equiv.coe_fn_symm_mk, setup, program, BehavioralPolicy.fromProtocol,
      truthful, alicePolicy, bobPolicy]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl)))
  all_goals funext own view active
  all_goals cases own
  all_goals
    simp only [Setup.abstractSourceProfile, truthfulProfile, PMF.pure_map,
      abstractBidChoice, abstractBidAction, ownValue,
      active, not_false_eq_true, and_true, ↓reduceIte, OwnAction.attempt]
  all_goals
    first
    | exact congrArg PMF.pure (OwnAction.binding_commit _ _ _ _)
    | rfl

private abbrev boundCtx : SourceCtx Player simpleExpr :=
  (1, .commitment .bob (.range 0 6)) ::
    (0, .commitment .alice (.range 0 6)) :: context

private abbrev revealProgram : SourceProgram Player simpleExpr boundCtx {1, 0} :=
  .reveal 2 .alice 0 (by decide) (.there .here) (by decide) <|
  .reveal 3 .bob 1 (by decide) (.there .here) (by decide) <|
  .ret [(.alice, BoundedPaymentAuction.cashExpr 6 .alice (.var 2 (.there .here)) (.var 3 .here)),
    (.bob, BoundedPaymentAuction.cashExpr 6 .bob (.var 2 (.there .here)) (.var 3 .here))]

private theorem reveals_runFrom (profile : BehavioralProfile revealProgram)
    (honest : ∀ who, Honest revealProgram (profile who))
    (config : Config Player simpleExpr boundCtx) (abstract : config.Regular {1, 0}) :
    runFrom revealProgram profile config =
      PMF.pure (revealSuccessor 3 (.there .here)
        (revealSuccessor 2 (.there .here) config true) true) := by
  have active := abstract.not_disqualified Player.alice
  have after := (abstract.reveal (name := 0) (published := 2) (by decide) (.there .here)).1
  have activeAfter := after.not_disqualified Player.bob
  have first : (profile Player.alice).1 rfl (config.view Player.alice) active = PMF.pure true :=
    eq_pure_true_of_false_not_mem ((honest Player.alice).1 rfl (config.view Player.alice) active)
  have second : (profile Player.bob).2.1 rfl
      ((revealSuccessor 2 (.there .here) config true).view Player.bob) activeAfter =
        PMF.pure true :=
    eq_pure_true_of_false_not_mem ((honest Player.bob).2.1 rfl
      ((revealSuccessor 2 (.there .here) config true).view Player.bob) activeAfter)
  simp only [revealProgram, runFrom, revealKernel, afterReveal, dite_eq_right active, first,
    PMF.pure_bind,
    dite_eq_right activeAfter, second]

private def boundTypes (config : Config Player simpleExpr boundCtx) : Player → Bid
  | .alice => config.state.get (.there (.there .here))
  | .bob => config.state.get (.there (.there (.there .here)))

private def terminalPayoff (terminal : Config Player simpleExpr program.terminalCtx)
    (who : Player) : ℝ :=
  utility (values (initialState program terminal.state), publicOutcome program terminal) who

private theorem payoff_of_state (terminal : Config Player simpleExpr program.terminalCtx)
    (config : Config Player simpleExpr boundCtx) (alice bob : Bid)
    (state : terminal.state = Env.cons (x := 3) (τ := .publication (.range 0 6)) (.success bob)
      (Env.cons (x := 2) (τ := .publication (.range 0 6)) (.success alice) config.state))
    (who : Player) : terminalPayoff terminal who =
      surplus (boundTypes config) alice bob who := by
  have initialEq : values (initialState program terminal.state) = boundTypes config := by
    rw [state]
    rfl
  have alicePub : (publicOutcome program terminal).values.get (.there .here) =
      .success alice := by
    change terminal.state.get (.there .here) = .success alice
    rw [state]
    rfl
  have bobPub : (publicOutcome program terminal).values.get .here = .success bob := by
    change terminal.state.get .here = .success bob
    rw [state]
    rfl
  unfold terminalPayoff
  rw [utility_eq_economic, initialEq, alicePub, bobPub]
  cases who <;> rfl

private theorem reveals_payoff (config : Config Player simpleExpr boundCtx)
    (abstract : config.Regular {1, 0}) (alice bob : Bid)
    (aliceBound : config.state.get (.there .here) = .success alice)
    (bobBound : config.state.get .here = .success bob) (who : Player) :
    terminalPayoff (revealSuccessor 3 (.there .here)
      (revealSuccessor 2 (.there .here) config true) true) who =
        surplus (boundTypes config) alice bob who := by
  have after := (abstract.reveal (name := 0) (published := 2) (by decide) (.there .here)).1
  apply payoff_of_state _ config alice bob
  rw [after.reveal_state, Config.bindingOf, abstract.reveal_state]
  simp only [Config.bindingOf, Env.cons_get_there, aliceBound, bobBound]

private theorem accepts_bid {Γ : SourceCtx Player simpleExpr} (who : Player)
    (name : VarId) (state : State simpleExpr Γ) (value : Bid) :
    (BoundedPaymentAuction.acceptGuard who name).predicts
      (sourceObserve who state) value = true := by
  let clause : SourceClause simpleExpr Γ who name (.range 0 6) :=
    (BoundedPaymentAuction.acceptGuard who name).clauses.head (List.cons_ne_nil _ _)
  let env : Env simpleExpr.Val [(name, .range 0 6)] := Env.cons value (Env.empty _)
  exact (SourceGuard.predicts_single clause _ _).trans
    (GuardCode.accepts_eval clause.toGuardCode env _ fun var _ => nomatch var)

private abbrev aliceCtx : SourceCtx Player simpleExpr :=
  (0, .commitment .alice (.range 0 6)) :: context

private abbrev bobProgram : SourceProgram Player simpleExpr aliceCtx {0} :=
  .commit 1 .bob (by decide) (BoundedPaymentAuction.acceptGuard .bob 1) revealProgram

private def aliceTypes (config : Config Player simpleExpr aliceCtx) : Player → Bid
  | .alice => config.state.get (.there .here)
  | .bob => config.state.get (.there (.there .here))

private theorem bob_payoff_bound (profile : BehavioralProfile bobProgram)
    (honest : ∀ who, Honest bobProgram (profile who))
    (config : Config Player simpleExpr aliceCtx) (abstract : config.Regular {0})
    (alice : Bid) (aliceBound : config.state.get .here = .success alice)
    (terminal : Config Player simpleExpr program.terminalCtx)
    (supported : terminal ∈ (runFrom bobProgram profile config).support) :
    terminalPayoff terminal .bob ≤
      surplus (aliceTypes config) alice (aliceTypes config .bob) .bob := by
  have active := abstract.not_disqualified Player.bob
  rw [runFrom_commit, dite_eq_right active, PMF.support_bind] at supported
  simp only [Set.mem_iUnion] at supported
  obtain ⟨choice, chosen, continued⟩ := supported
  obtain ⟨value, rfl⟩ := (honest Player.bob).1 rfl (config.view Player.bob) active choice chosen
  have nextRegular := abstract.commit (name := 1) (by decide)
    (BoundedPaymentAuction.acceptGuard .bob 1) value (accepts_bid .bob 1 config.state value)
  have nextHonest : ∀ who, Honest revealProgram (afterCommit profile who) :=
    fun who => (honest who).2
  rw [reveals_runFrom _ nextHonest _ nextRegular, PMF.mem_support_pure_iff] at continued
  subst terminal
  rw [reveals_payoff _ nextRegular alice value]
  · exact truthful_bob_payoff_ge (aliceTypes config) value alice
  · simpa only [commitSuccessor, active, ite_false, Env.cons_get_there] using aliceBound
  · simp only [commitSuccessor, active, ite_false, Option.getD_some, Env.cons_get_here]

private theorem truthful_honest (who : Player) : Honest program (truthful who) := by
  cases who with
  | alice =>
      refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩
      · intro own view active choice selected
        exact ⟨_, (PMF.mem_support_pure_iff ..).mp selected⟩
      · intro impossible; cases impossible
      · intro own view active
        simp [truthful, alicePolicy]
      · intro impossible; cases impossible
  | bob =>
      refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, trivial⟩⟩⟩⟩
      · intro impossible; cases impossible
      · intro own view active choice selected
        exact ⟨_, (PMF.mem_support_pure_iff ..).mp selected⟩
      · intro impossible; cases impossible
      · intro own view active
        simp [truthful, bobPolicy]

private theorem bob_runFrom_fixed (profile : BehavioralProfile bobProgram)
    (honest : ∀ who, Honest bobProgram (profile who))
    (config : Config Player simpleExpr aliceCtx) (abstract : config.Regular {0})
    (value : Bid)
    (kernel : commitKernel profile (config.view Player.bob) (abstract.not_disqualified .bob) =
      PMF.pure (some (.success value))) :
    runFrom bobProgram profile config =
      PMF.pure (revealSuccessor 3 (.there .here)
        (revealSuccessor 2 (.there .here)
          (commitSuccessor 1 (BoundedPaymentAuction.acceptGuard .bob 1) config
            (some (.success value))) true) true) := by
  rw [runFrom_commit, dite_eq_right (abstract.not_disqualified .bob), kernel, PMF.pure_bind]
  apply reveals_runFrom _ (fun who => (honest who).2)
  exact abstract.commit (name := 1) (by decide) (BoundedPaymentAuction.acceptGuard .bob 1)
    value (accepts_bid .bob 1 config.state value)

private theorem bob_truthful_value (config : Config Player simpleExpr aliceCtx)
    (abstract : config.Regular {0}) (alice : Bid)
    (aliceBound : config.state.get .here = .success alice) :
    expect (runFrom bobProgram (afterCommit truthful) config)
      (fun terminal => terminalPayoff terminal .bob) =
        surplus (aliceTypes config) alice (aliceTypes config .bob) .bob := by
  have active := abstract.not_disqualified Player.bob
  have nextRegular := abstract.commit (name := 1) (by decide)
    (BoundedPaymentAuction.acceptGuard .bob 1) (aliceTypes config .bob)
      (accepts_bid .bob 1 config.state _)
  have nextHonest : ∀ who, Honest revealProgram (afterCommit (afterCommit truthful) who) :=
    fun who => (truthful_honest who).2.2
  rw [runFrom_commit, dite_eq_right active]
  have kernel : commitKernel (afterCommit truthful) (config.view Player.bob) active =
      PMF.pure (some (.success (aliceTypes config .bob))) := rfl
  rw [kernel, PMF.pure_bind, reveals_runFrom _ nextHonest _ nextRegular, expect_pure]
  apply reveals_payoff _ nextRegular alice (aliceTypes config .bob)
  · simpa only [commitSuccessor, active, ite_false, Env.cons_get_there] using aliceBound
  · simp only [commitSuccessor, active, ite_false, Option.getD_some, Env.cons_get_here]

private theorem bob_continuation_optimal (profile : BehavioralProfile bobProgram)
    (honest : ∀ who, Honest bobProgram (profile who))
    (config : Config Player simpleExpr aliceCtx) (abstract : config.Regular {0}) :
    expect (runFrom bobProgram profile config) (fun terminal => terminalPayoff terminal .bob) ≤
      expect (runFrom bobProgram (afterCommit truthful) config)
        (fun terminal => terminalPayoff terminal .bob) := by
  obtain ⟨alice, aliceBound⟩ := abstract.bound (owner := Player.alice) .here
  rw [bob_truthful_value config abstract alice aliceBound]
  apply expect_le_const _ _
    (payoffIntegrable_of_finite_support _ _ (runFrom_support_finite bobProgram profile
      (FiniteBindingTypes.profileFiniteSupport bobProgram
        (show bobProgram.FiniteBindingTypes from ⟨inferInstance, trivial⟩) profile) config))
  exact fun terminal supported => bob_payoff_bound profile honest config abstract
    alice aliceBound terminal supported

private theorem alice_runFrom (profile : BehavioralProfile program)
    (config : Config Player simpleExpr context) :
    runFrom program profile config =
      (if inactive : Player.alice ∈ config.disqualified then PMF.pure none
        else commitKernel profile (config.view Player.alice) inactive).bind fun choice =>
          runFrom bobProgram (afterCommit profile)
            (commitSuccessor 0 (BoundedPaymentAuction.acceptGuard .alice 0) config choice) := rfl

private theorem commit_state {Γ : SourceCtx Player simpleExpr} {owner : Player}
    {name : VarId} (guard : SourceGuard simpleExpr Γ owner name (.range 0 6))
    (config : Config Player simpleExpr Γ) (active : owner ∉ config.disqualified) (value : Bid) :
    (commitSuccessor name guard config (some (.success value))).state =
      Env.cons (x := name) (τ := .commitment owner (.range 0 6)) (.success value) config.state := by
  change Env.cons (x := name) (τ := .commitment owner (.range 0 6))
    ((if owner ∈ config.disqualified then (none : Option (PublicationResult Bid)) else
      some (.success value)).getD .failure) config.state = _
  rw [ite_eq_right active]
  rfl

private theorem alice_tail_fixed (profile : BehavioralProfile program)
    (honest : ∀ who, Honest program (profile who))
    (bobTruth : profile .bob = truthful .bob)
    (config : Config Player simpleExpr context) (abstract : config.Regular ∅) (value : Bid) :
    runFrom bobProgram (afterCommit profile)
        (commitSuccessor 0 (BoundedPaymentAuction.acceptGuard .alice 0) config
          (some (.success value))) =
      PMF.pure (revealSuccessor 3 (.there .here)
        (revealSuccessor 2 (.there .here)
          (commitSuccessor 1 (BoundedPaymentAuction.acceptGuard .bob 1)
            (commitSuccessor 0 (BoundedPaymentAuction.acceptGuard .alice 0) config
              (some (.success value)))
              (some (.success (values config.state .bob)))) true) true) := by
  have after := abstract.commit (name := 0) (by decide)
    (BoundedPaymentAuction.acceptGuard .alice 0) value
    (accepts_bid .alice 0 config.state value)
  apply bob_runFrom_fixed _ (fun who => (honest who).2) _ after (values config.state .bob)
  change (profile Player.bob).2.1 rfl _ _ = _
  rw [bobTruth]
  rfl

private theorem alice_payoff_bound (profile : BehavioralProfile program)
    (honest : ∀ who, Honest program (profile who))
    (bobTruth : profile .bob = truthful .bob)
    (config : Config Player simpleExpr context) (abstract : config.Regular ∅)
    (terminal : Config Player simpleExpr program.terminalCtx)
    (supported : terminal ∈ (runFrom program profile config).support) :
    terminalPayoff terminal .alice ≤
      surplus (values config.state) (values config.state .alice) (values config.state .bob)
        .alice := by
  have active := abstract.not_disqualified Player.alice
  rw [alice_runFrom, dite_eq_right active, PMF.support_bind] at supported
  obtain ⟨choice, chosen, continued⟩ := Set.mem_iUnion₂.mp supported
  obtain ⟨value, rfl⟩ := (honest Player.alice).1 rfl (config.view Player.alice) active choice chosen
  rw [alice_tail_fixed profile honest bobTruth config abstract value,
    PMF.mem_support_pure_iff] at continued
  subst terminal
  have first := abstract.commit (name := 0) (by decide)
    (BoundedPaymentAuction.acceptGuard .alice 0) value
    (accepts_bid .alice 0 config.state value)
  have second := first.commit (name := 1) (by decide)
    (BoundedPaymentAuction.acceptGuard .bob 1) (values config.state .bob)
    (accepts_bid .bob 1 _ (values config.state .bob))
  rw [reveals_payoff _ second value (values config.state .bob)]
  · exact truthful_alice_payoff_ge (values config.state) value (values config.state .bob)
  · rw [commit_state _ _ (first.not_disqualified Player.bob), Env.cons_get_there,
      commit_state _ _ active, Env.cons_get_here]
  · rw [commit_state _ _ (first.not_disqualified Player.bob), Env.cons_get_here]

private theorem alice_truthful_value (config : Config Player simpleExpr context)
    (abstract : config.Regular ∅) :
    expect (runFrom program truthful config) (fun terminal => terminalPayoff terminal .alice) =
      surplus (values config.state) (values config.state .alice) (values config.state .bob)
        .alice := by
  have active := abstract.not_disqualified Player.alice
  have first := abstract.commit (name := 0) (by decide)
    (BoundedPaymentAuction.acceptGuard .alice 0) (values config.state .alice)
    (accepts_bid .alice 0 config.state (values config.state .alice))
  have second := first.commit (name := 1) (by decide)
    (BoundedPaymentAuction.acceptGuard .bob 1) (values config.state .bob)
    (accepts_bid .bob 1 _ (values config.state .bob))
  rw [alice_runFrom, dite_eq_right active]
  have kernel : commitKernel truthful (config.view Player.alice) active =
      PMF.pure (some (.success (values config.state .alice))) := rfl
  rw [kernel, PMF.pure_bind, alice_tail_fixed truthful truthful_honest rfl config abstract,
    expect_pure]
  apply reveals_payoff _ second (values config.state .alice) (values config.state .bob)
  · rw [commit_state _ _ (first.not_disqualified Player.bob), Env.cons_get_there,
      commit_state _ _ active, Env.cons_get_here]
  · rw [commit_state _ _ (first.not_disqualified Player.bob), Env.cons_get_here]

private theorem alice_continuation_optimal (profile : BehavioralProfile program)
    (honest : ∀ who, Honest program (profile who))
    (bobTruth : profile .bob = truthful .bob)
    (config : Config Player simpleExpr context) (abstract : config.Regular ∅) :
    expect (runFrom program profile config) (fun terminal => terminalPayoff terminal .alice) ≤
      expect (runFrom program truthful config)
        (fun terminal => terminalPayoff terminal .alice) := by
  rw [alice_truthful_value config abstract]
  apply expect_le_const _ _
    (payoffIntegrable_of_finite_support _ _ (runFrom_support_finite _ profile
      (FiniteBindingTypes.profileFiniteSupport _ finiteBindingTypes profile) config))
  exact fun terminal supported => alice_payoff_bound profile honest bobTruth config abstract
    terminal supported

private abbrev openedAliceCtx : SourceCtx Player simpleExpr :=
  (2, .publication (.range 0 6)) :: boundCtx

private abbrev bobRevealProgram : SourceProgram Player simpleExpr openedAliceCtx
    (({1, 0} : Finset VarId).erase 0) :=
  .reveal 3 .bob 1 (by decide) (.there .here) (by decide) <|
  .ret [(.alice, BoundedPaymentAuction.cashExpr 6 .alice (.var 2 (.there .here)) (.var 3 .here)),
    (.bob, BoundedPaymentAuction.cashExpr 6 .bob (.var 2 (.there .here)) (.var 3 .here))]

private theorem bob_reveal_runFrom (profile : BehavioralProfile bobRevealProgram)
    (honest : ∀ who, Honest bobRevealProgram (profile who))
    (config : Config Player simpleExpr openedAliceCtx)
    (abstract : config.Regular (({1, 0} : Finset VarId).erase 0)) :
    runFrom bobRevealProgram profile config =
      PMF.pure (revealSuccessor 3 (.there .here) config true) := by
  have active := abstract.not_disqualified Player.bob
  have kernel : (profile Player.bob).1 rfl (config.view Player.bob) active = PMF.pure true :=
    eq_pure_true_of_false_not_mem ((honest Player.bob).1 rfl (config.view Player.bob) active)
  simp only [bobRevealProgram, runFrom, revealKernel, dite_eq_right active,
    kernel, PMF.pure_bind]

private theorem source_optimal_of_active (prior : PMF (Player → Bid)) (who : Player)
    (profile : BehavioralProfile program) (honest : ∀ actor, Honest program (profile actor))
    (other : ∀ actor, actor ≠ who → profile actor = truthful actor)
    (state : (setup prior).ProtocolState)
    (active : (setup prior).abstractProtocol.active state who)
    (abstract : (setup prior).RegularState state) :
    expect ((setup prior).continuationDistribution profile state)
        (fun terminal => terminalPayoff terminal who) ≤
      expect ((setup prior).continuationDistribution truthful state)
        (fun terminal => terminalPayoff terminal who) := by
  cases who with
  | alice =>
      rcases state with _ | (config | (config | (config | (config | config))))
      · exact active.elim
      · exact alice_continuation_optimal profile honest (other .bob (by decide)) config abstract.1
      · change (if Player.bob ∈ config.disqualified then none else some Player.bob) =
          some Player.alice at active
        split_ifs at active; cases active
      · change expect (runFrom revealProgram (afterCommit (afterCommit profile)) config) _ ≤
          expect (runFrom revealProgram (afterCommit (afterCommit truthful)) config) _
        have leftLaw := reveals_runFrom (afterCommit (afterCommit profile))
          (fun actor => (honest actor).2.2) config abstract.1
        have rightLaw := reveals_runFrom (afterCommit (afterCommit truthful))
          (fun actor => (truthful_honest actor).2.2) config abstract.1
        exact (congrArg (fun law => expect law (fun terminal => terminalPayoff terminal .alice))
          (leftLaw.trans rightLaw.symm)).le
      · change (if Player.bob ∈ config.disqualified then none else some Player.bob) =
          some Player.alice at active
        split_ifs at active; cases active
      · change none = some Player.alice at active
        cases active
  | bob =>
      rcases state with _ | (config | (config | (config | (config | config))))
      · exact active.elim
      · change (if Player.alice ∈ config.disqualified then none else some Player.alice) =
          some Player.bob at active
        split_ifs at active; cases active
      · exact bob_continuation_optimal (afterCommit profile) (fun actor => (honest actor).2)
          config abstract.1
      · change (if Player.alice ∈ config.disqualified then none else some Player.alice) =
          some Player.bob at active
        split_ifs at active; cases active
      · change expect (runFrom bobRevealProgram
            (afterReveal (afterCommit (afterCommit profile))) config) _ ≤
          expect (runFrom bobRevealProgram
            (afterReveal (afterCommit (afterCommit truthful))) config) _
        have leftLaw := bob_reveal_runFrom (afterReveal (afterCommit (afterCommit profile)))
          (fun actor => (honest actor).2.2.2) config abstract.2.1
        have rightLaw := bob_reveal_runFrom (afterReveal (afterCommit (afterCommit truthful)))
          (fun actor => (truthful_honest actor).2.2.2) config abstract.2.1
        exact (congrArg (fun law => expect law (fun terminal => terminalPayoff terminal .bob))
          (leftLaw.trans rightLaw.symm)).le
      · change none = some Player.bob at active
        cases active

private theorem history_comparison (who : Player)
    (site : (setup prior).abstractModel.InformationSite who)
    (history : (setup prior).abstractModel.InformationHistory who site.val)
    (deviation : (setup prior).abstractModel.BehavioralPolicy who) :
    expect ((setup prior).continuationDistribution (sourceProfile prior
      (Profile.update (truthfulProfile prior) who deviation)) history.val.state)
      (fun terminal => utility ((setup prior).parameterOutcome values terminal) who) ≤
    expect ((setup prior).continuationDistribution truthful history.val.state)
      (fun terminal => utility ((setup prior).parameterOutcome values terminal) who) := by
  apply source_optimal_of_active prior who _
    (fun actor => (setup prior).abstractSourceProfile_honest (.values program) _ actor
      fun info choice _ => abstractBid_sent prior info choice)
    ?_ history.val.state
    (InformationModel.InformationSite.active (setup prior).abstractModel site history)
    ((setup prior).regularState_trace (wellFormed prior) history.val.trace)
  intro actor different
  have same : (setup prior).abstractSourceProfile (.values program)
      (Profile.update (truthfulProfile prior) who deviation) actor =
      (setup prior).abstractSourceProfile (.values program) (truthfulProfile prior) actor := by
    funext view
    simp only [Setup.abstractSourceProfile, Profile.update, Function.update_of_ne different]
  have decoded := congrArg
    (fun policy => (((setup prior).behavioralPolicyEquiv (.values program) actor).symm policy).val)
    same
  change sourceProfile prior (Profile.update (truthfulProfile prior) who deviation) actor = _
  exact decoded.trans (congrArg (fun profile => profile actor) (sourceProfile_truthful prior))

def terminalUtility (who : Player) (final : (setup prior).abstractProtocol.History) : ℝ :=
  ((setup prior).terminalConfig? final.state).elim 0
    (fun terminal => utility ((setup prior).parameterOutcome values terminal) who)

private theorem abstract_continuation_value
    (profile : Profile (setup prior).abstractModel.behavioralSignature)
    (history : (setup prior).abstractProtocol.History) (who : Player) :
    expect ((setup prior).abstractModel.runBehavioralTerminalFrom
      (setup prior).abstract_bounded.wellFoundedHistories profile history)
      (terminalUtility prior who) =
    expect ((setup prior).continuationDistribution (sourceProfile prior profile) history.state)
      (fun terminal => utility ((setup prior).parameterOutcome values terminal) who) := by
  let restriction := (setup prior).abstractRestriction (.values program)
  let target := (setup prior).abstractSourceProfile (.values program) profile
  let fuel := instructionCount (setup prior).program + 1
  have enough : (setup prior).protocolRemaining (restriction.history history).state ≤ fuel := by
    have length := (setup prior).protocol_history_length (.values program)
      (restriction.history history).trace
    dsimp only [fuel]
    omega
  have embedding := restriction.runFrom_law profile target
    ((setup prior).abstractSourceProfile_extends (.values program) profile) fuel history
  have read := congrArg (PMF.map fun final => (setup prior).terminalConfig? final.state)
    embedding
  have sourceDistribution := (setup prior).runBehavioralFrom_terminalConfig (.values program) target
      fuel
    (restriction.history history) enough
  have law : ((setup prior).abstractModel.runBehavioralFrom profile fuel history).map
      (fun final => (setup prior).terminalConfig? final.state) =
      ((setup prior).continuationDistribution (sourceProfile prior profile)
        history.state).map some := by
    rw [PMF.map_comp] at read
    exact read.trans sourceDistribution
  rw [(setup prior).abstractModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
    (setup prior).abstract_bounded.wellFoundedHistories (setup prior).abstract_bounded]
  have valued := congrArg (fun law => expect law (fun terminal => terminal.elim 0
    (fun terminal => utility ((setup prior).parameterOutcome values terminal) who))) law
  simp only [expect_map, Option.elim_some, Function.comp_def] at valued
  exact valued

theorem truthfulProfile_rational
    (assessment : (setup prior).abstractModel.BehavioralAssessment)
    (strategy : assessment.strategy = truthfulProfile prior) :
    assessment.IsSequentiallyRational
      (setup prior).abstract_bounded.wellFoundedHistories (terminalUtility prior) := by
  classical
  intro who site
  let context := assessment.continuationContext
    (setup prior).abstract_bounded.wellFoundedHistories site (terminalUtility prior who)
  have runIntegrable (alternative : (setup prior).abstractModel.BehavioralPolicy who) :
      PayoffIntegrable ((assessment.belief who site).bind fun history =>
        (setup prior).abstractModel.runBehavioralTerminalFrom
          (setup prior).abstract_bounded.wellFoundedHistories
          (Profile.update (sig := (setup prior).abstractModel.behavioralSignature)
            assessment.strategy who alternative) history.val)
        (terminalUtility prior who) :=
    payoffIntegrable_of_finite_support _ _ (Set.toFinite _)
  have integrable (alternative : (setup prior).abstractModel.BehavioralPolicy who) :
      context.IntegrableAt alternative := runIntegrable alternative
  have tower (alternative : (setup prior).abstractModel.BehavioralPolicy who) :
      context.value alternative = expect (assessment.belief who site)
        (fun history => expect ((setup prior).abstractModel.runBehavioralTerminalFrom
          (setup prior).abstract_bounded.wellFoundedHistories
          (Profile.update (sig := (setup prior).abstractModel.behavioralSignature)
            assessment.strategy who alternative) history.val)
          (terminalUtility prior who)) := by
    exact expect_bind_tower _ _ _ (runIntegrable alternative)
  apply (Context.isLocallyOptimal_iff_of_integrable
    (integrable (assessment.strategy who))
    (fun alternative _ => integrable alternative)).mpr
  intro deviation _allowed
  rw [tower, tower]
  apply expect_mono ?_
    (payoffIntegrable_of_finite_support _ _ (Set.toFinite _))
    (payoffIntegrable_of_finite_support _ _ (Set.toFinite _))
  intro history _supported
  rw [strategy, Profile.update_eq_self]
  rw [abstract_continuation_value, abstract_continuation_value, sourceProfile_truthful]
  exact history_comparison prior who site history deviation

theorem truthfulAssessment_equilibrium :
    (setup prior).AbstractSequentialEquilibrium values utility (truthfulAssessment prior) :=
  ⟨truthfulProfile_rational prior (truthfulAssessment prior) (truthfulAssessment_strategy prior),
    truthfulAssessment_consistent prior⟩

theorem truthfulAssessment_terminalConfig_distribution :
    ((setup prior).abstractModel.runBehavioral (truthfulAssessment prior).strategy
      (instructionCount program + 1)).map
      (fun final => (setup prior).terminalConfig? final.state) =
        prior.map (fun types => some (finalConfig types (types .alice) (types .bob))) := by
  rw [truthfulAssessment_strategy]
  have same := (setup prior).continuationDistribution_eq_of_abstract_extension (wellFormed prior)
    (.values program) (truthfulProfile prior)
    ((setup prior).abstractSourceProfile (.values program) (truthfulProfile prior))
    ((setup prior).abstractSourceProfile_extends (.values program) (truthfulProfile prior))
    (setup prior).abstractProtocol.initHistory
  change (setup prior).run (sourceProfile prior (truthfulProfile prior)) =
    (setup prior).run ((setup prior).abstractOpeningProfile (truthfulProfile prior)) at same
  rw [sourceProfile_truthful] at same
  have law := (setup prior).abstractOpeningProfile_run (wellFormed prior) (truthfulProfile prior)
  rw [← same, truthful_source_distribution, PMF.map_comp] at law
  exact law

theorem truthfulAssessment_joint_distribution :
    ((setup prior).abstractModel.runBehavioral (truthfulAssessment prior).strategy
      (instructionCount program + 1)).map (fun final =>
        ((setup prior).terminalConfig? final.state, fun who => terminalUtility prior who final)) =
      prior.map (fun types =>
        (some (finalConfig types (types .alice) (types .bob)),
          surplus types (types .alice) (types .bob))) := by
  have valued := congrArg (PMF.map (fun read : Option
      (Config Player simpleExpr program.terminalCtx) => (read, fun who => read.elim 0
        (fun terminal => utility ((setup prior).parameterOutcome values terminal) who))))
    (truthfulAssessment_terminalConfig_distribution prior)
  rw [PMF.map_comp, PMF.map_comp] at valued
  refine valued.trans ?_
  apply map_congr_on_support _
  intro types _
  dsimp only [Function.comp_def, Option.elim_some]
  congr 1
  have retained : initialState program (finalConfig types (types .alice) (types .bob)).state =
      initial types := rfl
  change utility (values (initialState program _), publicOutcome program _) = _
  rw [retained, values_initial, finalConfig_public]
  funext who
  exact utility_successful types _ _ who

end Vegas.Examples.BoundedPrivateValueAuction
