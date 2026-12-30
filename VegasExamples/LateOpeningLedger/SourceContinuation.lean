module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateOpeningLedger.Source
public import GameTheoryExtensions.Protocol.ContinuationHorizon

@[expose] public section

/-! # The answer and forced publication in the actual source protocol -/

noncomputable section

namespace Vegas.Examples.LateOpeningSource

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

def bobBindingChoice (bit : Bool) (answer : Answer) :
    setup.abstractModel.Choice bob (bobBindingSite bit).1 :=
  ⟨some (.commit bob 3 (.range 0 5) (some (.success answer))),
    rfl, some answer, fun _ _ _ => rfl, nofun, rfl⟩

theorem bobBindingChoice_injective (bit : Bool) : Function.Injective (bobBindingChoice bit) := by
  intro first second same
  have actions := congrArg Subtype.val same
  change some (OwnAction.commit bob 3 (BaseTy.range 0 5) (some (.success first)) :
    OwnAction Player simpleExpr) = some (.commit bob 3 (BaseTy.range 0 5) (some (.success second)))
      at actions
  simpa only [Option.some.injEq, OwnAction.commit.injEq, heq_eq_eq, true_and,
    PublicationResult.success.injEq] using actions

theorem bobBindingChoice_surjective (bit : Bool) : Function.Surjective (bobBindingChoice bit) := by
  intro choice
  have allowed := choice.property
  cases value : choice.val with
  | none =>
      rw [value] at allowed
      change some bob ≠ some bob at allowed
      exact (allowed rfl).elim
  | some action =>
      rw [value] at allowed
      obtain ⟨_, _ | answer, _, forced, addressed⟩ := allowed
      · exact absurd ((forced rfl).resolve_left nofun)
          (Set.ne_empty_iff_nonempty.mpr ⟨safe, fun _ => rfl⟩)
      · exact ⟨answer, Subtype.ext (value.trans (congrArg some addressed)).symm⟩

def bobChoiceEquiv (bit : Bool) : Answer ≃ setup.abstractModel.Choice bob (bobBindingSite bit).1 :=
  Equiv.ofBijective (bobBindingChoice bit)
    ⟨bobBindingChoice_injective bit, bobBindingChoice_surjective bit⟩

def bobAnswerDistribution (profile : ∀ who, setup.abstractModel.BehavioralPolicy who) (bit : Bool) :
    PMF Answer := (profile bob (bobBindingSite bit).1).map (bobChoiceEquiv bit).symm

def boundConfig (bit : Bool) (label : Fin 3) (answer : Answer) :=
  commitSuccessor 3 answerGuard
    (revealSuccessor 2 .here (Config.initial (sourceInitial bit label)) true)
    (some (.success answer))

def boundState (bit : Bool) (label : Fin 3) (answer : Answer) : setup.ProtocolState :=
  some (.inr (.inr (.inl (boundConfig bit label answer))))

def finishedState (bit : Bool) (label : Fin 3) (answer : Answer) : setup.ProtocolState :=
  some (.inr (.inr (.inr (revealSuccessor 4 .here (boundConfig bit label answer) true))))

def bindingJoint (answer : Answer) (who : Player) : Option (OwnAction Player simpleExpr) :=
  if who = bob then some (.commit bob 3 (.range 0 5) (some (.success answer))) else none

theorem bindingJointLegal (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractProtocol.Legal (openedState bit label) (bindingJoint answer) := by
  refine ⟨not_false, ?_⟩
  intro who
  fin_cases who
  · change some bob ≠ some alice
    decide
  · exact ⟨rfl, some answer, fun _ _ _ => rfl, nofun, rfl⟩

theorem binding_step (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractProtocol.step (openedState bit label)
      ⟨bindingJoint answer, bindingJointLegal bit label answer⟩ =
      PMF.pure (boundState bit label answer) := by
  change (ProtocolState.step program
    (.inr (.inl (revealSuccessor 2 .here (Config.initial (sourceInitial bit label)) true)))
      (bindingJoint answer)).map some = _
  simp only [ProtocolState.step, program, Sum.elim_inr, Sum.elim_inl,
    bindingJoint, ↓reduceIte, OwnAction.binding_commit, PMF.pure_map]
  rfl

def boundHistory (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractProtocol.History :=
  (openedHistory bit label).extend (target := boundState bit label answer)
    (bindingJointLegal bit label answer) (by
      change boundState bit label answer ∈
        (setup.abstractProtocol.step (openedState bit label)
          ⟨bindingJoint answer, bindingJointLegal bit label answer⟩).support
      rw [binding_step]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)

def publicationJoint (who : Player) : Option (OwnAction Player simpleExpr) :=
  if who = bob then some (.reveal bob 3 true) else none

theorem publicationJointLegal (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractProtocol.Legal (boundState bit label answer) publicationJoint := by
  refine ⟨not_false, ?_⟩
  intro who
  fin_cases who
  · change some bob ≠ some alice
    decide
  · exact ⟨rfl, true, nofun, rfl⟩

theorem publication_step (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractProtocol.step (boundState bit label answer)
      ⟨publicationJoint, publicationJointLegal bit label answer⟩ =
      PMF.pure (finishedState bit label answer) := by
  change (ProtocolState.step program (.inr (.inr (.inl (boundConfig bit label answer))))
    publicationJoint).map some = _
  simp only [ProtocolState.step, program, Sum.elim_inr, Sum.elim_inl, PMF.pure_map]
  rfl

def finishedHistory (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractProtocol.History :=
  (boundHistory bit label answer).extend (target := finishedState bit label answer)
    (publicationJointLegal bit label answer) (by
      change finishedState bit label answer ∈
        (setup.abstractProtocol.step (boundState bit label answer)
          ⟨publicationJoint, publicationJointLegal bit label answer⟩).support
      rw [publication_step]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)

theorem finishedHistory_terminalConfig (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.terminalConfig? (finishedHistory bit label answer).state =
      some (finalConfig bit label true answer true) := by
  rfl

private theorem bob_choice_bound (bit : Bool) (label : Fin 3) (answer : Answer)
    (choice : setup.abstractModel.Choice bob
      (setup.abstractModel.infoOf bob (boundHistory bit label answer).trace)) :
    choice.val = some (.reveal bob 3 true) := by
  have allowed := choice.property
  cases value : choice.val with
  | none =>
      rw [value] at allowed
      change some bob ≠ some bob at allowed
      exact (allowed rfl).elim
  | some action =>
      rw [value] at allowed
      obtain ⟨_, _ | _, must, addressed⟩ := allowed
      · exact nomatch must rfl
      · exact congrArg some addressed

private theorem publication_joint_bound
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who)
    (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractModel.behavioralJoint profile (boundHistory bit label answer).trace
      (publicationJointLegal bit label answer).1 =
      PMF.pure ⟨publicationJoint, publicationJointLegal bit label answer⟩ := by
  classical
  have unique (who : Player)
      (acts : setup.abstractProtocol.active (boundState bit label answer) who) : who = bob := by
    change some bob = some who at acts
    exact (Option.some.inj acts).symm
  rw [setup.abstractModel.behavioralJoint_eq_map_of_at_most_one_active profile
    (boundHistory bit label answer).trace (publicationJointLegal bit label answer).1 bob unique]
  apply pmf_eq_pure_of_support_subset_singleton
  intro draw supported
  rw [PMF.support_map] at supported
  obtain ⟨choice, _, rfl⟩ := supported
  apply Subtype.ext
  funext who
  change setup.abstractProtocol.singletonJoint bob choice.val who = publicationJoint who
  by_cases same : who = bob
  · subst who
    simp only [ExecutionProtocol.singletonJoint, ↓reduceDIte]
    exact bob_choice_bound bit label answer choice
  · simp [ExecutionProtocol.singletonJoint, same, publicationJoint]

theorem publication_round
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who)
    (bit : Bool) (label : Fin 3) (answer : Answer) :
    setup.abstractModel.runBehavioralFrom profile 1 (boundHistory bit label answer) =
      PMF.pure (finishedHistory bit label answer) := by
  rw [setup.abstractModel.runBehavioralFrom_succ_of_not_terminal profile 0
      (publicationJointLegal bit label answer).1,
    publication_joint_bound, PMF.pure_bind]
  apply pmf_eq_pure_of_support_subset_singleton
  intro final supported
  simp only [PMF.support_bindOnSupport, Set.mem_iUnion] at supported
  obtain ⟨target, realized, supported⟩ := supported
  have targetEq : target = finishedState bit label answer :=
    (PMF.mem_support_pure_iff _ _).mp (publication_step bit label answer ▸ realized)
  subst target
  change final ∈ (PMF.pure (finishedHistory bit label answer)).support at supported
  exact (PMF.mem_support_pure_iff _ _).mp supported

private theorem binding_joint_opened
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who)
    (bit : Bool) (label : Fin 3) :
    setup.abstractModel.behavioralJoint profile (openedHistory bit label).trace
      (bindingJointLegal bit label safe).1 =
      (bobAnswerDistribution profile bit).map
        (fun answer => ⟨bindingJoint answer, bindingJointLegal bit label answer⟩) := by
  classical
  have unique (who : Player)
      (acts : setup.abstractProtocol.active (openedState bit label) who) : who = bob := by
    change some bob = some who at acts
    exact (Option.some.inj acts).symm
  have collapse := congrArg (PMF.map Subtype.val)
    (setup.abstractModel.behavioralJoint_eq_map_of_at_most_one_active profile
      (openedHistory bit label).trace (bindingJointLegal bit label safe).1 bob unique)
  simp only [PMF.map_comp] at collapse
  change (setup.abstractModel.behavioralJoint profile (openedHistory bit label).trace
    (bindingJointLegal bit label safe).1).map Subtype.val =
      (profile bob (setup.abstractModel.infoOf bob (openedHistory bit label).trace)).map
        (fun choice => setup.abstractProtocol.singletonJoint bob choice.val) at collapse
  rw [bobBindingInfo_opened] at collapse
  apply pmf_map_injective (f := Subtype.val) Subtype.val_injective
  rw [collapse, PMF.map_comp, bobAnswerDistribution, PMF.map_comp]
  congr 1
  funext choice
  have encoded := congrArg Subtype.val ((bobChoiceEquiv bit).apply_symm_apply choice)
  change some (.commit bob 3 (BaseTy.range 0 5)
    (some (.success ((bobChoiceEquiv bit).symm choice))) : OwnAction Player simpleExpr) = choice.val
      at encoded
  rw [← encoded]
  funext who
  by_cases same : who = bob
  · subst who
    rfl
  · simp [ExecutionProtocol.singletonJoint, same, bindingJoint]

theorem bobContinuation_rounds
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who)
    (bit : Bool) (label : Fin 3) :
    setup.abstractModel.runBehavioralFrom profile 2 (openedHistory bit label) =
      (bobAnswerDistribution profile bit).map (fun answer => finishedHistory bit label answer) := by
  rw [setup.abstractModel.runBehavioralFrom_succ_of_not_terminal profile 1
      (bindingJointLegal bit label safe).1,
    binding_joint_opened, PMF.bind_map]
  change (bobAnswerDistribution profile bit).bind (fun answer =>
    (setup.abstractProtocol.step (openedState bit label)
      ⟨bindingJoint answer, bindingJointLegal bit label answer⟩).bindOnSupport
      (fun target realized => setup.abstractModel.runBehavioralFrom profile 1
        ((openedHistory bit label).extend (bindingJointLegal bit label answer) realized))) = _
  calc
    _ = (bobAnswerDistribution profile bit).bind
        (fun answer => PMF.pure (finishedHistory bit label answer)) := by
      apply bind_congr_on_support
      intro answer _
      apply pmf_eq_pure_of_support_subset_singleton
      intro final supported
      simp only [PMF.support_bindOnSupport, Set.mem_iUnion] at supported
      obtain ⟨target, realized, supported⟩ := supported
      have targetEq : target = boundState bit label answer :=
        (PMF.mem_support_pure_iff _ _).mp (binding_step bit label answer ▸ realized)
      subst target
      change final ∈ (setup.abstractModel.runBehavioralFrom profile 1
        (boundHistory bit label answer)).support at supported
      rw [publication_round] at supported
      exact (PMF.mem_support_pure_iff _ _).mp supported
    _ = _ := PMF.bind_pure_comp _ _

/-- From Bob's binding decision, an arbitrary abstract policy draws its answer
and publishes it. No later strategic choice changes the terminal store. -/
theorem bobContinuation_terminalConfig
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who)
    (bit : Bool) (label : Fin 3) :
    (setup.abstractModel.runBehavioralTerminalFrom
      setup.abstract_bounded.wellFoundedHistories profile (openedHistory bit label)).map
        (fun final => setup.terminalConfig? final.state) =
      (bobAnswerDistribution profile bit).map
        (fun answer => some (finalConfig bit label true answer true)) := by
  rw [setup.abstractModel.runBehavioralTerminalFrom_eq_remaining
    setup.abstract_bounded.wellFoundedHistories profile setup.abstract_bounded]
  change (setup.abstractModel.runBehavioralFrom profile 2 (openedHistory bit label)).map _ = _
  rw [bobContinuation_rounds, PMF.map_comp]
  rfl

/-- The initialized source draws its private parameter once and then draws
Bob's answer from his policy at the observed bit. Both publications are forced. -/
theorem abstractTerminal_histories
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who) :
    setup.abstractModel.runBehavioralTerminalFrom
      setup.abstract_bounded.wellFoundedHistories profile setup.abstractProtocol.initHistory =
      prior.bind (fun parameter => (bobAnswerDistribution profile parameter.1).map
        (fun answer => finishedHistory parameter.1 parameter.2 answer)) := by
  rw [setup.abstractModel.runBehavioralTerminalFrom_initHistory
    setup.abstract_bounded.wellFoundedHistories profile setup.abstract_bounded]
  change setup.abstractModel.runBehavioralFrom profile (2 + 2)
    setup.abstractProtocol.initHistory = _
  rw [setup.abstractModel.runBehavioralFrom_add]
  change (setup.abstractModel.runBehavioral profile 2).bind
    (setup.abstractModel.runBehavioralFrom profile 2) = _
  rw [opening_prefix, PMF.bind_map]
  simp only [Function.comp_def, bobContinuation_rounds]

theorem abstractTerminal_terminalConfig
    (profile : ∀ who, setup.abstractModel.BehavioralPolicy who) :
    (setup.abstractModel.runBehavioralTerminalFrom
      setup.abstract_bounded.wellFoundedHistories profile setup.abstractProtocol.initHistory).map
        (fun final => setup.terminalConfig? final.state) =
      prior.bind (fun parameter => (bobAnswerDistribution profile parameter.1).map
        (fun answer => some (finalConfig parameter.1 parameter.2 true answer true))) := by
  rw [abstractTerminal_histories, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, finishedHistory_terminalConfig]

end Vegas.Examples.LateOpeningSource
