module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.AbstractPreservation
public import Vegas.Source.Abstract.Omission
public import Vegas.Source.Abstract.Honest
public import Vegas.Source.Choice.ValueBindingAdmission
public import GameTheory.Protocol.RestrictionProfile
public import GameTheory.Protocol.RestrictionExecution

@[expose] public section

/-! # Profiles of the abstract game under every admission rule

The same pointwise choice map embeds a profile of the abstract game into the game with
disqualification under every admission rule. Its decoded policies bind values and attempt every
reveal. The embedding preserves every information site of the abstract game.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A choice that does not withhold. -/
def NotRefusal (choice : Option (OwnAction Player L)) : Prop :=
  ∀ owner name, choice ≠ some (.reveal owner name false)

/-- An action of the abstract game never withholds. -/
theorem ProtocolView.offered_notRefusal (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (view : ProtocolView who program) →
      ∀ action ∈ offered false who program view, NotRefusal (some action)
  | _, _, .ret _, _, _, member => member.elim
  | _, _, .sample _ _ _ next, view, action, member => by
      cases view with
      | inl _ => exact member.elim
      | inr later => exact offered_notRefusal who next later action member
  | _, _, .commit _ _ _ _ next, view, action, member => by
      cases view with
      | inl _ =>
          obtain ⟨_, _, _, rfl⟩ := member
          exact fun _ _ => nofun
      | inr later => exact offered_notRefusal who next later action member
  | _, _, .reveal _ _ _ _ _ _ next, view, action, member => by
      cases view with
      | inl _ =>
          obtain ⟨_ | _, must, rfl⟩ := member
          · exact nomatch must rfl
          · intro other otherName same
            simp at same
      | inr later => exact offered_notRefusal who next later action member

/-- A protocol policy that never refuses decodes to a source policy that attempts every reveal. -/
theorem BehavioralPolicy.attempting_fromProtocol {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : AdmissionRules program) →
    (policy : (view : ProtocolView who program) → PMF
      {action : Option (OwnAction Player L) //
        ProtocolView.menu who program admission view action}) →
    (∀ view, ∀ choice ∈ (policy view).support, NotRefusal choice.1) →
    Attempting program (BehavioralPolicy.fromProtocol program admission policy)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, admission, policy, opens =>
      attempting_fromProtocol next admission (fun view => policy (Sum.inr view))
        (fun view => opens (Sum.inr view))
  | _, _, .commit _ _ _ _ next, admission, policy, opens =>
      attempting_fromProtocol next (fun site => admission (some site))
        (fun view => policy (Sum.inr view)) (fun view => opens (Sum.inr view))
  | _, _, .reveal _ owner name _ _ _ next, admission, policy, opens => by
      refine ⟨fun own view active refused => ?_,
        attempting_fromProtocol next admission (fun view => policy (Sum.inr view))
          (fun view => opens (Sum.inr view))⟩
      obtain ⟨choice, supported, decision⟩ := (PMF.mem_support_map_iff _ _ _).mp refused
      have legal := choice.2
      have notRefused := opens (Sum.inl view) choice supported
      cases selected : choice.1 with
      | none =>
          rw [selected] at legal
          simp [ProtocolView.menu, ProtocolView.actor, own, active] at legal
      | some action =>
          rw [selected] at legal decision notRefused
          obtain ⟨_, attempt, rfl⟩ := legal
          change attempt = false at decision
          subst decision
          exact notRefused owner name rfl

/-- A protocol policy that omits nothing and is supported by choices of the abstract game binds a
value and opens, including at abstract views that are not reached by the abstract profile. -/
theorem BehavioralPolicy.honest_fromProtocol_of_abstract {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : AdmissionRules program) →
    (policy : (view : ProtocolView who program) → PMF
      {action : Option (OwnAction Player L) //
        ProtocolView.menu who program admission view action}) →
    (∀ view, ∀ choice ∈ (policy view).support,
      ProtocolView.offeredMenu false who program view choice.1 ∧
        ∀ action ∈ choice.1, action.sent ≠ none) →
    Honest program (BehavioralPolicy.fromProtocol program admission policy)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, admission, policy, abstract =>
      honest_fromProtocol_of_abstract next admission (fun view => policy (Sum.inr view))
        (fun view => abstract (Sum.inr view))
  | _, _, .commit _ owner _ _ next, admission, policy, abstract => by
      constructor
      · intro own view active choice reached
        obtain ⟨selected, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨legal, sends⟩ := abstract (Sum.inl view) selected supported
        cases action : selected.1 with
        | none =>
            simp [ProtocolView.offeredMenu, ProtocolView.actor, action, own, active] at legal
        | some chosen =>
            rw [action] at legal
            obtain ⟨_, _ | value, _, _, rfl⟩ := legal
            · exact absurd rfl (sends _ action)
            · exact ⟨value, by simp⟩
      · exact honest_fromProtocol_of_abstract next (fun site => admission (some site))
          (fun view => policy (Sum.inr view)) (fun view => abstract (Sum.inr view))
  | _, _, .reveal _ owner name _ _ _ next, admission, policy, abstract => by
      constructor
      · intro own view active refused
        obtain ⟨selected, supported, equality⟩ := (PMF.mem_support_map_iff _ _ _).mp refused
        obtain ⟨legal, -⟩ := abstract (Sum.inl view) selected supported
        cases action : selected.1 with
        | none =>
            simp [ProtocolView.offeredMenu, ProtocolView.actor, action, own, active] at legal
        | some chosen =>
            rw [action] at legal
            obtain ⟨_, _ | _, must, rfl⟩ := legal
            · exact nomatch must rfl
            · simp [action, OwnAction.attempt] at equality
      · exact honest_fromProtocol_of_abstract next admission
          (fun view => policy (Sum.inr view)) (fun view => abstract (Sum.inr view))

/-- Repair the binding part of a recorded own action, retaining its identity. -/
private def submitOwnBinding : Option (OwnAction Player L) → Option (OwnAction Player L)
  | some (.commit owner name payload choice) =>
      some (.commit owner name payload (some (choice.getD .failure)))
  | action => action

private theorem BehavioralPolicy.protocolAction_submitBindings {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (policy : BehavioralPolicy who program) → (view : ProtocolView who program) →
    (policy.submitBindings program).protocolAction program view =
      (policy.protocolAction program view).map submitOwnBinding
  | _, _, .ret _, policy, view => by simp [protocolAction, PMF.pure_map, submitOwnBinding]
  | _, _, .sample _ _ _ next, policy, view => by
      cases view with
      | inl current => simp [protocolAction, PMF.pure_map, submitOwnBinding]
      | inr later => exact protocolAction_submitBindings next policy later
  | _, _, .commit _ owner _ _ next, policy, view => by
      cases view with
      | inl current =>
          simp only [protocolAction, submitBindings, Sum.elim_inl]
          by_cases own : owner = who
          · simp only [dite_eq_left own]
            by_cases active : who ∉ current.disqualified
            · simp only [dite_eq_left active, PMF.map_comp]
              rfl
            · simp [active, PMF.pure_map, submitOwnBinding]
          · simp [own, PMF.pure_map, submitOwnBinding]
      | inr later => exact protocolAction_submitBindings next policy.2 later
  | _, _, .reveal _ owner _ _ _ _ next, policy, view => by
      cases view with
      | inl current =>
          simp only [protocolAction, submitBindings, Sum.elim_inl]
          by_cases own : owner = who
          · simp only [dite_eq_left own]
            by_cases active : who ∉ current.disqualified
            · simp only [dite_eq_left active, PMF.map_comp]
              rfl
            · simp [active, PMF.pure_map, submitOwnBinding]
          · simp [own, PMF.pure_map, submitOwnBinding]
      | inr later => exact protocolAction_submitBindings next policy.2 later

private theorem submitOwnBinding_of_offered (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (view : ProtocolView who program) →
      ∀ action ∈ ProtocolView.offered false who program view, action.sent ≠ none →
        submitOwnBinding (some action) = some action
  | _, _, .ret _, _, _, member, _ => member.elim
  | _, _, .sample _ _ _ next, view, action, member, sends => by
      cases view with
      | inl _ => exact member.elim
      | inr later => exact submitOwnBinding_of_offered who next later action member sends
  | _, _, .commit _ _ _ _ next, view, action, member, sends => by
      cases view with
      | inl current =>
          obtain ⟨_ | value, _, _, rfl⟩ := member
          · exact (sends rfl).elim
          · rfl
      | inr later => exact submitOwnBinding_of_offered who next later action member sends
  | _, _, .reveal _ _ _ _ _ _ next, view, action, member, sends => by
      cases view with
      | inl current =>
          obtain ⟨_, _, rfl⟩ := member
          rfl
      | inr later => exact submitOwnBinding_of_offered who next later action member sends

/-- Force only the reveal flag of a recorded own action. -/
private def forceOwnReveal : Option (OwnAction Player L) → Option (OwnAction Player L)
  | some (.reveal owner name _) => some (.reveal owner name true)
  | action => action

private theorem BehavioralPolicy.protocolAction_forceAttempt {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (policy : BehavioralPolicy who program) → (view : ProtocolView who program) →
    (policy.forceAttempt program).protocolAction program view =
      (policy.protocolAction program view).map forceOwnReveal
  | _, _, .ret _, policy, view => by simp [protocolAction, PMF.pure_map, forceOwnReveal]
  | _, _, .sample _ _ _ next, policy, view => by
      cases view with
      | inl current => simp [protocolAction, PMF.pure_map, forceOwnReveal]
      | inr later => exact protocolAction_forceAttempt next policy later
  | _, _, .commit _ owner _ _ next, policy, view => by
      cases view with
      | inl current =>
          simp only [protocolAction, forceAttempt, Sum.elim_inl]
          by_cases own : owner = who
          · simp only [dite_eq_left own]
            by_cases active : who ∉ current.disqualified
            · simp only [dite_eq_left active, PMF.map_comp]
              rfl
            · simp [active, PMF.pure_map, forceOwnReveal]
          · simp [own, PMF.pure_map, forceOwnReveal]
      | inr later => exact protocolAction_forceAttempt next policy.2 later
  | _, _, .reveal _ owner _ _ _ _ next, policy, view => by
      cases view with
      | inl current =>
          simp only [protocolAction, forceAttempt, Sum.elim_inl]
          by_cases own : owner = who
          · simp only [dite_eq_left own]
            by_cases active : who ∉ current.disqualified
            · simp only [dite_eq_left active, PMF.pure_map, PMF.map_comp,
                Function.comp_def, forceOwnReveal]
              exact (PMF.map_const _ _).symm
            · simp [active, PMF.pure_map, forceOwnReveal]
          · simp [own, PMF.pure_map, forceOwnReveal]
      | inr later => exact protocolAction_forceAttempt next policy.2 later

private theorem forceOwnReveal_of_offered (who : Player) :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (view : ProtocolView who program) →
      ∀ action ∈ ProtocolView.offered false who program view,
        forceOwnReveal (some action) = some action
  | _, _, .ret _, _, _, member => member.elim
  | _, _, .sample _ _ _ next, view, action, member => by
      cases view with
      | inl _ => exact member.elim
      | inr later => exact forceOwnReveal_of_offered who next later action member
  | _, _, .commit _ _ _ _ next, view, action, member => by
      cases view with
      | inl current =>
          obtain ⟨_, _, _, rfl⟩ := member
          rfl
      | inr later => exact forceOwnReveal_of_offered who next later action member
  | _, _, .reveal _ _ _ _ _ _ next, view, action, member => by
      cases view with
      | inl current =>
          obtain ⟨_ | _, must, rfl⟩ := member
          · exact nomatch must rfl
          · rfl
      | inr later => exact forceOwnReveal_of_offered who next later action member

namespace Setup

variable (setup : Setup (Player := Player) (L := L))

/-- The action law of the abstract game at each of its views, under any admission rule. -/
def abstractSourceProfile (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature) :
    Profile (setup.disqualificationModel admission).behavioralSignature :=
  fun who info => (abstract who info).map
    ((setup.abstractRestriction admission).choice who info)

theorem abstractSourceProfile_extends (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature) :
    (setup.abstractRestriction admission).ExtendsProfile abstract
      (setup.abstractSourceProfile admission abstract) := by
  intro who site
  rfl

theorem abstractSourceProfile_mem_abstractMenu (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (who : Player) (info : setup.ProtocolView who)
    (choice : (setup.disqualificationModel admission).Choice who info)
    (supported : choice ∈ (setup.abstractSourceProfile admission abstract who info).support) :
    choice.1 ∈ setup.abstractMenu who info := by
  obtain ⟨selected, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact selected.2

theorem abstractSourceProfile_notRefusal (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (who : Player) (info : setup.ProtocolView who) :
    ∀ choice ∈ (setup.abstractSourceProfile admission abstract who info).support,
      NotRefusal choice.1 := by
  intro choice member
  have legal :=
    setup.abstractSourceProfile_mem_abstractMenu admission abstract who info choice member
  cases info with
  | none =>
      change choice.1 = none at legal
      rw [legal]
      exact fun _ _ => nofun
  | some view =>
      change ProtocolView.offeredMenu false who setup.program view choice.1 at legal
      cases chosen : choice.1 with
      | none => exact fun _ _ => nofun
      | some action =>
          rw [chosen] at legal
          exact ProtocolView.offered_notRefusal who setup.program view action legal.2

theorem abstractSourceProfile_attempting (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature) (who : Player) :
    Attempting setup.program (setup.decodeBehavioralProfile
      admission (setup.abstractSourceProfile admission abstract) who) :=
  BehavioralPolicy.attempting_fromProtocol setup.program _ _
    (fun view => setup.abstractSourceProfile_notRefusal admission abstract who (some view))

theorem abstractSourceProfile_honest (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature) (who : Player)
    (sends : ∀ info, ∀ choice ∈ (abstract who info).support,
      ∀ action ∈ choice.1, action.sent ≠ none) :
    Honest setup.program (setup.decodeBehavioralProfile
      admission (setup.abstractSourceProfile admission abstract) who) :=
  BehavioralPolicy.honest_fromProtocol_of_abstract setup.program _ _
    fun view choice member => by
      obtain ⟨selected, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact ⟨selected.2, sends (some view) selected supported⟩

/-- Every abstract profile has an extension whose decoded source policies
 attempt at every reveal. -/
theorem exists_attempting_extension (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature) :
    ∃ target : Profile (setup.disqualificationModel admission).behavioralSignature,
      (setup.abstractRestriction admission).ExtendsProfile abstract target ∧
        ∀ who, Attempting setup.program (setup.decodeBehavioralProfile admission target who) :=
  ⟨setup.abstractSourceProfile admission abstract,
    setup.abstractSourceProfile_extends admission abstract,
    setup.abstractSourceProfile_attempting admission abstract⟩

private theorem submitOwnBinding_of_abstractMenu (who : Player) (info : setup.ProtocolView who)
    (action : Option (OwnAction Player L)) (legal : action ∈ setup.abstractMenu who info)
    (sends : ∀ selected ∈ action, selected.sent ≠ none) : submitOwnBinding action = action := by
  cases info with
  | none =>
      change action = none at legal
      rw [legal]
      rfl
  | some view =>
      change ProtocolView.offeredMenu false who setup.program view action at legal
      cases chosen : action with
      | none => rfl
      | some chosenAction =>
          rw [chosen] at legal
          exact submitOwnBinding_of_offered who setup.program view chosenAction legal.2
            (sends _ chosen)

/-- Repair binding omissions in a profile under the full rule without changing its information
views. -/
def submittedSourceProfile
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) :
    Profile (setup.disqualificationModel (AdmissionRules.full
      setup.program)).behavioralSignature :=
  fun who => setup.toProtocolBehavioralPolicy (AdmissionRules.full setup.program) who
    (BehavioralPolicy.submitBindings setup.program
      (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) profile who))
    (BehavioralPolicy.admitted_full setup.program _)

/-- Encoding and decoding retain the repaired source policy exactly. -/
theorem decodeBehavioralProfile_submittedSourceProfile
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) :
    setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
        (setup.submittedSourceProfile profile) =
      fun who => (setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
        profile who).submitBindings setup.program := by
  funext who
  exact congrArg Subtype.val ((setup.behavioralPolicyEquiv
    (AdmissionRules.full setup.program) who).symm_apply_apply
      ⟨(setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
        profile who).submitBindings setup.program, BehavioralPolicy.admitted_full
          setup.program _⟩)

private theorem submittedSourceProfile_map_val
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (who : Player) (info : setup.ProtocolView who) :
    (setup.submittedSourceProfile profile who info).map Subtype.val =
      ((profile who info).map Subtype.val).map submitOwnBinding := by
  let admission := AdmissionRules.full setup.program
  let raw := setup.decodeBehavioralProfile admission profile who
  have original : setup.toProtocolBehavioralPolicy admission who raw
      (BehavioralPolicy.admitted_full setup.program _) = profile who :=
    (setup.behavioralPolicyEquiv admission who).apply_symm_apply (profile who)
  have observed : (profile who info).map Subtype.val =
      info.elim (PMF.pure none) (raw.protocolAction setup.program) := by
    rw [← original, setup.toProtocolBehavioralPolicy_map_val]
  unfold submittedSourceProfile
  rw [setup.toProtocolBehavioralPolicy_map_val, observed]
  cases info with
  | none =>
      change PMF.pure (none : Option (OwnAction Player L)) =
        (PMF.pure none).map submitOwnBinding
      rw [PMF.pure_map]
      rfl
  | some view => exact BehavioralPolicy.protocolAction_submitBindings setup.program raw view

/-- At a turn of the abstract game a player does something. -/
theorem sent_of_abstractSite (wellFormed : setup.WellFormed) {who : Player}
    (site : setup.abstractModel.InformationSite who)
    (choice : setup.abstractModel.Choice who site.1) :
    ∀ action ∈ choice.1, action.sent ≠ none := by
  obtain ⟨_, ⟨⟨state, trace⟩, rfl⟩, _, other, permitted⟩ := site
  obtain ⟨selected, legal⟩ := choice
  have active := (((setup.abstractModel).menu_adequate who trace (some other)).mp permitted).1
  rintro action rfl
  have offered := (((setup.abstractModel).menu_adequate who trace (some action)).mp legal).2
  cases state with
  | none => exact active.elim
  | some point =>
      exact ProtocolState.sent_of_regular _ point (setup.regularState_trace wellFormed trace)
        active offered

/-- Binding repair preserves every information site of the abstract game of an extending profile. -/
theorem submittedSourceProfile_extends (wellFormed : setup.WellFormed)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (agrees : (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract profile) :
    (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract
        (setup.submittedSourceProfile profile) := by
  intro who site
  apply pmf_map_injective Subtype.val_injective
  rw [setup.submittedSourceProfile_map_val]
  have original := agrees who site
  rw [original]
  simp only [PMF.map_comp]
  apply map_congr_on_support
  intro choice _supported
  change submitOwnBinding choice.1 = choice.1
  exact setup.submitOwnBinding_of_abstractMenu who site.1 choice.1 choice.2
    (setup.sent_of_abstractSite wellFormed site choice)

/-- The repaired extension submits a binding at every view of an active owner. -/
theorem submittedSourceProfile_submits
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) (who : Player) :
    SubmitsBindings setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) (setup.submittedSourceProfile profile) who) :=
        by
  rw [setup.decodeBehavioralProfile_submittedSourceProfile]
  exact submitsBindings_submitBindings setup.program _

/-- Binding repair leaves an owner's attempts intact. -/
theorem submittedSourceProfile_attempting
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) (who : Player)
    (attempting : Attempting setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) profile who)) :
    Attempting setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) (setup.submittedSourceProfile profile) who) :=
        by
  rw [setup.decodeBehavioralProfile_submittedSourceProfile]
  exact Attempting.submitBindings setup.program _ attempting

private theorem forceOwnReveal_of_abstractMenu (who : Player) (info : setup.ProtocolView who)
    (action : Option (OwnAction Player L)) (legal : action ∈ setup.abstractMenu who info) :
    forceOwnReveal action = action := by
  cases info with
  | none =>
      change action = none at legal
      rw [legal]
      rfl
  | some view =>
      change ProtocolView.offeredMenu false who setup.program view action at legal
      cases chosen : action with
      | none => rfl
      | some chosenAction =>
          rw [chosen] at legal
          exact forceOwnReveal_of_offered who setup.program view chosenAction legal.2

/-- Force every attempt in a protocol profile under the full rule. -/
def attemptingSourceProfile
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) :
    Profile (setup.disqualificationModel (AdmissionRules.full
      setup.program)).behavioralSignature :=
  fun who => setup.toProtocolBehavioralPolicy (AdmissionRules.full setup.program) who
    (BehavioralPolicy.forceAttempt setup.program
      (setup.decodeBehavioralProfile (AdmissionRules.full setup.program) profile who))
    (BehavioralPolicy.admitted_full setup.program _)

/-- Encoding and decoding retain the forced source policy exactly. -/
theorem decodeBehavioralProfile_attemptingSourceProfile
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) :
    setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
        (setup.attemptingSourceProfile profile) =
      fun who => (setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
        profile who).forceAttempt setup.program := by
  funext who
  exact congrArg Subtype.val ((setup.behavioralPolicyEquiv
    (AdmissionRules.full setup.program) who).symm_apply_apply
      ⟨(setup.decodeBehavioralProfile (AdmissionRules.full setup.program)
        profile who).forceAttempt setup.program, BehavioralPolicy.admitted_full
          setup.program _⟩)

private theorem attemptingSourceProfile_map_val
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (who : Player) (info : setup.ProtocolView who) :
    (setup.attemptingSourceProfile profile who info).map Subtype.val =
      ((profile who info).map Subtype.val).map forceOwnReveal := by
  let admission := AdmissionRules.full setup.program
  let raw := setup.decodeBehavioralProfile admission profile who
  have original : setup.toProtocolBehavioralPolicy admission who raw
      (BehavioralPolicy.admitted_full setup.program _) = profile who :=
    (setup.behavioralPolicyEquiv admission who).apply_symm_apply (profile who)
  have observed : (profile who info).map Subtype.val =
      info.elim (PMF.pure none) (raw.protocolAction setup.program) := by
    rw [← original, setup.toProtocolBehavioralPolicy_map_val]
  unfold attemptingSourceProfile
  rw [setup.toProtocolBehavioralPolicy_map_val, observed]
  cases info with
  | none =>
      change PMF.pure (none : Option (OwnAction Player L)) =
        (PMF.pure none).map forceOwnReveal
      rw [PMF.pure_map]
      rfl
  | some view => exact BehavioralPolicy.protocolAction_forceAttempt setup.program raw view

/-- Forcing reveal flags preserves every information site of the abstract game. -/
theorem attemptingSourceProfile_extends
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature)
    (agrees : (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract profile) :
    (setup.abstractRestriction
      (AdmissionRules.full setup.program)).ExtendsProfile abstract
        (setup.attemptingSourceProfile profile) := by
  intro who site
  apply pmf_map_injective Subtype.val_injective
  rw [setup.attemptingSourceProfile_map_val]
  have original := agrees who site
  rw [original]
  simp only [PMF.map_comp]
  apply map_congr_on_support
  intro choice _supported
  change forceOwnReveal choice.1 = choice.1
  exact setup.forceOwnReveal_of_abstractMenu who site.1 choice.1 choice.2

/-- The forced extension attempts every reveal at every view of an active owner. -/
theorem attemptingSourceProfile_attempting
    (profile : Profile (setup.disqualificationModel
      (AdmissionRules.full setup.program)).behavioralSignature) (who : Player) :
    Attempting setup.program (setup.decodeBehavioralProfile
      (AdmissionRules.full setup.program) (setup.attemptingSourceProfile profile) who) :=
  by
  rw [setup.decodeBehavioralProfile_attemptingSourceProfile]
  exact attempting_forceAttempt setup.program _

end Setup

end Vegas.SourceProgram

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A supported step of an extending profile from an abstract history retains a genuine history. -/
theorem abstractHistory_of_extending_step (setup : Setup (Player := Player) (L := L))
    [Fintype Player] (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target)
    (history : setup.abstractProtocol.History) (after : setup.ProtocolState)
    (selected : after ∈ (setup.behavioralStateStep admission target history.state).support) :
    ∃ next : setup.abstractProtocol.History, next.state = after := by
  classical
  let restriction := setup.abstractRestriction admission
  have stateMap (next : setup.abstractProtocol.History) :
      (restriction.history next).state = next.state := rfl
  have one := restriction.runFrom_law abstract target agrees 1 history
  have projected := congrArg (PMF.map History.state) one
  rw [PMF.map_comp, setup.runBehavioralFrom_state admission target 1] at projected
  have states : (setup.abstractModel.runBehavioralFrom abstract 1 history).map History.state =
      setup.behavioralStateStep admission target history.state := by
    simpa only [Function.comp_def, stateMap, Function.iterate_one, PMF.pure_bind] using projected
  rw [← states, PMF.mem_support_map_iff] at selected
  obtain ⟨next, _, same⟩ := selected
  exact ⟨next, same⟩

end Vegas.SourceProgram.Setup
