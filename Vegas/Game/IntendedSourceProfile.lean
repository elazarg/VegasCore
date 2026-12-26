module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedPreservation
public import Vegas.Source.Omission
public import Vegas.Source.Honest
public import Vegas.Source.ValueBindingAdmission
public import GameTheory.Protocol.RestrictionProfile
public import GameTheory.Protocol.RestrictionExecution

@[expose] public section

/-! # Intended source choices in a full interface

The same pointwise choice map embeds an intended profile into every commitment
interface. Its decoded policies bind values and disclose at every abstract source
view. The embedding preserves every intended information site directly.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A choice that is not a refusal to disclose. -/
def NotRefusal (choice : Option (OwnAction Player L)) : Prop :=
  ∀ owner name, choice ≠ some (.reveal owner name false)

/-- An intended action never refuses a disclosure. -/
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

/-- A protocol policy that never refuses decodes to a disclosing source policy. -/
theorem BehavioralPolicy.disclosing_fromProtocol {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : CommitmentInterface program) →
    (policy : (view : ProtocolView who program) → PMF
      {action : Option (OwnAction Player L) //
        ProtocolView.menu who program admission view action}) →
    (∀ view, ∀ choice ∈ (policy view).support, NotRefusal choice.1) →
    Disclosing program (BehavioralPolicy.fromProtocol program admission policy)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, admission, policy, opens =>
      disclosing_fromProtocol next admission (fun view => policy (Sum.inr view))
        (fun view => opens (Sum.inr view))
  | _, _, .commit _ _ _ _ next, admission, policy, opens =>
      disclosing_fromProtocol next (fun site => admission (some site))
        (fun view => policy (Sum.inr view)) (fun view => opens (Sum.inr view))
  | _, _, .reveal _ owner name _ _ _ next, admission, policy, opens => by
      refine ⟨fun own view active refused => ?_,
        disclosing_fromProtocol next admission (fun view => policy (Sum.inr view))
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
          obtain ⟨_, disclose, rfl⟩ := legal
          change disclose = false at decision
          subst decision
          exact notRefused owner name rfl

/-- A protocol policy that omits nothing and is supported by intended choices binds a value and
opens, including at abstract views that are not reached by the intended profile. -/
theorem BehavioralPolicy.honest_fromProtocol_of_intended {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : CommitmentInterface program) →
    (policy : (view : ProtocolView who program) → PMF
      {action : Option (OwnAction Player L) //
        ProtocolView.menu who program admission view action}) →
    (∀ view, ∀ choice ∈ (policy view).support,
      ProtocolView.offeredMenu false who program view choice.1 ∧
        ∀ action ∈ choice.1, action.sent ≠ none) →
    Honest program (BehavioralPolicy.fromProtocol program admission policy)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, admission, policy, intended =>
      honest_fromProtocol_of_intended next admission (fun view => policy (Sum.inr view))
        (fun view => intended (Sum.inr view))
  | _, _, .commit _ owner _ _ next, admission, policy, intended => by
      constructor
      · intro own view active choice reached
        obtain ⟨selected, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨legal, sends⟩ := intended (Sum.inl view) selected supported
        cases action : selected.1 with
        | none =>
            simp [ProtocolView.offeredMenu, ProtocolView.actor, action, own, active] at legal
        | some chosen =>
            rw [action] at legal
            obtain ⟨_, _ | value, _, _, rfl⟩ := legal
            · exact absurd rfl (sends _ action)
            · exact ⟨value, by simp⟩
      · exact honest_fromProtocol_of_intended next (fun site => admission (some site))
          (fun view => policy (Sum.inr view)) (fun view => intended (Sum.inr view))
  | _, _, .reveal _ owner name _ _ _ next, admission, policy, intended => by
      constructor
      · intro own view active refused
        obtain ⟨selected, supported, equality⟩ := (PMF.mem_support_map_iff _ _ _).mp refused
        obtain ⟨legal, -⟩ := intended (Sum.inl view) selected supported
        cases action : selected.1 with
        | none =>
            simp [ProtocolView.offeredMenu, ProtocolView.actor, action, own, active] at legal
        | some chosen =>
            rw [action] at legal
            obtain ⟨_, _ | _, must, rfl⟩ := legal
            · exact nomatch must rfl
            · simp [action, OwnAction.disclosure] at equality
      · exact honest_fromProtocol_of_intended next admission
          (fun view => policy (Sum.inr view)) (fun view => intended (Sum.inr view))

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
            by_cases active : who ∉ current.defaulted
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
            by_cases active : who ∉ current.defaulted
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

private theorem BehavioralPolicy.protocolAction_forceDisclose {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (policy : BehavioralPolicy who program) → (view : ProtocolView who program) →
    (policy.forceDisclose program).protocolAction program view =
      (policy.protocolAction program view).map forceOwnReveal
  | _, _, .ret _, policy, view => by simp [protocolAction, PMF.pure_map, forceOwnReveal]
  | _, _, .sample _ _ _ next, policy, view => by
      cases view with
      | inl current => simp [protocolAction, PMF.pure_map, forceOwnReveal]
      | inr later => exact protocolAction_forceDisclose next policy later
  | _, _, .commit _ owner _ _ next, policy, view => by
      cases view with
      | inl current =>
          simp only [protocolAction, forceDisclose, Sum.elim_inl]
          by_cases own : owner = who
          · simp only [dite_eq_left own]
            by_cases active : who ∉ current.defaulted
            · simp only [dite_eq_left active, PMF.map_comp]
              rfl
            · simp [active, PMF.pure_map, forceOwnReveal]
          · simp [own, PMF.pure_map, forceOwnReveal]
      | inr later => exact protocolAction_forceDisclose next policy.2 later
  | _, _, .reveal _ owner _ _ _ _ next, policy, view => by
      cases view with
      | inl current =>
          simp only [protocolAction, forceDisclose, Sum.elim_inl]
          by_cases own : owner = who
          · simp only [dite_eq_left own]
            by_cases active : who ∉ current.defaulted
            · simp only [dite_eq_left active, PMF.pure_map, PMF.map_comp,
                Function.comp_def, forceOwnReveal]
              exact (PMF.map_const _ _).symm
            · simp [active, PMF.pure_map, forceOwnReveal]
          · simp [own, PMF.pure_map, forceOwnReveal]
      | inr later => exact protocolAction_forceDisclose next policy.2 later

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

/-- The intended action law at every abstract source view, in any commitment interface. -/
def intendedSourceProfile (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    Profile (setup.informationModel admission).behavioralSignature :=
  fun who info => (intended who info).map
    ((setup.intendedRestriction admission).choice who info)

theorem intendedSourceProfile_extends (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    (setup.intendedRestriction admission).ExtendsProfile intended
      (setup.intendedSourceProfile admission intended) := by
  intro who site
  rfl

theorem intendedSourceProfile_mem_intendedMenu (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (who : Player) (info : setup.ProtocolView who)
    (choice : (setup.informationModel admission).Choice who info)
    (supported : choice ∈ (setup.intendedSourceProfile admission intended who info).support) :
    choice.1 ∈ setup.intendedMenu who info := by
  obtain ⟨selected, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact selected.2

theorem intendedSourceProfile_notRefusal (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (who : Player) (info : setup.ProtocolView who) :
    ∀ choice ∈ (setup.intendedSourceProfile admission intended who info).support,
      NotRefusal choice.1 := by
  intro choice member
  have legal :=
    setup.intendedSourceProfile_mem_intendedMenu admission intended who info choice member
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

theorem intendedSourceProfile_disclosing (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature) (who : Player) :
    Disclosing setup.program (setup.decodeBehavioralProfile
      admission (setup.intendedSourceProfile admission intended) who) :=
  BehavioralPolicy.disclosing_fromProtocol setup.program _ _
    (fun view => setup.intendedSourceProfile_notRefusal admission intended who (some view))

theorem intendedSourceProfile_honest (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature) (who : Player)
    (sends : ∀ info, ∀ choice ∈ (intended who info).support,
      ∀ action ∈ choice.1, action.sent ≠ none) :
    Honest setup.program (setup.decodeBehavioralProfile
      admission (setup.intendedSourceProfile admission intended) who) :=
  BehavioralPolicy.honest_fromProtocol_of_intended setup.program _ _
    fun view choice member => by
      obtain ⟨selected, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact ⟨selected.2, sends (some view) selected supported⟩

/-- Every intended profile has an extension whose decoded source policies
 disclose at every reveal. -/
theorem exists_disclosing_extension (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    ∃ target : Profile (setup.informationModel admission).behavioralSignature,
      (setup.intendedRestriction admission).ExtendsProfile intended target ∧
        ∀ who, Disclosing setup.program (setup.decodeBehavioralProfile admission target who) :=
  ⟨setup.intendedSourceProfile admission intended,
    setup.intendedSourceProfile_extends admission intended,
    setup.intendedSourceProfile_disclosing admission intended⟩

private theorem submitOwnBinding_of_intendedMenu (who : Player) (info : setup.ProtocolView who)
    (action : Option (OwnAction Player L)) (legal : action ∈ setup.intendedMenu who info)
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

/-- Repair binding omissions in a forfeiture profile without changing its information views. -/
def submittedSourceProfile
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) :
    Profile (setup.informationModel (CommitmentInterface.forfeiture
      setup.program)).behavioralSignature :=
  fun who => setup.toProtocolBehavioralPolicy (CommitmentInterface.forfeiture setup.program) who
    (BehavioralPolicy.submitBindings setup.program
      (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) profile who))
    (BehavioralPolicy.admitted_forfeiture setup.program _)

/-- Encoding and decoding retain the repaired source policy exactly. -/
theorem decodeBehavioralProfile_submittedSourceProfile
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) :
    setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
        (setup.submittedSourceProfile profile) =
      fun who => (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
        profile who).submitBindings setup.program := by
  funext who
  exact congrArg Subtype.val ((setup.behavioralPolicyEquiv
    (CommitmentInterface.forfeiture setup.program) who).symm_apply_apply
      ⟨(setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
        profile who).submitBindings setup.program, BehavioralPolicy.admitted_forfeiture
          setup.program _⟩)

private theorem submittedSourceProfile_map_val
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (who : Player) (info : setup.ProtocolView who) :
    (setup.submittedSourceProfile profile who info).map Subtype.val =
      ((profile who info).map Subtype.val).map submitOwnBinding := by
  let admission := CommitmentInterface.forfeiture setup.program
  let raw := setup.decodeBehavioralProfile admission profile who
  have original : setup.toProtocolBehavioralPolicy admission who raw
      (BehavioralPolicy.admitted_forfeiture setup.program _) = profile who :=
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

/-- At a turn of the intended game a player does something. -/
theorem sent_of_intendedSite (wellFormed : setup.WellFormed) {who : Player}
    (site : setup.intendedModel.InformationSite who)
    (choice : setup.intendedModel.Choice who site.1) :
    ∀ action ∈ choice.1, action.sent ≠ none := by
  obtain ⟨_, ⟨⟨state, trace⟩, rfl⟩, _, other, permitted⟩ := site
  obtain ⟨selected, legal⟩ := choice
  have active := (((setup.intendedModel).menu_adequate who trace (some other)).mp permitted).1
  rintro action rfl
  have offered := (((setup.intendedModel).menu_adequate who trace (some action)).mp legal).2
  cases state with
  | none => exact active.elim
  | some point =>
      exact ProtocolState.sent_of_intended _ point (setup.intendedState_trace wellFormed trace)
        active offered

/-- Binding repair preserves every intended information site of an extending profile. -/
theorem submittedSourceProfile_extends (wellFormed : setup.WellFormed)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended profile) :
    (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended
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
  exact setup.submitOwnBinding_of_intendedMenu who site.1 choice.1 choice.2
    (setup.sent_of_intendedSite wellFormed site choice)

/-- The repaired extension submits at every abstract active binding view. -/
theorem submittedSourceProfile_submits
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) (who : Player) :
    SubmitsBindings setup.program (setup.decodeBehavioralProfile
      (CommitmentInterface.forfeiture setup.program) (setup.submittedSourceProfile profile) who) :=
        by
  rw [setup.decodeBehavioralProfile_submittedSourceProfile]
  exact submitsBindings_submitBindings setup.program _

/-- Binding repair leaves an owner's disclosure discipline intact. -/
theorem submittedSourceProfile_disclosing
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) (who : Player)
    (disclosing : Disclosing setup.program (setup.decodeBehavioralProfile
      (CommitmentInterface.forfeiture setup.program) profile who)) :
    Disclosing setup.program (setup.decodeBehavioralProfile
      (CommitmentInterface.forfeiture setup.program) (setup.submittedSourceProfile profile) who) :=
        by
  rw [setup.decodeBehavioralProfile_submittedSourceProfile]
  exact Disclosing.submitBindings setup.program _ disclosing

private theorem forceOwnReveal_of_intendedMenu (who : Player) (info : setup.ProtocolView who)
    (action : Option (OwnAction Player L)) (legal : action ∈ setup.intendedMenu who info) :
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

/-- Force disclosure throughout a forfeiture-admitted protocol profile. -/
def disclosingSourceProfile
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) :
    Profile (setup.informationModel (CommitmentInterface.forfeiture
      setup.program)).behavioralSignature :=
  fun who => setup.toProtocolBehavioralPolicy (CommitmentInterface.forfeiture setup.program) who
    (BehavioralPolicy.forceDisclose setup.program
      (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) profile who))
    (BehavioralPolicy.admitted_forfeiture setup.program _)

/-- Encoding and decoding retain the forced source policy exactly. -/
theorem decodeBehavioralProfile_disclosingSourceProfile
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) :
    setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
        (setup.disclosingSourceProfile profile) =
      fun who => (setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
        profile who).forceDisclose setup.program := by
  funext who
  exact congrArg Subtype.val ((setup.behavioralPolicyEquiv
    (CommitmentInterface.forfeiture setup.program) who).symm_apply_apply
      ⟨(setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program)
        profile who).forceDisclose setup.program, BehavioralPolicy.admitted_forfeiture
          setup.program _⟩)

private theorem disclosingSourceProfile_map_val
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (who : Player) (info : setup.ProtocolView who) :
    (setup.disclosingSourceProfile profile who info).map Subtype.val =
      ((profile who info).map Subtype.val).map forceOwnReveal := by
  let admission := CommitmentInterface.forfeiture setup.program
  let raw := setup.decodeBehavioralProfile admission profile who
  have original : setup.toProtocolBehavioralPolicy admission who raw
      (BehavioralPolicy.admitted_forfeiture setup.program _) = profile who :=
    (setup.behavioralPolicyEquiv admission who).apply_symm_apply (profile who)
  have observed : (profile who info).map Subtype.val =
      info.elim (PMF.pure none) (raw.protocolAction setup.program) := by
    rw [← original, setup.toProtocolBehavioralPolicy_map_val]
  unfold disclosingSourceProfile
  rw [setup.toProtocolBehavioralPolicy_map_val, observed]
  cases info with
  | none =>
      change PMF.pure (none : Option (OwnAction Player L)) =
        (PMF.pure none).map forceOwnReveal
      rw [PMF.pure_map]
      rfl
  | some view => exact BehavioralPolicy.protocolAction_forceDisclose setup.program raw view

/-- Forcing reveal flags preserves every intended information site. -/
theorem disclosingSourceProfile_extends
    (intended : Profile setup.intendedModel.behavioralSignature)
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature)
    (agrees : (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended profile) :
    (setup.intendedRestriction
      (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended
        (setup.disclosingSourceProfile profile) := by
  intro who site
  apply pmf_map_injective Subtype.val_injective
  rw [setup.disclosingSourceProfile_map_val]
  have original := agrees who site
  rw [original]
  simp only [PMF.map_comp]
  apply map_congr_on_support
  intro choice _supported
  change forceOwnReveal choice.1 = choice.1
  exact setup.forceOwnReveal_of_intendedMenu who site.1 choice.1 choice.2

/-- The forced extension discloses at every abstract active reveal. -/
theorem disclosingSourceProfile_disclosing
    (profile : Profile (setup.informationModel
      (CommitmentInterface.forfeiture setup.program)).behavioralSignature) (who : Player) :
    Disclosing setup.program (setup.decodeBehavioralProfile
      (CommitmentInterface.forfeiture setup.program) (setup.disclosingSourceProfile profile) who) :=
  by
  rw [setup.decodeBehavioralProfile_disclosingSourceProfile]
  exact disclosing_forceDisclose setup.program _

end Setup

end Vegas.SourceProgram

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A supported step of an extending profile from an intended history retains a genuine history. -/
theorem intendedHistory_of_extending_step (setup : Setup (Player := Player) (L := L))
    [Fintype Player] (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target)
    (history : setup.intendedProtocol.History) (after : setup.ProtocolState)
    (selected : after ∈ (setup.behavioralStateStep admission target history.state).support) :
    ∃ next : setup.intendedProtocol.History, next.state = after := by
  classical
  let restriction := setup.intendedRestriction admission
  have stateMap (next : setup.intendedProtocol.History) :
      (restriction.history next).state = next.state := rfl
  have one := restriction.runFrom_law intended target agrees 1 history
  have projected := congrArg (PMF.map History.state) one
  rw [PMF.map_comp, setup.runBehavioralFrom_state admission target 1] at projected
  have states : (setup.intendedModel.runBehavioralFrom intended 1 history).map History.state =
      setup.behavioralStateStep admission target history.state := by
    simpa only [Function.comp_def, stateMap, Function.iterate_one, PMF.pure_bind] using projected
  rw [← states, PMF.mem_support_map_iff] at selected
  obtain ⟨next, _, same⟩ := selected
  exact ⟨next, same⟩

/-- Every supported extending choice at a genuine history comes from an intended choice. -/
theorem intendedChoice_of_extending_support (setup : Setup (Player := Player) (L := L))
    (admission : CommitmentInterface setup.program)
    (intended : Profile setup.intendedModel.behavioralSignature)
    (target : Profile (setup.informationModel admission).behavioralSignature)
    (agrees : (setup.intendedRestriction admission).ExtendsProfile intended target)
    (history : setup.intendedProtocol.History)
    (running : ¬ setup.intendedProtocol.terminal history.state) (who : Player)
    (choice : (setup.informationModel admission).Choice who
      ((setup.informationModel admission).infoOf who
        ((setup.intendedRestriction admission).history history).trace))
    (selected : choice ∈ (target who ((setup.informationModel admission).infoOf who
      ((setup.intendedRestriction admission).history history).trace)).support) :
    ∃ original : setup.intendedModel.Choice who
        (setup.intendedModel.infoOf who history.trace),
      original ∈ (intended who (setup.intendedModel.infoOf who history.trace)).support ∧
        (setup.intendedRestriction admission).choiceAt who history original = choice := by
  rw [(setup.intendedRestriction admission).extends_at_history intended target agrees history
    running who, PMF.mem_support_map_iff] at selected
  exact selected

end Vegas.SourceProgram.Setup
