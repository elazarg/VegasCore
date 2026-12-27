module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Intended.FailureChoice
public import Vegas.Source.Intended.Game
public import Vegas.Source.Protocol.PublicState

@[expose] public section

/-! # Players who follow the rules or omit an action

If players may only follow the rules of a program or omit an action, then every disclosure opens a
value. So a player fails exactly if it omits a commitment or a disclosure
(`Vegas.SourceProgram.ProtocolState.sound_step`). The later turns of a player who has failed are
skipped (`Vegas.SourceProgram.ProtocolState.step_of_skips`).
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- An offered action that omits nothing is offered without omissions too. -/
theorem ProtocolView.offered_false_of_sent {omits : Bool} {who : Player}
    {action : OwnAction Player L} (sends : action.sent ≠ none) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (view : ProtocolView who program) →
      action ∈ offered omits who program view → action ∈ offered false who program view
  | _, _, .ret _, _, member => member.elim
  | _, _, .sample _ _ _ next, view, member => by
      cases view with
      | inl _ => exact member.elim
      | inr later => exact offered_false_of_sent sends next later member
  | _, _, .commit _ _ _ _ next, view, member => by
      cases view with
      | inl _ =>
          obtain ⟨_ | value, follows, _, rfl⟩ := member
          · exact (sends rfl).elim
          · exact ⟨some value, follows, nofun, rfl⟩
      | inr later => exact offered_false_of_sent sends next later member
  | _, _, .reveal _ _ _ _ _ _ next, view, member => by
      cases view with
      | inl _ =>
          obtain ⟨_ | _, _, rfl⟩ := member
          · exact (sends rfl).elim
          · exact ⟨true, nofun, rfl⟩
      | inr later => exact offered_false_of_sent sends next later member

/-- **The rules never force a player to fail.** If players may not omit actions, then a player whose
turn the game reaches does something. -/
theorem ProtocolState.sent_of_intended {who : Player} {action : OwnAction Player L} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} → (program : SourceProgram Player L Γ O) →
    (state : ProtocolState program) → Intended program state →
    ProtocolView.actor who program (observe who program state) = some who →
    action ∈ ProtocolView.offered false who program (observe who program state) →
      action.sent ≠ none
  | _, _, .ret _, _, _, _, member => member.elim
  | _, _, .sample _ _ _ next, state, intended, acts, member => by
      cases state with
      | inl _ => exact member.elim
      | inr rest => exact sent_of_intended next rest intended acts member
  | _, _, .commit _ owner _ _ next, state, intended, acts, member => by
      cases state with
      | inl config =>
          have own : owner = who := by
            simpa [ProtocolView.actor, observe, intended.1.not_disqualified owner] using acts
          subst own
          obtain ⟨_ | value, _, forced, rfl⟩ := member
          · exact absurd ((forced rfl).resolve_left nofun) (predictedValues_ne_empty intended.2.1)
          · exact nofun
      | inr rest => exact sent_of_intended next rest intended acts member
  | _, _, .reveal _ _ _ _ _ _ next, state, intended, acts, member => by
      cases state with
      | inl _ =>
          obtain ⟨_ | _, must, rfl⟩ := member
          · exact nomatch must rfl
          · exact nofun
      | inr rest => exact sent_of_intended next rest intended.2 acts member

namespace Config

variable {Γ : SourceCtx Player L} {unresolved : Finset VarId}

/-- Every player that has not failed can open what it committed. -/
def Sound (unresolved : Finset VarId) (config : Config Player L Γ) : Prop :=
  ∀ who, who ∉ config.disqualified → config.IntendedFor who unresolved

variable {config : Config Player L Γ} {name : VarId} {owner : Player} {payload : L.Ty}

omit [IExpr.ResultTypes L] in
theorem Sound.commit (sound : config.Sound unresolved) (fresh : name ∉ Γ.map Prod.fst)
    {guard : SourceGuard L Γ owner name payload}
    {choice : Option (L.Val payload)}
    (follows : ∀ value ∈ choice, guard.predicts (sourceObserve owner config.state) value = true) :
    (commitSuccessor name guard config (choice.map .success)).Sound (insert name unresolved) := by
  intro who active
  have before := sound who fun gone => active (commitSuccessor_disqualified_mono _ _ _ _ gone)
  by_cases own : owner = who
  · subst own
    match choice with
    | none =>
        rw [Option.map_none, commitSuccessor_disqualified_of_omission] at active
        exact absurd (Finset.mem_insert_self _ _) active
    | some value => exact before.commit_own fresh guard value (follows value rfl)
  · exact before.commit_other fresh guard own _

omit [IExpr.ResultTypes L] in
theorem Sound.reveal {published : VarId} (sound : config.Sound unresolved)
    (fresh : published ∉ Γ.map Prod.fst) (source : HasVar Γ name (.commitment owner payload))
    (disclose : Bool) :
    (revealSuccessor published source config disclose).Sound (unresolved.erase name) := by
  intro who active
  have before := sound who fun gone => active (revealSuccessor_disqualified_mono _ _ _ _ gone)
  by_cases own : owner = who
  · subst own
    cases disclose with
    | false =>
        rw [revealSuccessor_disqualified_of_withholding] at active
        exact absurd (Finset.mem_insert_self _ _) active
    | true => exact (before.reveal_own fresh source).1
  · exact before.reveal_other fresh source own disclose

omit [IExpr.ResultTypes L] in
/-- A disclosure succeeds. -/
theorem Sound.disqualified_reveal {published : VarId} (sound : config.Sound unresolved)
    (fresh : published ∉ Γ.map Prod.fst) (source : HasVar Γ name (.commitment owner payload))
    (active : owner ∉ config.disqualified) :
    (revealSuccessor published source config true).disqualified = config.disqualified := by
  obtain ⟨-, value, opened⟩ := (sound owner active).reveal_own fresh source
  unfold Config.disqualified
  rw [revealSuccessor_disqualifications, opened]
  simp [PublicationResult.isFailure]

end Config

namespace ProtocolState

/-- Every player that has not failed can open what it committed. -/
def Sound {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (state : ProtocolState program) : Prop :=
  ∀ who, who ∉ disqualified program state → IntendedFor who program state

theorem sound_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) {config : Config Player L Γ} (sound : config.Sound O) :
    Sound program (entry program config) := fun who active =>
  intendedFor_entry program config (sound who (by rwa [disqualified_entry] at active))

/-- **A player fails exactly if it omits an action.** Otherwise it can still open what it
committed. -/
theorem sound_step {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {before after : ProtocolState program}
    {joint : Player → Option (OwnAction Player L)}
    (legal : ∀ who, ProtocolView.offeredMenu true who program (observe who program before)
      (joint who))
    (sound : Sound program before) (reached : after ∈ (step program before joint).support) :
    Sound program after ∧ ∀ who, who ∈ disqualified program after ↔
      who ∈ disqualified program before ∨ ∃ action, joint who = some action ∧ action.sent = none :=
        by
  have idle {Γ : SourceCtx Player L} {O : Finset VarId}
      {program : SourceProgram Player L Γ O} {who : Player} {view : ProtocolView who program}
      (legal : ProtocolView.offeredMenu true who program view (joint who))
      (idle : ProtocolView.actor who program view ≠ some who) :
      ¬ ∃ action, joint who = some action ∧ action.sent = none := by
    rintro ⟨_, chosen, _⟩
    rw [chosen] at legal
    exact idle legal.1
  have joins {gone after : Finset Player} {owner : Player}
      (only : ∀ who, who ≠ owner → ¬ ∃ action, joint who = some action ∧ action.sent = none)
      (own : owner ∈ after ↔
        owner ∈ gone ∨ ∃ action, joint owner = some action ∧ action.sent = none)
      (others : ∀ who, who ≠ owner → (who ∈ after ↔ who ∈ gone)) (who : Player) :
      who ∈ after ↔ who ∈ gone ∨ ∃ action, joint who = some action ∧ action.sent = none := by
    by_cases same : who = owner
    · exact same ▸ own
    · exact (others who same).trans (or_iff_left (only who same)).symm
  induction program with
  | ret =>
      rw [(PMF.mem_support_pure_iff _ _).mp reached]
      exact ⟨sound, fun who => (or_iff_left (idle (legal who) nofun)).symm⟩
  | sample name fresh _ next ih =>
      cases before with
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ih legal sound possible
      | inl config =>
          obtain ⟨value, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          refine ⟨sound_entry next fun who active => (sound who ?_).sample fresh value,
            fun who => ?_⟩
          · rwa [sampleSuccessor_disqualified] at active
          · refine Iff.trans ?_ (or_iff_left (idle (legal who) nofun)).symm
            change who ∈ disqualified next _ ↔ who ∈ config.disqualified
            rw [disqualified_entry, sampleSuccessor_disqualified]
  | commit name owner fresh guard next ih =>
      cases before with
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ih legal sound possible
      | inl config =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached]
          have only (who : Player) (other : who ≠ owner) := idle (legal who) (by
            change (if owner ∈ config.disqualified then none else some owner) ≠ some who
            split_ifs
            · nofun
            · exact fun same => other (Option.some.inj same).symm)
          have own := legal owner
          change (∀ who, _) ∧ ∀ who, who ∈ disqualified next (entry next _) ↔
            who ∈ config.disqualified ∨ _
          simp only [disqualified_entry]
          cases chosen : joint owner with
          | none =>
              rw [chosen] at own
              have gone : owner ∈ config.disqualified := by
                by_contra active
                exact own (ite_eq_right active)
              have nothing (payload : L.Ty) :
                  OwnAction.binding owner name payload none = none := by simp [OwnAction.binding]
              rw [nothing]
              refine ⟨sound_entry next (Config.Sound.commit sound fresh (choice := none) nofun),
                joins only ?_ ?_⟩ <;> rw [commitSuccessor_disqualified_of_omission]
              · exact iff_of_true (Finset.mem_insert_self _ _) (.inl gone)
              · exact fun who other => Finset.mem_insert.trans (or_iff_right other)
          | some action =>
              rw [chosen] at own
              obtain ⟨acts, choice, follows, _, rfl⟩ := own
              have active : owner ∉ config.disqualified := fun gone =>
                nomatch (ite_eq_left gone).symm.trans acts
              rw [OwnAction.binding_commit]
              refine ⟨sound_entry next (Config.Sound.commit sound fresh
                fun value chosen => follows value chosen rfl),
                joins only ?_ ?_⟩ <;> cases choice with
              | none =>
                  rw [Option.map_none, commitSuccessor_disqualified_of_omission]
                  first
                    | exact iff_of_true (Finset.mem_insert_self _ _) (.inr ⟨_, chosen, rfl⟩)
                    | exact fun who other => Finset.mem_insert.trans (or_iff_right other)
              | some value =>
                  rw [Option.map_some, commitSuccessor_disqualified_of_accepted]
                  first
                    | exact fun _ _ => Iff.rfl
                    | exact iff_of_false active (not_or.mpr ⟨active, by
                        rintro ⟨_, same, fails⟩
                        cases chosen.symm.trans same
                        cases fails⟩)
  | reveal published owner name fresh source _ next ih =>
      cases before with
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ih legal sound possible
      | inl config =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached]
          have only (who : Player) (other : who ≠ owner) := idle (legal who) (by
            change (if owner ∈ config.disqualified then none else some owner) ≠ some who
            split_ifs
            · nofun
            · exact fun same => other (Option.some.inj same).symm)
          have own := legal owner
          refine ⟨sound_entry next (Config.Sound.reveal sound fresh source _), ?_⟩
          change ∀ who, who ∈ disqualified next (entry next _) ↔ who ∈ config.disqualified ∨ _
          simp only [disqualified_entry]
          cases chosen : joint owner with
          | none =>
              rw [chosen] at own
              have gone : owner ∈ config.disqualified := by
                by_contra active
                exact own (ite_eq_right active)
              refine joins only ?_ ?_ <;>
                rw [show OwnAction.disclosure none = false from rfl,
                  revealSuccessor_disqualified_of_withholding]
              · exact iff_of_true (Finset.mem_insert_self _ _) (.inl gone)
              · exact fun who other => Finset.mem_insert.trans (or_iff_right other)
          | some action =>
              rw [chosen] at own
              obtain ⟨acts, disclose, _, rfl⟩ := own
              have active : owner ∉ config.disqualified := fun gone =>
                nomatch (ite_eq_left gone).symm.trans acts
              rw [show OwnAction.disclosure (some (.reveal owner name disclose)) = disclose
                from rfl]
              cases disclose with
              | false =>
                  refine joins only ?_ ?_ <;> rw [revealSuccessor_disqualified_of_withholding]
                  · exact iff_of_true (Finset.mem_insert_self _ _) (.inr ⟨_, chosen, rfl⟩)
                  · exact fun who other => Finset.mem_insert.trans (or_iff_right other)
              | true =>
                  rw [Config.Sound.disqualified_reveal sound fresh source active]
                  refine joins only (iff_of_false active (not_or.mpr ⟨active, ?_⟩))
                    fun _ _ => Iff.rfl
                  rintro ⟨_, same, fails⟩
                  cases chosen.symm.trans same
                  cases fails

end ProtocolState

/-- The next instruction is one of a player who has failed. -/
def PublicState.Skips : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → PublicState program → Prop
  | _, _, .ret _ => fun _ => False
  | _, _, .sample _ _ _ next => Sum.elim (fun _ => False) (Skips next)
  | _, _, .commit _ owner _ _ next | _, _, .reveal _ owner _ _ _ _ next =>
      Sum.elim (fun view => owner ∈ view.2.disqualified) (Skips next)

/-- Only the turn of a player who has failed is skipped. -/
theorem PublicState.Skips.exists_failed {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : PublicState program}
    (skips : PublicState.Skips program state) : ∃ who, who ∈ state.disqualified program := by
  induction program with
  | ret => exact skips.elim
  | sample _ _ _ _ ih =>
      cases state with
      | inl => exact skips.elim
      | inr rest => exact ih skips
  | commit _ owner _ _ _ ih | reveal _ owner _ _ _ _ _ ih =>
      cases state with
      | inl => exact ⟨owner, skips⟩
      | inr rest => exact ih skips

/-- **The turns of a player who has failed are skipped.** Nobody acts, and one thing happens. -/
theorem ProtocolState.step_of_skips {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program}
    (skips : PublicState.Skips program (shown program state)) :
    ¬ terminal program state ∧
      (∀ who, ProtocolView.actor who program (observe who program state) ≠ some who) ∧
        ∃ after, ∀ joint, step program state joint = PMF.pure after := by
  have idle {gone : Finset Player} {owner : Player} (skips : owner ∈ gone) (who : Player) :
      (if owner ∈ gone then none else some owner) ≠ some who := by
    rw [ite_eq_left skips]
    nofun
  induction program with
  | ret => exact skips.elim
  | sample _ _ _ _ ih =>
      cases state with
      | inl => exact skips.elim
      | inr rest =>
          obtain ⟨running, still, after, sure⟩ := ih skips
          exact ⟨running, still, .inr after, fun joint =>
            (congrArg (PMF.map Sum.inr) (sure joint)).trans (PMF.pure_map _ _)⟩
  | commit name owner _ guard next ih =>
      cases state with
      | inl config =>
          refine ⟨id, idle skips, .inr (entry next (commitSuccessor name guard config none)),
            fun joint => ?_⟩
          have inactive : owner ∈ config.disqualified := skips
          simp only [step, Sum.elim_inl, commitSuccessor, inactive, ↓reduceIte]
      | inr rest =>
          obtain ⟨running, still, after, sure⟩ := ih skips
          exact ⟨running, still, .inr after, fun joint =>
            (congrArg (PMF.map Sum.inr) (sure joint)).trans (PMF.pure_map _ _)⟩
  | reveal published owner _ _ source _ next ih =>
      cases state with
      | inl config =>
          refine ⟨id, idle skips, .inr (entry next (revealSuccessor published source config
            false)), fun joint => ?_⟩
          have inactive : owner ∈ config.disqualified := skips
          simp only [step, Sum.elim_inl, revealSuccessor, inactive, ↓reduceIte]
      | inr rest =>
          obtain ⟨running, still, after, sure⟩ := ih skips
          exact ⟨running, still, .inr after, fun joint =>
            (congrArg (PMF.map Sum.inr) (sure joint)).trans (PMF.pure_map _ _)⟩

/-- It does not matter with which action a player fails. -/
theorem ProtocolState.step_of_failures {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program}
    {joint joint' : Player → Option (OwnAction Player L)} {who : Player}
    {action action' : OwnAction Player L}
    (acts : ProtocolView.actor who program (observe who program state) = some who)
    (chosen : joint who = some action) (fails : action.sent = none)
    (chosen' : joint' who = some action') (fails' : action'.sent = none) :
    step program state joint = step program state joint' := by
  have own {gone : Finset Player} {owner : Player}
      (acts : (if owner ∈ gone then none else some owner) = some who) : owner = who := by
    split_ifs at acts
    exact Option.some.inj acts
  induction program with
  | ret => cases acts
  | sample _ _ _ _ ih =>
      cases state with
      | inl => cases acts
      | inr rest => exact congrArg (PMF.map Sum.inr) (ih acts)
  | commit _ _ _ _ _ ih =>
      cases state with
      | inl =>
          obtain rfl := own acts
          simp only [step, Sum.elim_inl, chosen, chosen', OwnAction.binding_of_sent fails,
            OwnAction.binding_of_sent fails']
      | inr rest => exact congrArg (PMF.map Sum.inr) (ih acts)
  | reveal _ _ _ _ _ _ _ ih =>
      cases state with
      | inl =>
          obtain rfl := own acts
          simp only [step, Sum.elim_inl, chosen, chosen', OwnAction.disclosure_of_sent fails,
            OwnAction.disclosure_of_sent fails']
      | inr rest => exact congrArg (PMF.map Sum.inr) (ih acts)

/-- At its turn a player may omit the action. -/
theorem ProtocolView.exists_omission (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (view : ProtocolView who program) :
    ∃ choice, offeredMenu true who program view choice ∧
      ∀ action ∈ choice, action.sent = none := by
  by_cases acts : actor who program view = some who
  · suffices found : ∃ action ∈ offered true who program view, action.sent = none by
      obtain ⟨action, offered, fails⟩ := found
      exact ⟨some action, ⟨acts, offered⟩, fun _ same => Option.some.inj same ▸ fails⟩
    induction program with
    | ret => cases acts
    | sample _ _ _ _ ih =>
        cases view with
        | inr later => exact ih later acts
        | inl => cases acts
    | commit _ _ _ _ _ ih =>
        cases view with
        | inr later => exact ih later acts
        | inl => exact ⟨_, ⟨none, nofun, fun _ => .inl rfl, rfl⟩, rfl⟩
    | reveal _ _ _ _ _ _ _ ih =>
        cases view with
        | inr later => exact ih later acts
        | inl => exact ⟨_, ⟨false, fun _ => rfl, rfl⟩, rfl⟩
  · exact ⟨none, acts, nofun⟩

end Vegas.SourceProgram
