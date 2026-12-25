module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.PublicState
public import Vegas.Source.Exclusion

@[expose] public section

/-! # Programs whose guards accept everything

In such a program (`Vegas.SourceProgram.Unguarded`), if only values can be committed, every
disclosure opens a value. So a player fails exactly if it omits a commitment or a disclosure
(`Vegas.SourceProgram.ProtocolState.sound_step`).
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- No guard is predicted to reject a value. -/
def Unguarded : {Γ : SourceCtx Player L} → {O : Finset VarId} → SourceProgram Player L Γ O → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ _ next => next.Unguarded
  | _, _, .commit _ _ _ guard next =>
      (∀ observation value, guard.predicts observation value = true) ∧ next.Unguarded
  | _, _, .reveal _ _ _ _ _ _ next => next.Unguarded

omit [IExpr.ResultTypes L] [DecidableEq Player] in
theorem OwnAction.sent_eq_none {action : OwnAction Player L} :
    action.sent = none ↔ action.IsFailure := by
  match action with
  | .commit _ _ _ none | .reveal _ _ false => exact iff_of_true rfl rfl
  | .commit _ _ _ (some _) | .reveal _ _ true => exact iff_of_false nofun nofun

namespace Config

variable {Γ : SourceCtx Player L} {unresolved : Finset VarId}

/-- Every player that has not failed can open what it committed. -/
def Sound (unresolved : Finset VarId) (config : Config Player L Γ) : Prop :=
  ∀ who, who ∉ config.defaulted → config.IntendedFor who unresolved

variable {config : Config Player L Γ} {name : VarId} {owner : Player} {payload : L.Ty}

omit [IExpr.ResultTypes L] in
theorem Sound.commit (sound : config.Sound unresolved) (fresh : name ∉ Γ.map Prod.fst)
    {guard : SourceGuard L Γ owner name payload}
    (accepts : ∀ observation value, guard.predicts observation value = true)
    {choice : Option (PublicationResult (L.Val payload))} (openable : choice ≠ some .failure) :
    (commitSuccessor name guard config choice).Sound (insert name unresolved) := by
  intro who active
  have before := sound who fun gone => active (commitSuccessor_defaulted_mono _ _ _ _ gone)
  by_cases own : owner = who
  · subst own
    match choice with
    | none =>
        rw [commitSuccessor_defaulted_of_omission] at active
        exact absurd (Finset.mem_insert_self _ _) active
    | some .failure => exact absurd rfl openable
    | some (.success value) => exact before.commit_own fresh guard value (accepts _ value)
  · exact before.commit_other fresh guard own choice

omit [IExpr.ResultTypes L] in
theorem Sound.reveal {published : VarId} (sound : config.Sound unresolved)
    (fresh : published ∉ Γ.map Prod.fst) (source : HasVar Γ name (.commitment owner payload))
    (disclose : Bool) :
    (revealSuccessor published source config disclose).Sound (unresolved.erase name) := by
  intro who active
  have before := sound who fun gone => active (revealSuccessor_defaulted_mono _ _ _ _ gone)
  by_cases own : owner = who
  · subst own
    cases disclose with
    | false =>
        rw [revealSuccessor_defaulted_of_withholding] at active
        exact absurd (Finset.mem_insert_self _ _) active
    | true => exact (before.reveal_own fresh source).1
  · exact before.reveal_other fresh source own disclose

omit [IExpr.ResultTypes L] in
/-- A disclosure succeeds. -/
theorem Sound.defaulted_reveal {published : VarId} (sound : config.Sound unresolved)
    (fresh : published ∉ Γ.map Prod.fst) (source : HasVar Γ name (.commitment owner payload))
    (active : owner ∉ config.defaulted) :
    (revealSuccessor published source config true).defaulted = config.defaulted := by
  obtain ⟨-, value, opened⟩ := (sound owner active).reveal_own fresh source
  unfold Config.defaulted
  rw [revealSuccessor_defaults, opened]
  simp [PublicationResult.isFailure]

end Config

namespace ProtocolState

/-- Every player that has not failed can open what it committed. -/
def Sound {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (state : ProtocolState program) : Prop :=
  ∀ who, who ∉ defaulted program state → IntendedFor who program state

theorem sound_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) {config : Config Player L Γ} (sound : config.Sound O) :
    Sound program (entry program config) := fun who active =>
  intendedFor_entry program config (sound who (by rwa [defaulted_entry] at active))

/-- **A player fails exactly if it omits an action.** Otherwise it can still open what it
committed. -/
theorem sound_step {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} (accepts : program.Unguarded)
    {before after : ProtocolState program} {joint : Player → Option (OwnAction Player L)}
    (legal : ∀ who, ProtocolView.menu who program (.values program)
      (observe who program before) (joint who))
    (sound : Sound program before) (reached : after ∈ (step program before joint).support) :
    Sound program after ∧ ∀ who, who ∈ defaulted program after ↔
      who ∈ defaulted program before ∨ ∃ action, joint who = some action ∧ action.sent = none := by
  have idle {Γ : SourceCtx Player L} {O : Finset VarId}
      {program : SourceProgram Player L Γ O}
      {admission : CommitmentInterface program} {who : Player} {view : ProtocolView who program}
      (legal : ProtocolView.menu who program admission view (joint who))
      (idle : ProtocolView.actor who program view ≠ some who) :
      ¬ ∃ action, joint who = some action ∧ action.sent = none := by
    rw [ProtocolView.eq_none_of_actor_ne who legal idle]
    rintro ⟨_, impossible, _⟩
    cases impossible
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
          exact ih accepts legal sound possible
      | inl config =>
          obtain ⟨value, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          refine ⟨sound_entry next fun who active => (sound who ?_).sample fresh value,
            fun who => ?_⟩
          · rwa [sampleSuccessor_defaulted] at active
          · refine Iff.trans ?_ (or_iff_left (idle (legal who) nofun)).symm
            change who ∈ defaulted next _ ↔ who ∈ config.defaulted
            rw [defaulted_entry, sampleSuccessor_defaulted]
  | commit name owner fresh guard next ih =>
      cases before with
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ih accepts.2 legal sound possible
      | inl config =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached]
          have only (who : Player) (other : who ≠ owner) := idle (legal who) (by
            change (if owner ∈ config.defaulted then none else some owner) ≠ some who
            split_ifs
            · nofun
            · exact fun same => other (Option.some.inj same).symm)
          have own := legal owner
          change (∀ who, _) ∧ ∀ who, who ∈ defaulted next (entry next _) ↔
            who ∈ config.defaulted ∨ _
          simp only [defaulted_entry]
          cases chosen : joint owner with
          | none =>
              rw [chosen] at own
              have gone : owner ∈ config.defaulted := by
                by_contra active
                exact own (ite_eq_right active)
              have nothing (payload : L.Ty) :
                  OwnAction.binding owner name payload none = none := by simp [OwnAction.binding]
              rw [nothing]
              refine ⟨sound_entry next (Config.Sound.commit sound fresh accepts.1 nofun),
                joins only ?_ ?_⟩ <;> rw [commitSuccessor_defaulted_of_omission]
              · exact iff_of_true (Finset.mem_insert_self _ _) (.inl gone)
              · exact fun who other => Finset.mem_insert.trans (or_iff_right other)
          | some action =>
              rw [chosen] at own
              obtain ⟨acts, choice, admitted, rfl⟩ := own
              have active : owner ∉ config.defaulted := fun gone =>
                nomatch (ite_eq_left gone).symm.trans acts
              rw [OwnAction.binding_commit]
              have openable : choice ≠ some .failure := by
                rintro rfl
                exact absurd admitted nofun
              refine ⟨sound_entry next (Config.Sound.commit sound fresh accepts.1 openable),
                joins only ?_ ?_⟩ <;> cases choice with
              | none =>
                  rw [commitSuccessor_defaulted_of_omission]
                  first
                    | exact iff_of_true (Finset.mem_insert_self _ _) (.inr ⟨_, chosen, rfl⟩)
                    | exact fun who other => Finset.mem_insert.trans (or_iff_right other)
              | some value =>
                  rw [commitSuccessor_defaulted_of_accepted]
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
          exact ih accepts legal sound possible
      | inl config =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached]
          have only (who : Player) (other : who ≠ owner) := idle (legal who) (by
            change (if owner ∈ config.defaulted then none else some owner) ≠ some who
            split_ifs
            · nofun
            · exact fun same => other (Option.some.inj same).symm)
          have own := legal owner
          refine ⟨sound_entry next (Config.Sound.reveal sound fresh source _), ?_⟩
          change ∀ who, who ∈ defaulted next (entry next _) ↔ who ∈ config.defaulted ∨ _
          simp only [defaulted_entry]
          cases chosen : joint owner with
          | none =>
              rw [chosen] at own
              have gone : owner ∈ config.defaulted := by
                by_contra active
                exact own (ite_eq_right active)
              refine joins only ?_ ?_ <;>
                rw [show OwnAction.disclosure none = false from rfl,
                  revealSuccessor_defaulted_of_withholding]
              · exact iff_of_true (Finset.mem_insert_self _ _) (.inl gone)
              · exact fun who other => Finset.mem_insert.trans (or_iff_right other)
          | some action =>
              rw [chosen] at own
              obtain ⟨acts, disclose, rfl⟩ := own
              have active : owner ∉ config.defaulted := fun gone =>
                nomatch (ite_eq_left gone).symm.trans acts
              rw [show OwnAction.disclosure (some (.reveal owner name disclose)) = disclose
                from rfl]
              cases disclose with
              | false =>
                  refine joins only ?_ ?_ <;> rw [revealSuccessor_defaulted_of_withholding]
                  · exact iff_of_true (Finset.mem_insert_self _ _) (.inr ⟨_, chosen, rfl⟩)
                  · exact fun who other => Finset.mem_insert.trans (or_iff_right other)
              | true =>
                  rw [Config.Sound.defaulted_reveal sound fresh source active]
                  refine joins only (iff_of_false active (not_or.mpr ⟨active, ?_⟩))
                    fun _ _ => Iff.rfl
                  rintro ⟨_, same, fails⟩
                  cases chosen.symm.trans same
                  cases fails

end ProtocolState

end Vegas.SourceProgram
