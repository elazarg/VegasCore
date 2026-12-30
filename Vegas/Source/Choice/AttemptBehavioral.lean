module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Setup
public import Vegas.Source.Choice.AttemptAliases
public import Vegas.Source.Protocol.BehavioralPolicy
public import GameTheory.Math.Probability.Support

@[expose] public section

/-! # Normalizing ineffective attempts

The compiler withholds precisely the requests whose publication would fail.
The owner computes this choice from its view and the static guard obligations.
The joint terminal typed state and full record of disqualifications are preserved.
The private action history of an owner that is disqualified may differ, since that
owner has no later strategic activation.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [IExpr.ResultTypes L] in
private theorem active_history_update_eq
    (before after : Disqualifications Player) (monotone : before.disqualified ⊆ after.disqualified)
    (left right : History Player L)
    (agree : ∀ who, who ∉ before.disqualified → left who = right who)
    (owner : Player) (action : OwnAction Player L) :
    ∀ who, who ∉ after.disqualified →
      Function.update left owner (left owner ++ [action]) who =
        Function.update right owner (right owner ++ [action]) who := by
  intro who active
  have prior : who ∉ before.disqualified := fun disqualified => active (monotone disqualified)
  by_cases same : who = owner
  · subst who
    simp only [Function.update_self, agree owner prior]
  · simp only [Function.update_of_ne same, agree who prior]

/-- Once an owner is disqualified, its remembered intention cannot affect another
activation. Histories of precisely the still-active owners suffice for execution. -/
private theorem runFrom_active_histories_eq
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O) :
    ∀ (profile : BehavioralProfile program) (state : State L Γ) (registry : Registry Γ)
      (revelations : Revelations Γ) (disqualifications : Disqualifications Player)
      (left right : History Player L),
      (∀ who, who ∉ disqualifications.disqualified → left who = right who) →
      (runFrom program profile ⟨state, registry, revelations, left, disqualifications⟩).map
          (fun final => (final.state, final.disqualifications)) =
        (runFrom program profile ⟨state, registry, revelations, right, disqualifications⟩).map
          (fun final => (final.state, final.disqualifications)) := by
  induction program with
  | ret payoffs =>
      intro profile state registry revelations disqualifications left right agree
      simp only [runFrom, PMF.pure_map]
  | sample name fresh law next ih =>
      intro profile state registry revelations disqualifications left right agree
      simp only [runFrom, PMF.map_bind]
      apply bind_congr_on_support _
      intro value _
      apply ih
      intro who active
      exact agree who (fun disqualified => active
        (disqualifications.disqualified_mono none disqualified))
  | commit name owner fresh guard next ih =>
      intro profile state registry revelations disqualifications left right agree
      by_cases inactive : owner ∈ disqualifications.disqualified
      · simp only [runFrom, Config.disqualified, inactive, dite_true, PMF.pure_bind,
          commitSuccessor, ite_true]
        apply ih
        intro who active
        exact agree who (fun disqualified => active
          (disqualifications.disqualified_mono none disqualified))
      · have ownerHistory := agree owner inactive
        simp only [runFrom, Config.disqualified, inactive, dite_false, Config.view, ownerHistory,
          PMF.map_bind]
        apply bind_congr_on_support _
        intro choice _
        simp only [commitSuccessor, Config.disqualified, inactive, ite_false]
        apply ih
        exact active_history_update_eq disqualifications _ (disqualifications.disqualified_mono _)
          left right agree
          owner (.commit owner name _ choice)
  | reveal published owner name fresh selected unresolved next ih =>
      intro profile state registry revelations disqualifications left right agree
      by_cases inactive : owner ∈ disqualifications.disqualified
      · simp only [runFrom, Config.disqualified, inactive, dite_true, PMF.pure_bind,
          revealSuccessor, ite_true]
        apply ih
        intro who active
        exact agree who (fun disqualified => active
          (disqualifications.disqualified_mono none disqualified))
      · have ownerHistory := agree owner inactive
        simp only [runFrom, Config.disqualified, inactive, dite_false, Config.view, ownerHistory,
          PMF.map_bind]
        apply bind_congr_on_support _
        intro attempt _
        simp only [revealSuccessor, Config.disqualified, inactive, ite_false]
        apply ih
        exact active_history_update_eq disqualifications _ (disqualifications.disqualified_mono _)
          left right agree
          owner (.reveal owner name attempt)

/-- Normalize attempts using the static guard registry and publication positions
at this source instruction. Every activation reads only its owner's actual view. -/
def BehavioralPolicy.normalizeAttemptsFrom {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Registry Γ → Revelations Γ →
    BehavioralPolicy who program → BehavioralPolicy who program
  | _, _, .ret _, _, _, _ => PUnit.unit
  | _, _, .sample _ _ _ next, registry, revelations, policy =>
      normalizeAttemptsFrom next registry.weaken revelations.weaken policy
  | _, _, .commit _ _ _ guard next, registry, revelations, policy =>
      (policy.1, normalizeAttemptsFrom next
        (guard.obligations ++ registry.weaken) revelations.weaken policy.2)
  | _, _, .reveal published _ _ _ selected _ next, registry, revelations, policy =>
      (fun own view active => (policy.1 own view active).map fun attempt =>
        effectiveAttemptView published (own ▸ selected) registry revelations view attempt,
        normalizeAttemptsFrom next registry.weaken
          (revelations.reveal (published := published) selected) policy.2)

/-- Normalize a policy from the source initializer's empty guard registry. -/
def BehavioralPolicy.normalizeAttempts {who : Player} {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (policy : BehavioralPolicy who program) : BehavioralPolicy who program :=
  policy.normalizeAttemptsFrom program [] (Revelations.initial Γ)

/-- Normalize all players from the static metadata at the source instruction. -/
def normalizeAttemptProfileFrom {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (registry : Registry Γ)
    (revelations : Revelations Γ) (profile : BehavioralProfile program) :
    BehavioralProfile program :=
  fun who => (profile who).normalizeAttemptsFrom program registry revelations

/-- Normalize every player's ineffective attempts from source initialization. -/
def normalizeAttemptProfile {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program) :
    BehavioralProfile program :=
  normalizeAttemptProfileFrom program [] (Revelations.initial Γ) profile

/-- Attempt normalization leaves every commitment activation unchanged. -/
theorem BehavioralPolicy.normalizeAttemptsFrom_admitted_iff {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (registry : Registry Γ) →
    (revelations : Revelations Γ) → (admission : AdmissionRules program) →
    (policy : BehavioralPolicy who program) →
    (policy.normalizeAttemptsFrom program registry revelations).Admitted program admission ↔
      policy.Admitted program admission
  | _, _, .ret _, _, _, _, _ => Iff.rfl
  | _, _, .sample _ _ _ next, _, _, admission, policy =>
      normalizeAttemptsFrom_admitted_iff next _ _ admission policy
  | _, _, .commit _ _ _ _ next, _, _, admission, policy =>
      and_congr Iff.rfl
        (normalizeAttemptsFrom_admitted_iff next _ _
          (fun site => admission (some site)) policy.2)
  | _, _, .reveal _ _ _ _ _ _ next, _, _, admission, policy =>
      normalizeAttemptsFrom_admitted_iff next _ _ admission policy.2

/-- Initialized normalization preserves every admission rule. -/
theorem BehavioralPolicy.normalizeAttempts_admitted_iff {who : Player}
    {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (admission : AdmissionRules program)
    (policy : BehavioralPolicy who program) :
    (policy.normalizeAttempts program).Admitted program admission ↔
      policy.Admitted program admission :=
  normalizeAttemptsFrom_admitted_iff program _ _ admission policy

/-- Suppressing ineffective attempts twice changes nothing further. -/
theorem BehavioralPolicy.normalizeAttemptsFrom_idempotent {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (registry : Registry Γ) →
    (revelations : Revelations Γ) → (policy : BehavioralPolicy who program) →
    (policy.normalizeAttemptsFrom program registry revelations).normalizeAttemptsFrom
        program registry revelations = policy.normalizeAttemptsFrom program registry revelations
  | _, _, .ret _, _, _, _ => rfl
  | _, _, .sample _ _ _ next, _, _, policy =>
      normalizeAttemptsFrom_idempotent next _ _ policy
  | _, _, .commit _ _ _ _ next, _, _, policy =>
      Prod.ext rfl (normalizeAttemptsFrom_idempotent next _ _ policy.2)
  | _, _, .reveal _ _ _ _ _ _ next, _, _, policy => by
      refine Prod.ext ?_ (normalizeAttemptsFrom_idempotent next _ _ policy.2)
      funext own view active
      change ((policy.1 own view active).map _).map _ = (policy.1 own view active).map _
      rw [PMF.map_comp]
      congr 1
      funext attempt
      exact effectiveAttemptView_idempotent ..

/-- Every supported reveal choice is fixed by suppressing unopenable bindings. -/
def BehavioralPolicy.AuthenticAttempts {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → BehavioralPolicy who program → Prop
  | _, _, .ret _, _ => True
  | _, _, .sample _ _ _ next, policy => AuthenticAttempts next policy
  | _, _, .commit _ _ _ _ next, policy => AuthenticAttempts next policy.2
  | _, _, .reveal _ _ _ _ selected _ next, policy =>
      (∀ own view active attempt, attempt ∈ (policy.1 own view active).support →
        (attempt && ((view.observation.vars.get (own ▸ selected)).getD .failure).isSuccess) =
          attempt) ∧
      AuthenticAttempts next policy.2

/-- A supported attempt publishes successfully, using the static
obligations and the owner's view rather than hidden foreign variables. -/
def BehavioralPolicy.EffectiveAttempts {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Registry Γ → Revelations Γ →
    BehavioralPolicy who program → Prop
  | _, _, .ret _, _, _, _ => True
  | _, _, .sample _ _ _ next, registry, revelations, policy =>
      EffectiveAttempts next registry.weaken revelations.weaken policy
  | _, _, .commit _ _ _ guard next, registry, revelations, policy =>
      EffectiveAttempts next
        (guard.obligations ++ registry.weaken) revelations.weaken policy.2
  | _, _, .reveal published _ _ _ selected _ next, registry, revelations, policy =>
      (∀ own view active attempt, attempt ∈ (policy.1 own view active).support →
        effectiveAttemptView published (own ▸ selected) registry revelations view attempt =
          attempt) ∧
      EffectiveAttempts next registry.weaken
        (revelations.reveal (published := published) selected) policy.2

/-- Every normalized choice is an effective representative. -/
theorem BehavioralPolicy.normalizeAttemptsFrom_effective {who : Player} :
    {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (registry : Registry Γ) →
    (revelations : Revelations Γ) → (policy : BehavioralPolicy who program) →
    EffectiveAttempts program registry revelations
      (policy.normalizeAttemptsFrom program registry revelations)
  | _, _, .ret _, _, _, _ => trivial
  | _, _, .sample _ _ _ next, _, _, policy =>
      normalizeAttemptsFrom_effective next _ _ policy
  | _, _, .commit _ _ _ _ next, _, _, policy =>
      normalizeAttemptsFrom_effective next _ _ policy.2
  | _, _, .reveal _ _ _ _ _ _ next, _, _, policy => by
      refine ⟨?_, normalizeAttemptsFrom_effective next _ _ policy.2⟩
      intro own view active attempt supported
      obtain ⟨abstract, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact effectiveAttemptView_idempotent ..

/-- Initialized normalized policies never send a rejected opening. -/
theorem BehavioralPolicy.normalizeAttempts_effective {who : Player}
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (policy : BehavioralPolicy who program) :
    EffectiveAttempts program [] (Revelations.initial Γ)
      (policy.normalizeAttempts program) :=
  normalizeAttemptsFrom_effective program _ _ policy

/-- Effective choices are authentic choices. -/
theorem BehavioralPolicy.EffectiveAttempts.authentic {who : Player}
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O) :
    ∀ (registry : Registry Γ) (revelations : Revelations Γ)
      (policy : BehavioralPolicy who program),
      EffectiveAttempts program registry revelations policy →
        AuthenticAttempts program policy := by
  induction program with
  | ret payoffs => intro registry revelations policy effective; trivial
  | sample name fresh law next ih =>
      intro registry revelations policy effective
      exact ih registry.weaken revelations.weaken policy effective
  | commit name owner fresh guard next ih =>
      intro registry revelations policy effective
      exact ih _ _ policy.2 effective
  | reveal published owner name fresh selected unresolved next ih =>
      intro registry revelations policy effective
      refine ⟨?_, ih _ _ policy.2 effective.2⟩
      intro own view active attempt supported
      cases own
      have fixed := effective.1 rfl view active attempt supported
      calc
        (attempt && ((view.observation.vars.get selected).getD .failure).isSuccess) =
            (effectiveAttemptView published selected registry revelations view attempt &&
              ((view.observation.vars.get selected).getD .failure).isSuccess) :=
          congrArg (fun choice => choice &&
            ((view.observation.vars.get selected).getD .failure).isSuccess) fixed.symm
        _ = effectiveAttemptView published selected registry revelations view attempt :=
          effectiveAttemptView_authentic published selected registry revelations view attempt
        _ = attempt := fixed

/-- Every normalized policy remains authentic at every active view. -/
theorem BehavioralPolicy.normalizeAttempts_authentic {who : Player}
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (policy : BehavioralPolicy who program) :
    (policy.normalizeAttempts program).AuthenticAttempts program :=
  (normalizeAttempts_effective program policy).authentic program _ _ _

private theorem revealKernel_normalizeAttemptsFrom
    {Γ : SourceCtx Player L} {O : Finset VarId} {published name : VarId}
    {owner : Player} {payload : L.Ty} {fresh : published ∉ Γ.map Prod.fst}
    {selected : HasVar Γ name (.commitment owner payload)} {unresolved : name ∈ O}
    {next : SourceProgram Player L ((published, .publication payload) :: Γ) (O.erase name)}
    (profile : BehavioralProfile (.reveal published owner name fresh selected unresolved next))
    (config : Config Player L Γ) (active : owner ∉ config.disqualified) :
    revealKernel (normalizeAttemptProfileFrom _ config.registry config.revelations profile)
        (config.view owner) active =
      (revealKernel profile (config.view owner) active).map fun attempt =>
        effectiveAttempt published selected config attempt := by
  simp only [revealKernel, normalizeAttemptProfileFrom,
    BehavioralPolicy.normalizeAttemptsFrom, effectiveAttemptView_observe]

/-- Normalization from actual static metadata preserves the joint law of every
variable and the complete record of disqualifications under the sole source evaluator. -/
theorem runFrom_normalizeAttempts_eq
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O) :
    ∀ (profile : BehavioralProfile program) (config : Config Player L Γ),
      (runFrom program
        (normalizeAttemptProfileFrom program config.registry config.revelations profile)
          config).map (fun final => (final.state, final.disqualifications)) =
        (runFrom program profile config).map (fun final => (final.state, final.disqualifications))
          := by
  induction program with
  | ret payoffs =>
      intro profile config
      rfl
  | sample name fresh law next ih =>
      intro profile config
      simp only [runFrom, PMF.map_bind]
      apply bind_congr_on_support _
      intro value _
      exact ih (afterSample profile) (sampleSuccessor name config value)
  | commit name owner fresh guard next ih =>
      intro profile config
      change ((if inactive : owner ∈ config.disqualified then PMF.pure none
          else commitKernel profile (config.view owner) inactive).bind fun choice =>
        runFrom next (normalizeAttemptProfileFrom next
          (commitSuccessor name guard config choice).registry
          (commitSuccessor name guard config choice).revelations (afterCommit profile))
          (commitSuccessor name guard config choice)).map _ = _
      rw [runFrom, PMF.map_bind, PMF.map_bind]
      apply bind_congr_on_support _
      intro choice _
      exact ih (afterCommit profile) (commitSuccessor name guard config choice)
  | reveal published owner name fresh selected unresolved next ih =>
      intro profile config
      by_cases inactive : owner ∈ config.disqualified
      · simp only [runFrom, inactive, dite_true, PMF.pure_bind]
        exact ih (afterReveal profile) (revealSuccessor published selected config false)
      · rw [runFrom, runFrom, dite_eq_right inactive, dite_eq_right inactive,
          revealKernel_normalizeAttemptsFrom profile config inactive]
        simp only [PMF.bind_map, PMF.map_bind]
        apply bind_congr_on_support _
        intro attempt _
        change (runFrom next (normalizeAttemptProfileFrom next
          (revealSuccessor published selected config
            (effectiveAttempt published selected config attempt)).registry
          (revealSuccessor published selected config
            (effectiveAttempt published selected config attempt)).revelations
          (afterReveal profile)) (revealSuccessor published selected config
            (effectiveAttempt published selected config attempt))).map
              (fun final => (final.state, final.disqualifications)) = _
        rw [ih]
        cases attempt with
        | false => rw [effectiveAttempt_false]
        | true =>
          cases result : attemptResult published selected config true with
          | success value => simp only [effectiveAttempt, result]
          | failure =>
            simp only [effectiveAttempt, result]
            have expand (choice : Bool) : revealSuccessor published selected config choice =
                ⟨Env.cons (attemptResult published selected config choice) config.state,
                  config.registry.weaken, Revelations.reveal config.revelations selected,
                  Function.update config.history owner
                    (config.history owner ++ [.reveal owner name choice]),
                  config.disqualifications.record (if
                    (attemptResult published selected config choice).isFailure then
                      some owner else none)⟩ := by
              simp only [attemptResult, revealSuccessor, inactive, ite_false, Env.cons_get_here]
            rw [expand false, expand true, attemptResult_false, result]
            simp only [PublicationResult.isFailure, ite_true]
            apply runFrom_active_histories_eq
            intro who active
            have different : who ≠ owner := by
              intro same
              subst who
              exact active (by simp)
            simp only [Function.update_of_ne different]

/-- Initialized execution preserves all typed values and disqualifications after
uniform behavioral attempt normalization. -/
theorem run_normalizeAttempts_eq
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (profile : BehavioralProfile program) (state : State L Γ) :
    (run program (normalizeAttemptProfile program profile) state).map
        (fun final => (final.state, final.disqualifications)) =
      (run program profile state).map (fun final => (final.state, final.disqualifications)) :=
  runFrom_normalizeAttempts_eq program profile (Config.initial state)

/-- Uniform normalization preserves the complete law of typed state and disqualifications for
an arbitrary initial source law. -/
theorem Setup.run_normalizeAttempts_eq (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program) :
    (setup.run (normalizeAttemptProfile setup.program profile)).map
        (fun final => (final.state, final.disqualifications)) =
      (setup.run profile).map (fun final => (final.state, final.disqualifications)) := by
  simp only [Setup.run, PMF.map_bind]
  apply bind_congr_on_support _
  intro initial _
  exact SourceProgram.run_normalizeAttempts_eq setup.program profile initial

/-- Normalizing only the opponents preserves every typed variable and the complete
record of disqualifications against an arbitrary unchanged replacement policy. -/
theorem Setup.run_update_normalizeAttempts_eq
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (who : Player) (policy : BehavioralPolicy who setup.program) :
    (setup.run (Function.update (normalizeAttemptProfile setup.program profile) who policy)).map
        (fun final => (final.state, final.disqualifications)) =
      (setup.run (Function.update profile who policy)).map
        (fun final => (final.state, final.disqualifications)) := by
  have normalized : normalizeAttemptProfile setup.program
        (Function.update (normalizeAttemptProfile setup.program profile) who policy) =
      normalizeAttemptProfile setup.program (Function.update profile who policy) := by
    funext player
    by_cases same : player = who
    · subst player
      simp only [normalizeAttemptProfile, normalizeAttemptProfileFrom, Function.update_self]
    · simp only [normalizeAttemptProfile, normalizeAttemptProfileFrom,
        Function.update_of_ne same, BehavioralPolicy.normalizeAttemptsFrom_idempotent]
  rw [← setup.run_normalizeAttempts_eq, normalized, setup.run_normalizeAttempts_eq]

end Vegas.SourceProgram
