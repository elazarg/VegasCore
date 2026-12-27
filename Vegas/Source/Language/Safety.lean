module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Accounting

@[expose] public section

/-! # Safety of source publication execution

Every retained obligation whose inputs are all published accepts the published
state: a reveal fails exactly when an obligation it completes rejects, and that
failure then discharges the obligation. At termination every input is published
(`Vegas.SourceProgram.Setup.revealed`), so every retained guard has a failed
input or holds on the published values (`Vegas.SourceProgram.Setup.terminal_guards_hold`).
-/

noncomputable section
namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
@[simp] theorem Obligation.accepts_weaken {Γ : SourceCtx Player L} {x : VarId} {c : CellTy Player L}
    (obligation : Obligation (Player := Player) (L := L) Γ)
    (revelations : Revelations Γ) (head : CellVal L c) (state : State L Γ) :
    (obligation.weaken (x := x)).accepts revelations.weaken (Env.cons head state) =
      obligation.accepts revelations state := by
  simp only [Obligation.accepts, Obligation.weaken, Revelation.result_weaken,
    Revelations.weaken_there, SourceClause.accepts, SourceClause.weaken,
    SourceGuardRead.result_weaken]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A reveal leaves every already published obligation's decision unchanged. -/
theorem Obligation.accepts_reveal_of_revealed {Γ : SourceCtx Player L} {O : Finset VarId}
    (obligation : Obligation (Player := Player) (L := L) Γ) (revelations : Revelations Γ)
    {published name : VarId} {owner : Player} {payload : L.Ty}
    (source : HasVar Γ name (.commitment owner payload))
    (accounted : Accounted revelations O) (unresolved : name ∈ O)
    (revealed : obligation.revealed revelations = true)
    (head : PublicationResult (L.Val payload)) (state : State L Γ) :
    (obligation.weaken (x := published)).accepts
        (revelations.reveal (published := published) source)
        (Env.cons (Val := CellVal (Player := Player) L) (τ := .publication payload) head state) =
      obligation.accepts revelations state := by
  have unchanged : ∀ {readOwner : Player} {readPayload : L.Ty} {readName : VarId}
      (h : HasVar Γ readName (.commitment readOwner readPayload)),
      (revelations h).isRevealed = true →
        revelations.reveal (published := published) source (.there h) = (revelations h).weaken := by
    intro readOwner readPayload readName h readRevealed
    exact Revelations.reveal_of_ne revelations source h
      (fun same => (accounted h).mp readRevealed (same ▸ unresolved))
  simp only [Obligation.revealed, Bool.and_eq_true, SourceClause.readsRevealed] at revealed
  obtain ⟨subjectRevealed, readsRevealed⟩ := revealed
  simp only [Obligation.accepts, Obligation.weaken, SourceClause.accepts, SourceClause.weaken,
    unchanged obligation.source subjectRevealed, Revelation.result_weaken]
  apply GuardCode.accepts_congr
  intro x τ h read
  have readRevealed := (GuardCode.allReads_iff _ _).mp readsRevealed h read
  cases readEq : obligation.clause.reads h with
  | publicData cell => simp [SourceGuardRead.weaken, SourceGuardRead.result]
  | publication cell => simp [SourceGuardRead.weaken, SourceGuardRead.result]
  | commitment cell =>
      rw [readEq] at readRevealed
      simp [SourceGuardRead.weaken, SourceGuardRead.result, unchanged cell readRevealed]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- An obligation completed by a failed publication accepts it: the failed
publication is one of its inputs. -/
theorem Obligation.accepts_reveal_failure {Γ : SourceCtx Player L}
    (obligation : Obligation (Player := Player) (L := L) Γ) (revelations : Revelations Γ)
    {published name : VarId} {owner : Player} {payload : L.Ty}
    (source : HasVar Γ name (.commitment owner payload)) (unique : (Γ.map Prod.fst).Nodup)
    (before : obligation.revealed revelations = false)
    (after : (obligation.weaken (x := published)).revealed
      (revelations.reveal (published := published) source) = true)
    (state : State L Γ) :
    (obligation.weaken (x := published)).accepts
        (revelations.reveal (published := published) source)
        (Env.cons (Val := CellVal (Player := Player) L) (τ := .publication payload)
          PublicationResult.failure state) = true := by
  have changed : ∀ {readOwner : Player} {readPayload : L.Ty} {readName : VarId}
      (h : HasVar Γ readName (.commitment readOwner readPayload)),
      (revelations h).isRevealed = false →
      (revelations.reveal (published := published) source (.there h)).isRevealed = true →
      (revelations.reveal (published := published) source (.there h)).result
        (Env.cons (Val := CellVal (Player := Player) L) (τ := .publication payload)
          PublicationResult.failure state) = .failure := by
    intro readOwner readPayload readName h unrevealed revealedAfter
    by_cases same : readName = name
    · subst readName
      have cellEq := HasVar.type_unique unique h source
      cases cellEq
      cases HasVar.eq_of_nodup unique h source
      simp [Revelation.result]
    · simp only [Revelations.reveal_of_ne revelations source h same,
        Revelation.isRevealed_weaken, unrevealed] at revealedAfter
      cases revealedAfter
  simp only [Obligation.revealed, Bool.and_eq_true, Bool.and_eq_false_iff,
    SourceClause.readsRevealed] at before after
  obtain ⟨subjectAfter, readsAfter⟩ := after
  simp only [Obligation.accepts, Obligation.weaken, SourceClause.accepts, SourceClause.weaken]
  by_cases subjectBefore : (revelations obligation.source).isRevealed = true
  · have readsBefore : obligation.clause.allReads
        (fun h => (obligation.clause.reads h).revealed revelations) = false := by
      rcases before with subjectFalse | readsFalse
      · rw [subjectBefore] at subjectFalse; cases subjectFalse
      · exact readsFalse
    have missing : ∃ (x : VarId) (τ : L.Ty) (h : HasVar obligation.clause.schema x τ),
        x ∈ L.exprDeps obligation.clause.code ∧
          (obligation.clause.reads h).revealed revelations = false := by
      by_contra none
      simp only [not_exists, not_and, Bool.not_eq_false] at none
      have all := (GuardCode.allReads_iff _ _).mpr fun h read => none _ _ h read
      rw [readsBefore] at all
      cases all
    obtain ⟨x, τ, h, read, unrevealed⟩ := missing
    have revealedAfter := (GuardCode.allReads_iff _ _).mp readsAfter h read
    apply GuardCode.accepts_of_failure _ _ _ h read
    cases readEq : obligation.clause.reads h with
    | publicData cell => simp [readEq, SourceGuardRead.revealed] at unrevealed
    | publication cell => simp [readEq, SourceGuardRead.revealed] at unrevealed
    | commitment cell =>
        simp only [readEq, SourceGuardRead.revealed] at unrevealed
        have cellAfter : (revelations.reveal (published := published) source
            (.there cell)).isRevealed = true := by
          simpa [Obligation.weaken, SourceClause.weaken, readEq, SourceGuardRead.weaken,
            SourceGuardRead.revealed] using revealedAfter
        simp only [SourceGuardRead.weaken, SourceGuardRead.result]
        exact changed cell unrevealed cellAfter
  · rw [changed obligation.source (by simpa using subjectBefore) subjectAfter]
    exact GuardCode.accepts_subject_failure _ _

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem consistent_weaken {Γ : SourceCtx Player L} {name : VarId}
    {cell : CellTy Player L} (registry : Registry (Player := Player) (L := L) Γ)
    (revelations : Revelations Γ) (head : CellVal L cell) (state : State L Γ)
    (consistent : ∀ obligation ∈ registry, obligation.revealed revelations = true →
      obligation.accepts revelations state = true) :
    ∀ obligation ∈ registry.weaken (x := name) (c := cell),
      obligation.revealed revelations.weaken = true →
        obligation.accepts revelations.weaken (Env.cons head state) = true := by
  intro obligation member revealed
  obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
  rw [Obligation.revealed_weaken] at revealed
  rw [Obligation.accepts_weaken]
  exact consistent original originalMember revealed

/-- Every supported terminal configuration keeps every published obligation accepted. -/
theorem runFrom_consistent {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) :
    ∀ (profile : BehavioralProfile program) (config : Config Player L Γ),
      (Γ.map Prod.fst).Nodup → Accounted config.revelations O →
      (∀ obligation ∈ config.registry, obligation.revealed config.revelations = true →
        obligation.accepts config.revelations config.state = true) →
      ∀ outcome ∈ (runFrom program profile config).support,
        ∀ obligation ∈ finalRegistry program config.registry,
          obligation.revealed (finalRevelations program config.revelations) = true →
            obligation.accepts (finalRevelations program config.revelations)
              outcome.state = true := by
  induction program with
  | ret payoffs =>
      intro profile config _ _ consistent outcome supported
      have same := (PMF.mem_support_pure_iff _ _).mp supported
      subst outcome
      exact consistent
  | sample name fresh law next ih =>
      intro profile config unique accounted consistent outcome supported
      simp only [runFrom, PMF.support_bind, Set.mem_iUnion] at supported
      obtain ⟨value, _, supported⟩ := supported
      exact ih (afterSample profile) (sampleSuccessor name config value)
        (by simp [fresh, unique])
        (Accounted.weaken_noncommitment (by intro _ _ equal; cases equal) accounted)
        (consistent_weaken (cell := .publicData _) config.registry config.revelations
          value config.state consistent) outcome supported
  | commit name owner fresh guard next ih =>
      intro profile config unique accounted consistent outcome supported
      simp only [runFrom, PMF.support_bind, Set.mem_iUnion] at supported
      obtain ⟨choice, _, supported⟩ := supported
      apply ih (afterCommit profile) (commitSuccessor name guard config choice)
        (by simp [fresh, unique]) (Accounted.commit fresh accounted) _ outcome supported
      dsimp only [commitSuccessor]
      intro obligation member revealed
      rcases List.mem_append.mp member with new | member
      · obtain ⟨clause, _, rfl⟩ := List.mem_map.mp new
        simp [Obligation.revealed, Revelations.weaken, HasVar.tail?,
          Revelation.isRevealed] at revealed
      · exact consistent_weaken (cell := .commitment owner _)
          config.registry config.revelations _ config.state consistent obligation member revealed
  | reveal published owner name fresh source unresolved next ih =>
      intro profile config unique accounted consistent outcome supported
      simp only [runFrom, PMF.support_bind, Set.mem_iUnion] at supported
      obtain ⟨attempt, _, supported⟩ := supported
      apply ih (afterReveal profile) (revealSuccessor published source config attempt)
        (by simp [fresh, unique]) (Accounted.reveal source unique accounted) _ outcome supported
      dsimp only [revealSuccessor]
      intro weakened member revealedAfter
      obtain ⟨obligation, original, rfl⟩ := List.mem_map.mp member
      by_cases revealedBefore : obligation.revealed config.revelations = true
      · rw [obligation.accepts_reveal_of_revealed config.revelations source accounted unresolved
          revealedBefore]
        exact consistent obligation original revealedBefore
      · have completed : obligation.weaken ∈ config.registry.completedBy (published := published)
            config.revelations source :=
          List.mem_map.mpr ⟨obligation, List.mem_filter.mpr ⟨original, by
            simpa [Obligation.completedBy, revealedBefore] using revealedAfter⟩, rfl⟩
        have failureAccepts := obligation.accepts_reveal_failure config.revelations source unique
          (by simpa using revealedBefore) revealedAfter config.state
        cases effective : (if owner ∈ config.disqualified then false else attempt) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
            exact failureAccepts
        | true =>
            simp only [↓reduceIte]
            split
            · next allAccept => exact (List.all_eq_true.mp allAccept) _ completed
            · exact failureAccepts

/-- Every retained obligation accepts the terminal published subject and inputs,
using the failure-aware decision of its clause. -/
theorem Setup.terminal_guards_hold
    (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program)
    (outcome : Config Player L setup.program.terminalCtx)
    (supported : outcome ∈ (setup.run profile).support)
    (obligation : Obligation setup.program.terminalCtx)
    (member : obligation ∈ finalRegistry setup.program []) :
    obligation.accepts
      (finalRevelations setup.program (Revelations.initial setup.context))
      outcome.state = true := by
  have revealed : obligation.revealed
      (finalRevelations setup.program (Revelations.initial setup.context)) = true := by
    simp only [Obligation.revealed, Bool.and_eq_true, SourceClause.readsRevealed]
    refine ⟨setup.revealed obligation.source, (GuardCode.allReads_iff _ _).mpr ?_⟩
    intro x τ h _
    cases obligation.clause.reads h with
    | publicData cell | publication cell => rfl
    | commitment cell => exact setup.revealed cell
  simp only [Setup.run, PMF.support_bind, Set.mem_iUnion] at supported
  obtain ⟨initial, _, reached⟩ := supported
  have accepts := runFrom_consistent setup.program profile (Config.initial initial)
    setup.namesNodup (setup.sealedInputs_eq ▸ Accounted.initial setup.context)
    (by simp [Config.initial]) outcome reached
    obligation member revealed
  simpa only [Config.initial] using accepts

end Vegas.SourceProgram
