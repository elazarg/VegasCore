module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.Canonical
public import Vegas.Compile.Policy.Backtranslation
public import GameTheory.Math.Probability.ConditionalObservation
public import GameTheory.Math.Probability.ExpectationConditioning

@[expose] public section

/-! # Canonical policy backtranslation law

Recompiling the source policy obtained from one arbitrary graph policy agrees
with that graph policy at every reachable canonical decision.  Consequently a
canonical unilateral graph deviation has exactly the source execution law of
its setup-uniform backtranslation.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

/-- Source profile replacement commutes exactly with policy compilation. -/
theorem compileEventProfile_update
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (profile : BehavioralProfile program)
    (who : Player) (replacement : BehavioralPolicy who program) :
    compileEventProfile program
        (Profile.update (sig := SourceProgram.gameSignature program)
          profile who replacement) =
      Profile.update (sig := (toProgramOrderGraph program).gameSignature)
        (compileEventProfile program profile) who
        (compileEventPolicy program who replacement) := by
  funext owner
  by_cases same : owner = who
  · subst owner
    simp [compileEventProfile, Profile.update_same]
  · simp [compileEventProfile, Profile.update_of_ne _ _ same]

section Rest

variable {wholeΓ : SourceCtx Player L} {wholeOpen : Finset VarId}
  {whole : SourceProgram Player L wholeΓ wholeOpen}
  {Γ : SourceCtx Player L} {openNames : Finset VarId}
  {program : SourceProgram Player L Γ openNames} {refs : ContextRefs (graphLayout whole) Γ}
  {embedding : OutputEmbedding (inputLayout wholeΓ) (outputLayout whole) program} {offset : Nat}

/-- The program is what is left of the whole program from event `offset` on. Its variables are
stored at `refs`, and its events are at `embedding`. -/
private structure IsRest (whole : SourceProgram Player L wholeΓ wholeOpen)
    (program : SourceProgram Player L Γ openNames) (refs : ContextRefs (graphLayout whole) Γ)
    (embedding : OutputEmbedding (inputLayout wholeΓ) (outputLayout whole) program)
    (offset : Nat) : Prop where
  before : ContextRefsBefore refs embedding
  actorEq : ∀ index, (toProgramOrderGraph whole).actor? (embedding.event index) =
    eventOwner? program index
  rankEq : ∀ index, (embedding.event index).val = offset + index.val
  covered : refs.CoversPrefix whole offset

private theorem IsRest.tail (rest : IsRest whole program refs embedding offset)
    {name : VarId} {cell : CellTy Player L} {nextOpen : Finset VarId}
    (next : SourceProgram Player L ((name, cell) :: Γ) nextOpen)
    (countEq : eventCount program = (eventCount next).succ)
    (layoutTail : ∀ index,
      outputLayout program (Fin.cast countEq.symm (Fin.succ index)) = outputLayout next index)
    (ownerTail : ∀ index,
      eventOwner? program (Fin.cast countEq.symm (Fin.succ index)) = eventOwner? next index)
    (head : Vegas.EventGraph.FieldRef (graphLayout whole) (cellField cell))
    (headField : head.field = .inr (embedding.event (Fin.cast countEq.symm 0))) :
    IsRest whole next (refs.cons head) (embedding.tail next countEq layoutTail) (offset + 1) where
  before := ContextRefsBefore.tail_cons rest.before next countEq layoutTail head headField
  actorEq index := (rest.actorEq _).trans (ownerTail index)
  rankEq index := (rest.rankEq _).trans (by simp only [Fin.val_cast, Fin.val_succ]; omega)
  covered := rest.covered.cons whole head _ headField ((rest.rankEq _).trans (by simp))

variable {who : Player} {inputs : (toProgramOrderGraph whole).Inputs}
  {config : (toProgramOrderGraph whole).Config}

/-- When an event of the rest is due, its owner's observation in the graph is the encoding of a
view of the program. -/
private theorem IsRest.exists_view (rest : IsRest whole program refs embedding offset)
    (reachable : config.Reachable inputs) {index : Fin (eventCount program)}
    (first : index.val = 0) (ordered : config.cut.IsPrefix (embedding.event index).val)
    (ready : config.cut.Ready (embedding.event index))
    (actor : (toProgramOrderGraph whole).actor? (embedding.event index) = some who)
    (active : who ∉ config.disqualified) :
    ∃ observation, decodeObservation? who refs
        ((toProgramOrderGraph whole).playerStore who config.store) = some observation ∧
      encodeDecisionView? whole refs who (embedding.event index)
          ⟨observation, config.disqualifications, decodeCompletions whole
            ((toProgramOrderGraph whole).ownCompletions who config.history)⟩ =
        some ((toProgramOrderGraph whole).playerObserve who config) := by
  have rank : (embedding.event index).val = offset := by rw [rest.rankEq, first, Nat.add_zero]
  rw [rank] at ordered
  obtain ⟨observation, decoded⟩ := exists_decodeObservation_of_prefix whole refs embedding
    rest.before index offset config ordered rank who
  exact ⟨observation, decoded, encodeDecisionView?_decodeActual_eq whole refs offset rest.covered
    inputs config reachable ordered _ rank ready who actor active observation decoded⟩

/-- Translating a policy of the graph back to the rest of the program and compiling it again gives
the policy of the graph at every event that is due. -/
private theorem compilePolicyTable_backtranslate_eq
    (replacement : (toProgramOrderGraph whole).BehavioralPolicy who)
    (reachable : config.Reachable inputs) (active : who ∉ config.disqualified)
    (rest : IsRest whole program refs embedding offset) (index : Fin (eventCount program))
    (ordered : config.cut.IsPrefix (embedding.event index).val)
    (ready : config.cut.Ready (embedding.event index))
    (actor : (toProgramOrderGraph whole).actor? (embedding.event index) = some who) :
    compilePolicyTable program refs embedding.ref who
        (backtranslatePolicyTable whole who replacement program refs embedding rest.actorEq)
        index ((toProgramOrderGraph whole).playerObserve who config).store config.disqualifications
        (decodeCompletions whole ((toProgramOrderGraph whole).playerObserve who
          config).ownActions) =
      cast (congrArg PMF (congrArg Vegas.EventGraph.EventField.Action (embedding.layout_eq index)))
        (replacement (embedding.event index) actor
          ((toProgramOrderGraph whole).playerObserve who config) active) := by
  induction program generalizing offset with
  | ret payoffs => exact nomatch index
  | sample name fresh law next ih =>
      refine Fin.cases (fun _ _ actor => ?_) (fun tail ordered ready actor => ?_) index ordered
        ready actor
      · exact nomatch (rest.actorEq _).symm.trans actor
      · exact ih (rest.tail next rfl (fun _ => rfl) (fun _ => rfl)
          (embedding.ref ⟨0, Nat.succ_pos _⟩) rfl) tail ordered ready actor
  | commit name owner fresh guard next ih =>
      refine Fin.cases (fun ordered ready actor => ?_) (fun tail ordered ready actor => ?_) index
        ordered ready actor
      · obtain ⟨observation, decoded, encoded⟩ :=
          rest.exists_view reachable rfl ordered ready actor active
        have same : owner = who := Option.some.inj ((rest.actorEq _).symm.trans actor)
        refine (compilePolicyTable_commit_of_decode refs embedding.ref _ same _ _ active _
          observation decoded).trans ?_
        rw [cast_eq_map_cast]
        exact backtranslatePolicyTable_commit_kernel whole who replacement refs embedding
          rest.actorEq same ⟨observation, config.disqualifications, _⟩ active _ encoded active
      · exact ih (rest.tail next rfl (fun _ => rfl) (fun _ => rfl)
          (embedding.ref ⟨0, Nat.succ_pos _⟩) rfl) tail ordered ready actor
  | reveal published owner name fresh selected unresolved next ih =>
      refine Fin.cases (fun ordered ready actor => ?_) (fun tail ordered ready actor => ?_) index
        ordered ready actor
      · obtain ⟨observation, decoded, encoded⟩ :=
          rest.exists_view reachable rfl ordered ready actor active
        have same : owner = who := Option.some.inj ((rest.actorEq _).symm.trans actor)
        refine (compilePolicyTable_reveal_of_decode refs embedding.ref _ same _ _ active _
          observation decoded).trans ?_
        rw [cast_eq_map_cast]
        exact backtranslatePolicyTable_reveal_kernel whole who replacement refs embedding
          rest.actorEq same ⟨observation, config.disqualifications, _⟩ active _ encoded active
      · exact ih (rest.tail next rfl (fun _ => rfl) (fun _ => rfl)
          (embedding.ref ⟨0, Nat.succ_pos _⟩) rfl) tail ordered ready actor

end Rest

/-- Recompiling an arbitrary graph policy's setup-uniform source
backtranslation agrees with its original graph kernel at every
reachable active canonical decision. -/
theorem compileEventPolicy_backtranslate_at_prefix
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (who : Player)
    (replacement : (toProgramOrderGraph program).BehavioralPolicy who)
    (inputs : (toProgramOrderGraph program).Inputs)
    (config : (toProgramOrderGraph program).Config)
    (reachable : config.Reachable inputs)
    (offset : Nat) (ordered : config.cut.IsPrefix offset)
    (event : Fin (eventCount program)) (ready : config.cut.Ready event)
    (rank : event.val = offset)
    (actor : (toProgramOrderGraph program).actor? event = some who)
    (active : who ∉ config.disqualified) :
    compileEventPolicy program who
        (backtranslateEventPolicy program who replacement)
        event actor ((toProgramOrderGraph program).playerObserve who config) active =
      replacement event actor ((toProgramOrderGraph program).playerObserve who config) active := by
  have rest : IsRest program program (ContextRefs.initial Γ (outputLayout program))
      (outputEmbedding program) 0 :=
    ⟨initialRefsBefore program, fun current => (eventOwner?_eq_actor program current).symm,
      fun current => by simp [outputEmbedding], ContextRefs.initial_coversPrefix program⟩
  have aligned := compilePolicyTable_backtranslate_eq replacement reachable active rest event
    (rank ▸ ordered) ready actor
  rw [show (outputEmbedding program).ref = outputRef program from
    funext (outputEmbedding_ref program)] at aligned
  simpa [compileEventPolicy, backtranslateEventPolicy, outputEmbedding,
    outputEmbedding_ref, toProgramOrderGraph] using aligned

end Vegas
