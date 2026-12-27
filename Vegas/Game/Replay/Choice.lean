module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Replay.View

@[expose] public section

/-! # The choices that completions stand for

If the contract completes an event, and the owner of the event is on its intended play before and
after, then the choice that the completion stands for is one that the program offers
(`Vegas.SourceProgram.ProtocolState.offered_of_decode_intendedFor`).
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ProtocolState

private theorem intendedFor_of_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) (who : Player)
    (holds : IntendedFor who program (entry program config)) : config.IntendedFor who O := by
  cases program <;> exact holds

/-- If a completion keeps its player on the intended play, then its decoded choice is offered to
the player, even if players may not omit actions. -/
theorem offered_of_decode_intendedFor {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} {Γ : SourceCtx Player L}
    {openNames : Finset VarId} (program : SourceProgram Player L Γ openNames) :
    ∀ (count : Nat) (refs : ContextRefs layout Γ)
      (registry : Registry Γ) (revelations : Revelations Γ)
      (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
      (store : EventGraph.Store layout) (history : History Player L)
      (disqualifications : Disqualifications Player)
      (state : ProtocolState program) (bound : count < eventCount program) (actor : Player)
      (action : EventGraph.EventField.Action (outputLayout program ⟨count, bound⟩))
      (target : ProtocolState program),
      decodeSourcePrefix? program refs registry revelations outputs count store history
        disqualifications =
          some state →
      IntendedFor actor program state →
      eventOwner? program ⟨count, bound⟩ = some actor →
      target ∈ (step program state
        (fun _ => decodeEventAction program ⟨count, bound⟩ action)).support →
      IntendedFor actor program target →
      ∃ act, decodeEventAction program ⟨count, bound⟩ action = some act ∧
        act ∈ ProtocolView.offered false actor program (observe actor program state) := by
  induction program with
  | ret _ =>
      intro count _ _ _ _ _ _ _ _ bound
      simp [eventCount] at bound
  | sample _ fresh _ next ih =>
      intro count refs registry revelations outputs store history disqualifications state bound
        actor action
        target decoded intended owned reached after
      cases count with
      | zero => cases owned
      | succ count =>
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨rest, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨later, supported, rfl⟩ := reached
          exact ih count _ _ _ _ store history disqualifications rest (Nat.lt_of_succ_lt_succ bound)
            actor action later read intended owned supported after
  | @commit commitCtx commitNames name owner payload fresh guard next ih =>
      intro count refs registry revelations outputs store history disqualifications state bound
        actor action
        target decoded intended owned reached after
      cases count with
      | zero =>
          cases Option.some.inj owned
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨cells, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst same
          change Option (PublicationResult (L.Val payload)) at action
          change ∃ act, some (OwnAction.commit owner name payload action) = some act ∧ _
          have before : (⟨cells, registry, revelations, history, disqualifications⟩ :
              Config Player L commitCtx).IntendedFor owner commitNames := intended
          have afterConfig : (commitSuccessor name guard
              ⟨cells, registry, revelations, history, disqualifications⟩ action).IntendedFor owner
                (insert name commitNames) := by
            change IntendedFor owner next (entry next (commitSuccessor name guard
              ⟨cells, registry, revelations, history, disqualifications⟩
              (OwnAction.binding owner name payload
                (some (.commit owner name payload action))))) at after
            rw [OwnAction.binding_commit] at after
            exact intendedFor_of_entry next _ owner after
          cases action with
          | none =>
              obtain ⟨value, succeeded⟩ := afterConfig.bound .here
              simp [commitSuccessor] at succeeded
          | some result =>
              cases result with
              | failure =>
                  obtain ⟨value, succeeded⟩ := afterConfig.bound .here
                  simp [commitSuccessor, before.active] at succeeded
              | success value =>
                  have accepted : guard.predicts (sourceObserve owner cells) value = true := by
                    refine List.all_eq_true.mpr fun clause listed => ?_
                    have prediction := afterConfig.predicted
                      ⟨owner, name, payload, .here, clause.weaken⟩
                      (List.mem_append_left _ (List.mem_map_of_mem listed)) rfl value
                      (by simp [commitSuccessor, before.active])
                    simpa only [commitSuccessor, before.active, ite_false, Option.getD_some,
                      SourceClause.predicts_weaken] using prediction
                  have predicted := (mem_predictedValues_self guard _ value).mpr accepted
                  exact ⟨_, rfl, some value, fun _ same => Option.some.inj same ▸ predicted,
                    nofun, rfl⟩
      | succ count =>
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨rest, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨later, supported, rfl⟩ := reached
          exact ih count _ _ _ _ store history disqualifications rest (Nat.lt_of_succ_lt_succ bound)
            actor action later read intended owned supported after
  | @reveal revealCtx revealNames published owner name payload fresh source unresolved next ih =>
      intro count refs registry revelations outputs store history disqualifications state bound
        actor action
        target decoded intended owned reached after
      cases count with
      | zero =>
          cases Option.some.inj owned
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨cells, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
          have same := (PMF.mem_support_pure_iff _ _).mp reached
          subst same
          change Bool at action
          change ∃ act, some (OwnAction.reveal owner name action) = some act ∧ _
          have before : (⟨cells, registry, revelations, history, disqualifications⟩ :
              Config Player L revealCtx).IntendedFor owner revealNames := intended
          have afterConfig : (revealSuccessor published source
              ⟨cells, registry, revelations, history, disqualifications⟩ action).IntendedFor owner
                (revealNames.erase name) := by
            change IntendedFor owner next (entry next (revealSuccessor published source
              ⟨cells, registry, revelations, history, disqualifications⟩ action)) at after
            exact intendedFor_of_entry next _ owner after
          cases action with
          | true => exact ⟨_, rfl, true, nofun, rfl⟩
          | false =>
              have active := afterConfig.active
              simp [revealSuccessor, Config.disqualified, Disqualifications.disqualified,
                Disqualifications.record, PublicationResult.isFailure] at active
      | succ count =>
          simp only [decodeSourcePrefix?] at decoded
          obtain ⟨rest, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
          simp only [ProtocolState.step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨later, supported, rfl⟩ := reached
          exact ih count _ _ _ _ store history disqualifications rest (Nat.lt_of_succ_lt_succ bound)
            actor action later read intended owned supported after

end ProtocolState

end Vegas.SourceProgram
