module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.BehavioralPolicy
public import Vegas.Source.Protocol.Evaluation
public import GameTheory.Protocol.SingleMover
public import GameTheory.Protocol.ContinuationLaw

@[expose] public section

/-! # Behavioral continuation laws

Only the current owner's action affects a source step. Consequently, matching
the player's action marginal suffices for the step law. The proof then uses
the canonical randomized history runner at every legal prefix.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ProtocolState

/-- A joint law with the prescribed local marginals gives the existing source
continuation law. No finiteness assumption on the player universe is needed. -/
theorem continuationDistribution_behavioral_step : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (profile : BehavioralProfile program) →
    (state : ProtocolState program) → ¬ terminal program state →
    (joint : PMF (Player → Option (OwnAction Player L))) →
    (∀ who, joint.map (fun actions => actions who) =
      (profile who).protocolAction program (observe who program state)) →
    (joint.bind (step program state)).bind (continuationDistribution program profile) =
      continuationDistribution program profile state
  | _, _, .ret _, _, _, running, _, _ => (running trivial).elim
  | _, _, .sample _ _ _ next, profile, state, running, joint, marginal => by
      cases state with
      | inl config =>
          simp [step, continuationDistribution, PMF.bind_const, PMF.bind_map, runFrom_sample,
              Function.comp_def]
          rfl
      | inr rest =>
          simpa only [step, continuationDistribution, Sum.elim_inr, PMF.bind_bind,
            PMF.bind_map, Function.comp_def] using
            continuationDistribution_behavioral_step next profile rest running joint marginal
  | _, _, .commit (payload := payload) name owner fresh guard next,
      profile, state, running, joint, marginal => by
      cases state with
      | inl config =>
          have ownerLaw := congrArg
            (fun law => law.map (OwnAction.binding owner name payload)) (marginal owner)
          simp only [observe, Sum.elim_inl] at ownerLaw
          rw [BehavioralPolicy.protocolAction_commit_binding] at ownerLaw
          have law := congrArg (fun law => law.bind fun choice =>
            runFrom next (afterCommit profile) (commitSuccessor name guard config choice)) ownerLaw
          simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, step,
            Sum.elim_inl, Sum.elim_inr,
            PMF.bind_bind, PMF.pure_bind, continuationDistribution, continuationDistribution_entry,
            runFrom_commit, Config.view] at law ⊢
          convert law using 1 <;> rfl
      | inr rest =>
          simpa only [step, continuationDistribution, Sum.elim_inr, PMF.bind_bind,
            PMF.bind_map, Function.comp_def] using
            continuationDistribution_behavioral_step next (fun who => (profile who).2)
              rest running joint marginal
  | _, _, .reveal published owner name fresh source unresolved next,
      profile, state, running, joint, marginal => by
      cases state with
      | inl config =>
          have ownerLaw := congrArg (fun law => law.map OwnAction.disclosure) (marginal owner)
          simp only [observe, Sum.elim_inl] at ownerLaw
          rw [BehavioralPolicy.protocolAction_reveal_disclosure] at ownerLaw
          have law := congrArg (fun law => law.bind fun disclose =>
            runFrom next (afterReveal profile) (revealSuccessor published source config disclose))
            ownerLaw
          simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, step,
            Sum.elim_inl, Sum.elim_inr,
            PMF.bind_bind, PMF.pure_bind, continuationDistribution, continuationDistribution_entry,
            runFrom_reveal, Config.view] at law ⊢
          convert law using 1 <;> rfl
      | inr rest =>
          simpa only [step, continuationDistribution, Sum.elim_inr, PMF.bind_bind,
            PMF.bind_map, Function.comp_def] using
            continuationDistribution_behavioral_step next (fun who => (profile who).2)
              rest running joint marginal

end ProtocolState

end Vegas.SourceProgram
