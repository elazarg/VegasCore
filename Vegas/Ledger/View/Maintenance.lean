module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.Ledger.Contract.ExpiryObservation
public import Vegas.Ledger.Contract.PrivateObservation

@[expose] public section

/-! # Owner-local submission and maintenance laws -/

noncomputable section

namespace Vegas.Ledger

section

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem PreparedPacket.register_playerView_congr (submission : PreparedPacket graph)
    (left right : State graph) (who : Player)
    (views : left.playerView who = right.playerView who) :
    (submission.register left who).playerView who =
      (submission.register right who).playerView who := by
  rcases submission with ⟨packet, opening⟩
  cases packet with
  | commitment event candidate =>
      rcases candidate with ⟨owner, slot⟩
      cases slot with
      | initial input => exact views
      | prepared serial =>
          cases opening with
          | none => exact views
          | some raw =>
              by_cases same : owner = who
              · simp only [PreparedPacket.register, same, ↓reduceIte]
                exact privateStep_viewer_playerView_congr left right who (.prepare serial raw)
                  (congrArg PlayerView.publicView views)
                  (left.playerView_observation_eq right who views)
                  (congrArg PlayerView.candidates views)
              · simpa only [PreparedPacket.register, ite_eq_right same] using views
  | opening event candidate raw | malformed raw =>
      cases opening <;> exact views

theorem submit_playerView_congr (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : State graph) (who : Player) (submission : Submission graph)
    (views : left.playerView who = right.playerView who) :
    ((reactiveApplication deadlines leaks).submit left who submission).playerView who =
      ((reactiveApplication deadlines leaks).submit right who submission).playerView who := by
  have registered := submission.prepared.register_playerView_congr left right who views
  have publicEq := congrArg PlayerView.publicView registered
  have observed := State.playerView_observation_eq _ _ who registered
  have candidates := submitStep_candidates_congr _ _ who submission.prepared.packet
    (congrArg PlayerView.candidates registered)
  change (submitStep _ who _).playerView who = (submitStep _ who _).playerView who
  unfold State.playerView
  simp only [submitStep_publicView, submitStep_config]
  congr 1

/-- The emitted packet depends on the sender's own view only: its candidate
catalogue fixes the certificate and its public view fixes the credential. -/
theorem packet_playerView_congr (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (left right : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph)
    (views : left.playerView who = right.playerView who) :
    (reactiveApplication deadlines leaks).packet
        ((reactiveApplication deadlines leaks).submit left who submission) who known submission =
      (reactiveApplication deadlines leaks).packet
        ((reactiveApplication deadlines leaks).submit right who submission) who known
          submission := by
  have submitted := submit_playerView_congr deadlines leaks left right who submission views
  exact submission.emit_local _ _ who known
    (fun slot => congrFun (congrArg PlayerView.candidates submitted) slot)
    (congrArg PlayerView.publicView submitted)

/-- Clocks and failure expiry preserve equality of the owner's view. -/
theorem maintenance_playerView_congr (deadlines : EventDeadlines graph)
    (left right : State graph) (who : Player) (command : EnvironmentCommand graph)
    (maintenance : ∀ event, command ≠ .executeSample event)
    (views : left.playerView who = right.playerView who) :
    (environmentStep deadlines left command).map (fun next => next.playerView who) =
      (environmentStep deadlines right command).map (fun next => next.playerView who) := by
  have publicEq : left.publicView = right.publicView := congrArg PlayerView.publicView views
  have observed := left.playerView_observation_eq right who views
  have candidates := congrArg PlayerView.candidates views
  cases command with
  | executeSample event => exact (maintenance event rfl).elim
  | advanceClock =>
      simp only [environmentStep, PMF.pure_map]
      congr 1
      change { left.playerView who with
        publicView := { left.publicView with clock := left.clock + 1 } } =
        { right.playerView who with
          publicView := { right.publicView with clock := right.clock + 1 } }
      have clocks : left.clock = right.clock := congrArg PublicView.clock publicEq
      rw [views, publicEq, clocks]
  | expire event =>
      obtain ⟨a, ha⟩ := (environmentStep deadlines left (.expire event)).support_nonempty
      obtain ⟨b, hb⟩ := (environmentStep deadlines right (.expire event)).support_nonempty
      have same := environmentStep_expire_playerView_congr deadlines who event left right a b
        publicEq observed candidates ha hb
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at ha hb
      subst a
      subst b
      simpa only [environmentStep, PMF.pure_map] using congrArg PMF.pure same

end

section

/-! ## Reconstructing reserved selection from an owner's information

With at most one distinct owner envelope addressed to an event, arbitrary
foreign traffic changes no reserved choice. Its identity is determined by own
output recall and the publicly recorded envelope identities.
-/

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

theorem reactive_respond_playerView_congr
    (left right : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (response : (reactiveApplication deadlines leaks).Action)
    (views : left.application.playerView who = right.application.playerView who) :
    (left.respond (reactiveApplication deadlines leaks) who response).application.playerView who =
      (right.respond (reactiveApplication deadlines leaks) who response).application.playerView
        who := by
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => exact views
  | some material =>
      exact submit_playerView_congr deadlines leaks left.application right.application who
        material views

end

end Vegas.Ledger
