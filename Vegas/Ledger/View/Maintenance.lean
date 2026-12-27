module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.Ledger.Contract.ExpiryObservation
public import Vegas.Ledger.Contract.PrivateObservation

@[expose] public section

/-! # Owner-local submission and maintenance laws -/

noncomputable section

namespace Vegas.EventGraphRuntime

section

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem Submission.register_playerView_congr (submission : Submission graph)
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
              · simp only [Submission.register, same, ↓reduceIte]
                exact privateStep_focal_playerView_congr left right who (.prepare serial raw)
                  (congrArg PlayerView.publicView views)
                  (left.playerView_observation_eq right who views)
                  (congrArg PlayerView.candidates views)
              · simpa only [Submission.register, ite_eq_right same] using views
  | opening event candidate raw | malformed raw =>
      cases opening <;> exact views

theorem submit_playerView_congr (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (left right : State graph) (who : Player) (submission : WitnessedSubmission graph)
    (views : left.playerView who = right.playerView who) :
    ((reactiveApplication timeouts leaks).submit left who submission).playerView who =
      ((reactiveApplication timeouts leaks).submit right who submission).playerView who := by
  have registered := submission.call.register_playerView_congr left right who views
  have publicEq := congrArg PlayerView.publicView registered
  have observed := State.playerView_observation_eq _ _ who registered
  have candidates := submitStep_candidates_congr _ _ who submission.call.packet
    (congrArg PlayerView.candidates registered)
  change (submitStep _ who _).playerView who = (submitStep _ who _).playerView who
  unfold State.playerView
  simp only [submitStep_publicView, submitStep_config]
  congr 1

/-- The emitted packet depends on the sender's own view only: its candidate
catalogue fixes the certificate and its public view fixes the token. -/
theorem packet_playerView_congr (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (left right : State graph) (who : Player)
    (known : List (Message Player (WitnessedPacket graph)))
    (submission : WitnessedSubmission graph)
    (views : left.playerView who = right.playerView who) :
    (reactiveApplication timeouts leaks).packet
        ((reactiveApplication timeouts leaks).submit left who submission) who known submission =
      (reactiveApplication timeouts leaks).packet
        ((reactiveApplication timeouts leaks).submit right who submission) who known
          submission := by
  have submitted := submit_playerView_congr timeouts leaks left right who submission views
  exact submission.emit_local _ _ who known
    (fun slot => congrFun (congrArg PlayerView.candidates submitted) slot)
    (congrArg PlayerView.publicView submitted)

/-- Clocks and failure expiry preserve equality of the owner's view. -/
theorem maintenance_playerView_congr (timeouts : EventTimeouts graph)
    (left right : State graph) (who : Player) (command : EnvironmentCommand graph)
    (maintenance : ∀ event, command ≠ .executeSample event)
    (views : left.playerView who = right.playerView who) :
    (environmentStep timeouts left command).map (fun next => next.playerView who) =
      (environmentStep timeouts right command).map (fun next => next.playerView who) := by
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
      obtain ⟨a, ha⟩ := (environmentStep timeouts left (.expire event)).support_nonempty
      obtain ⟨b, hb⟩ := (environmentStep timeouts right (.expire event)).support_nonempty
      have same := environmentStep_expire_playerView_congr timeouts who event left right a b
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
  (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

theorem reactive_respond_playerView_congr
    (left right : (reactiveApplication timeouts leaks).Execution) (who : Player)
    (response : (reactiveApplication timeouts leaks).Action)
    (views : left.application.playerView who = right.application.playerView who) :
    (left.respond (reactiveApplication timeouts leaks) who response).application.playerView who =
      (right.respond (reactiveApplication timeouts leaks) who response).application.playerView
        who := by
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => exact views
  | some material =>
      exact submit_playerView_congr timeouts leaks left.application right.application who
        material views

end

end Vegas.EventGraphRuntime
