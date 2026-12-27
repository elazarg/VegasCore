module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.Invariant
public import Vegas.Ledger.Audit.OnePacketMenu

@[expose] public section

/-! # What a player remembers in the one-packet game is normal

Several submissions can have the same effect, and normalization picks one of them. The one-packet
game offers only the normal ones. So what a player remembers in it is not changed by normalization
(`Vegas.Ledger.MessageBounds.onePacket_history_info_normal`).
-/

noncomputable section

namespace Vegas.Ledger.MessageBounds

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph) (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (builder : (reactiveApplication deadlines leaks).Builder)

private theorem onePacket_normalRecall_invariant :
    (bounds.onePacketMenu deadlines leaks).RunInvariant builder (fun execution =>
      ∀ who, (reactiveNormalization deadlines leaks).logs who (execution.logs who) =
        execution.logs who) where
  respond execution who action fixed member := by
    have normalAction := (reactiveNormalization deadlines leaks).menu_normal
      (bounds.rawMenu deadlines leaks) who (execution.logs who)
      (execution.observe (reactiveApplication deadlines leaks) who) action
      (bounds.onePacketMenu_in_effective deadlines leaks who _ _ member)
    intro observer
    by_cases same : observer = who
    · subst observer
      have recalled : ∃ emitted, (execution.respond (reactiveApplication deadlines leaks) who
          action).logs who = execution.logs who ++
            [⟨execution.observe (reactiveApplication deadlines leaks) who, action, emitted⟩] := by
        rcases action with ⟨transmission⟩
        cases transmission <;> simp only [ReactiveApplication.Execution.respond, ↓reduceIte]
          <;> exact ⟨_, rfl⟩
      obtain ⟨emitted, recalled⟩ := recalled
      rw [recalled, ReactiveApplication.SubmissionNormalization.recall_append_action, fixed who,
        normalAction]
    · rw [(reactiveApplication deadlines leaks).respond_recall_other execution who observer same]
      exact fixed observer
  environment execution next command fixed _selected moved := by
    intro who
    rw [(reactiveApplication deadlines leaks).environmentStep_recall execution next command moved]
    exact fixed who

/-- One-packet histories already have normalized response recall. -/
theorem onePacket_history_info_normal
    (who : Player)
    (history : ((bounds.onePacketMenu deadlines leaks).protocol initial horizon builder).History) :
    (reactiveNormalization deadlines leaks).info who
        (((bounds.onePacketMenu deadlines leaks).information initial horizon builder).infoOf who
          history.trace) =
      ((bounds.onePacketMenu deadlines leaks).information initial horizon builder).infoOf who
        history.trace := by
  have fixed := (onePacket_normalRecall_invariant bounds deadlines leaks builder).history initial
    horizon (fun _ _ _ => rfl) history.trace
  have observed :
      ((bounds.onePacketMenu deadlines leaks).information initial horizon builder).infoOf who
          history.trace = (reactiveApplication deadlines leaks).observe who history.state :=
    (bounds.onePacketMenu deadlines leaks).info initial horizon builder who history.trace
  rw [observed]
  cases current : history.state with
  | none => rfl
  | some control =>
      rw [current] at fixed
      change ∀ who, (reactiveNormalization deadlines leaks).logs who (control.execution.logs who) =
        control.execution.logs who at fixed
      by_cases acting : control.actor = some who
      · simp only [ReactiveApplication.observe, acting, ↓reduceIte,
          ReactiveApplication.SubmissionNormalization.info, Option.map_some]
        rw [fixed who]
      · simp only [ReactiveApplication.observe, acting, ↓reduceIte,
          ReactiveApplication.SubmissionNormalization.info, Option.map_none]

/-- The information at a decision of the one-packet game is normal. -/
theorem onePacket_site_info_normal (who : Player)
    (site : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).InformationSite who) :
    (reactiveNormalization deadlines leaks).info who site.1 = site.1 := by
  obtain ⟨_, ⟨history, rfl⟩, _⟩ := site
  exact onePacket_history_info_normal bounds deadlines leaks initial horizon builder who history

end Vegas.Ledger.MessageBounds
