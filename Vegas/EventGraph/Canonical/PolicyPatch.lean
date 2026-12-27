module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Scheduler.Erasure
public import Vegas.EventGraph.Canonical.PolicyCongruence

@[expose] public section

/-! # Changing a profile at one event

A profile may be changed so that one given action is taken at one event. More generally, a profile
matters only at the events that are still to be decided: two profiles that agree there have the
same runs, so one policy can follow a first policy up to some event and a second one from there on.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- Take `action` at `event`, and follow `profile` at every other event. -/
def fixAction (profile : graph.BehavioralProfile) (event : graph.EventId)
    (action : graph.Action event) : graph.BehavioralProfile :=
  fun who current actor observation active =>
    if same : current = event then PMF.pure (same ▸ action)
    else profile who current actor observation active

theorem fixAction_self (profile : graph.BehavioralProfile) {event : graph.EventId}
    (action : graph.Action event) (who : Player) (actor : graph.actor? event = some who)
    (observation : graph.PlayerObservation who) (active : who ∉ observation.disqualified) :
    fixAction profile event action who event actor observation active = PMF.pure action := by
  simp only [fixAction, dite_true]

theorem fixAction_of_ne (profile : graph.BehavioralProfile) {event current : graph.EventId}
    (action : graph.Action event) (different : current ≠ event) (who : Player)
    (actor : graph.actor? current = some who) (observation : graph.PlayerObservation who)
    (active : who ∉ observation.disqualified) :
    fixAction profile event action who current actor observation active =
      profile who current actor observation active := by
  simp only [fixAction, dite_eq_right different]

/-- While its owner is active, the event has the fixed action. -/
theorem actionDistribution_fixAction (profile : graph.BehavioralProfile) {event : graph.EventId}
    (action : graph.Action event) (config : graph.Config) {owner : Player}
    (owned : graph.actor? event = some owner) (active : owner ∉ config.disqualified) :
    actionDistribution (fixAction profile event action) config event = PMF.pure action := by
  rw [actionDistribution_of_actor _ _ owned, dite_eq_right active, fixAction_self]

/-- **Only undecided events matter.** Two profiles with the same action laws at
every event outside a set of completed events have the same runs. -/
theorem runPlan_congr_of_actionDistribution (scheduler : graph.PublicScheduler)
    {left right : graph.BehavioralProfile} (decided : graph.EventId → Prop)
    (agree : ∀ config event, ¬ decided event →
      actionDistribution left config event = actionDistribution right config event) :
    ∀ fuel (config : graph.Config), (∀ event, decided event → event ∈ config.cut.completed) →
      graph.runPlan (graph.policyPlan left scheduler) fuel config =
        graph.runPlan (graph.policyPlan right scheduler) fuel config := by
  intro fuel
  induction fuel with
  | zero => intro config _; rfl
  | succ fuel ih =>
      intro config completed
      by_cases terminal : config.cut.Terminal
      · simp only [EventGraph.runPlan, dite_eq_left terminal]
      · rw [runPlan_policyPlan_succ left scheduler fuel config terminal,
          runPlan_policyPlan_succ right scheduler fuel config terminal]
        apply bind_congr_on_support _
        intro selected _
        have ready := (EventOrder.Cut.mem_enabled _ _).mp selected.2
        have undecided : ¬ decided selected.1 := fun done => ready.1 (completed _ done)
        unfold eventStep
        rw [agree config selected.1 undecided, PMF.bind_bind, PMF.bind_bind]
        apply bind_congr_on_support _
        intro action _
        apply bind_congr_on_support _
        intro next member
        apply ih next
        intro event done
        rw [config.step_cut selected.1 ready action next member, EventOrder.Cut.mem_complete]
        exact Or.inr (completed event done)

/-- One policy realizes a canonical head window followed by one common tail policy. -/
theorem exists_canonical_policy_splice
    (reference : graph.BehavioralProfile) (deviator : Player)
    (head tail : graph.BehavioralPolicy deviator) (start headCount tailCount : Nat)
    (bounded : start + headCount ≤ graph.order.eventCount) :
    ∃ policy : graph.BehavioralPolicy deviator, ∀ origin : graph.Config,
      origin.cut.IsPrefix start →
      graph.runPlan (graph.policyPlan (Function.update reference deviator policy)
        graph.canonicalScheduler) (headCount + tailCount) origin =
        (graph.runPlan (graph.policyPlan (Function.update reference deviator head)
          graph.canonicalScheduler) headCount origin).bind
          (graph.runPlan (graph.policyPlan (Function.update reference deviator tail)
            graph.canonicalScheduler) tailCount) := by
  classical
  let policy : graph.BehavioralPolicy deviator := fun event actor observation active =>
    if event.val < start + headCount then head event actor observation active
    else tail event actor observation active
  let full := Function.update reference deviator policy
  let initial := Function.update reference deviator head
  let final := Function.update reference deviator tail
  have outside (config : graph.Config) (event : graph.EventId)
      (later : ¬ event.val < start + headCount) :
      actionDistribution full config event = actionDistribution final config event := by
    cases owned : (graph.nodes event).actor with
    | none => rw [actionDistribution_of_ownerless _ _ owned, actionDistribution_of_ownerless _ _
      owned]
    | some owner =>
        rw [actionDistribution_of_actor _ _ owned, actionDistribution_of_actor _ _ owned]
        by_cases inactive : owner ∈ config.disqualified
        · rw [dite_eq_left inactive, dite_eq_left inactive]
        · rw [dite_eq_right inactive, dite_eq_right inactive]
          by_cases same : owner = deviator
          · subst owner
            simp only [full, final, Function.update_self, policy, ite_eq_right later]
          · simp only [full, final, Function.update_of_ne same]
  refine ⟨policy, ?_⟩
  intro origin ordered
  have headEq : graph.runPlan (graph.policyPlan full graph.canonicalScheduler) headCount origin =
      graph.runPlan (graph.policyPlan initial graph.canonicalScheduler) headCount origin := by
    apply runPlan_canonical_prefix_congr _ _ headCount start origin ordered bounded
    intro event _lower upper owner actor observation active
    by_cases same : owner = deviator
    · subst owner
      simp only [full, initial, Function.update_self, policy, ite_eq_left upper]
    · simp only [full, initial, Function.update_of_ne same]
  change graph.runPlan (graph.policyPlan full graph.canonicalScheduler)
    (headCount + tailCount) origin = _
  rw [graph.runPlan_add _ headCount tailCount origin, headEq]
  apply bind_congr_on_support _
  intro next reached
  apply runPlan_congr_of_actionDistribution graph.canonicalScheduler
    (fun event => event.val < start + headCount) outside tailCount next
  intro event earlier
  exact ((runPlan_canonical_isPrefix initial headCount start origin ordered bounded next
    reached).2 event).mpr earlier

end Vegas.EventGraph
