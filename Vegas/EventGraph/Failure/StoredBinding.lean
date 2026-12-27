module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Failure.BindingSubmission
public import Vegas.EventGraph.Information.Commitment
public import Vegas.EventGraph.Canonical.PolicyPatch

@[expose] public section

/-! # Freezing binding policies at stored prefix results

A stored configuration fixes earlier binding kernels while leaving the current
source head and every other event unchanged. One supported head completion
extends this frozen prefix by one ordinary policy patch.
-/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

namespace EventField

variable {Player : Type} {L : IExpr}

/-- Freeze a binding at its stored result, with an accepted failure for a missing output.
Other node laws are unchanged. -/
def storedBindingDistribution : (field : EventField Player L) → Option field.Value →
    PMF field.Action → PMF field.Action
  | .binding _ _, stored, _ => PMF.pure (some (stored.getD .failure))
  | .publicData _, _, original | .privateInput _ _, _, original
  | .publication _, _, original => original

@[simp] theorem storedBindingDistribution_binding (owner : Player) (payload : L.Ty)
    (stored : Option (PublicationResult (L.Val payload)))
    (original : PMF (Option (PublicationResult (L.Val payload)))) :
    storedBindingDistribution (.binding owner payload) stored original =
      PMF.pure (some (stored.getD .failure)) := rfl

/-- Frozen binding laws always submit, including the off-support missing-output branch. -/
theorem storedBindingDistribution_submits (field : EventField Player L)
    (stored : Option field.Value)
    (original : PMF field.Action) (action : field.Action)
    (supported : action ∈ (field.storedBindingDistribution stored original).support) :
    field.Submitted action := by
  cases field with
  | binding owner payload =>
      rw [storedBindingDistribution, PMF.mem_support_pure_iff] at supported
      subst action
      rfl
  | publicData | privateInput | publication => trivial

/-- An available binding output freezes the prescribed submitted result exactly. -/
theorem storedBindingDistribution_eq_pure_of_binding {field : EventField Player L}
    {owner : Player} {payload : L.Ty} (binding : field = .binding owner payload)
    (stored : Option field.Value) (original : PMF field.Action)
    (value : PublicationResult (L.Val payload))
    (filled : stored = some (cast (congrArg Value binding.symm) value)) :
    field.storedBindingDistribution stored original =
      PMF.pure (cast (congrArg Action binding.symm) (some value)) := by
  cases binding
  change stored = some value at filled
  rw [filled]
  rfl

end EventField

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
variable (graph : Vegas.EventGraph Player L)

/-- Freeze precisely the earlier bindings in one source interval using existing outputs. -/
def freezeBindingsBefore (profile : graph.BehavioralProfile) (start rank : Nat)
    (ghost : graph.Config) : graph.BehavioralProfile :=
  fun who event actor observation active =>
    if start ≤ event.val ∧ event.val < rank then
      (graph.outputLayout event).storedBindingDistribution (ghost.outputs event)
        (profile who event actor observation active)
    else profile who event actor observation active

variable {graph}

theorem SubmitsBindings.freezeBindingsBefore {profile : graph.BehavioralProfile}
    (submits : graph.SubmitsBindings profile) (start rank : Nat) (ghost : graph.Config) :
    graph.SubmitsBindings (graph.freezeBindingsBefore profile start rank ghost) := by
  intro who event actor observation active action supported
  unfold Vegas.EventGraph.freezeBindingsBefore at supported
  split at supported
  · exact EventField.storedBindingDistribution_submits _ _ _ action supported
  · exact submits who event actor observation active action supported

/-- The current source head retains its original kernel until it is added to the prefix. -/
theorem freezeBindingsBefore_at_rank (profile : graph.BehavioralProfile) (start rank : Nat)
    (ghost : graph.Config) (who : Player) (event : graph.EventId)
    (actor : graph.actor? event = some who) (observation : graph.PlayerObservation who)
    (active : who ∉ observation.disqualified) (atRank : event.val = rank) :
    graph.freezeBindingsBefore profile start rank ghost who event actor observation active =
      profile who event actor observation active := by
  simp only [freezeBindingsBefore, atRank, lt_self_iff_false, and_false, ite_false]

@[simp] theorem freezeBindingsBefore_at_start (profile : graph.BehavioralProfile) (start : Nat)
    (ghost : graph.Config) : graph.freezeBindingsBefore profile start start ghost = profile := by
  funext who event actor observation active
  have outside : ¬ (start ≤ event.val ∧ event.val < start) := by omega
  simp only [freezeBindingsBefore, ite_eq_right outside]

/-- At the event, the owner commits to `result`, whatever it sees. -/
def CommitsTo (profile : graph.BehavioralProfile) {event : graph.EventId} {owner : Player}
    {payload : L.Ty} (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload)) : Prop :=
  ∀ observation active, profile owner event
    (EventCode.actor_eq_of_binding (graph.nodes event) binding) observation active =
      PMF.pure (cast (congrArg EventField.Action binding.symm) (some result))

/-- At the events from `start` to `finish`, the players in a set commit to what `table` has,
whatever they see. -/
def CommitsFrom (profile : graph.BehavioralProfile) (committing : Player → Prop)
    (start finish : Nat) (table : graph.Config) : Prop :=
  ∀ event : graph.EventId, start ≤ event.val → event.val < finish →
    ∀ owner payload (binding : graph.outputLayout event = .binding owner payload),
      committing owner → ∃ result, CommitsTo profile binding result ∧ table.Committed binding result

/-- A frozen commitment is the stored one, whatever its owner sees. -/
theorem freezeBindingsBefore_commitsTo (profile : graph.BehavioralProfile) (start rank : Nat)
    (ghost : graph.Config) {event : graph.EventId} (inside : start ≤ event.val ∧ event.val < rank)
    {owner : Player} {payload : L.Ty}
    (binding : graph.outputLayout event = .binding owner payload)
    (value : PublicationResult (L.Val payload))
    (filled : ghost.outputs event = some (cast (congrArg EventField.Value binding.symm) value)) :
    CommitsTo (graph.freezeBindingsBefore profile start rank ghost) binding value := by
  intro observation active
  rw [freezeBindingsBefore, ite_eq_left inside]
  exact EventField.storedBindingDistribution_eq_pure_of_binding binding _ _ value filled

/-- Once the commitments of an interval are frozen, all players commit to the stored ones. -/
theorem freezeBindingsBefore_commitsFrom (profile : graph.BehavioralProfile)
    (committing : Player → Prop) {start finish : Nat} {table : graph.Config}
    (committed : ∀ event : graph.EventId, start ≤ event.val → event.val < finish →
      ∃ owner payload, ∃ binding : graph.outputLayout event = .binding owner payload,
        ∃ result, table.Committed binding result) :
    CommitsFrom (graph.freezeBindingsBefore profile start finish table) committing start finish
      table := by
  intro event lower upper owner payload binding _
  obtain ⟨_, _, other, result, found⟩ := committed event lower upper
  obtain ⟨rfl, rfl⟩ := EventField.binding.inj (other.symm.trans binding)
  exact ⟨result, freezeBindingsBefore_commitsTo profile start finish table ⟨lower, upper⟩ binding
    result found.output, found⟩

/-- When a commitment is completed, freezing it fixes the action that was played. -/
theorem freezeBindingsBefore_succ (profile : graph.BehavioralProfile) (start : Nat)
    {before after : graph.Config} (event : graph.EventId) (later : start ≤ event.val)
    (ready : before.cut.Ready event) (action : graph.Action event)
    (moved : after ∈ (before.step event ready action).support) {owner : Player} {payload : L.Ty}
    (binding : graph.outputLayout event = .binding owner payload)
    (value : PublicationResult (L.Val payload))
    (chosen : action = cast (congrArg EventField.Action binding.symm) (some value))
    (filled : after.outputs event = some (cast (congrArg EventField.Value binding.symm) value)) :
    graph.freezeBindingsBefore profile start (event.val + 1) after =
      fixAction (graph.freezeBindingsBefore profile start event.val before) event action := by
  funext who current actor observation active
  by_cases same : current = event
  · subst current
    obtain rfl : owner = who := Option.some.inj
      ((EventCode.actor_eq_of_binding (graph.nodes event) binding).symm.trans actor)
    rw [fixAction_self, chosen]
    exact freezeBindingsBefore_commitsTo profile start (event.val + 1) after
      ⟨later, Nat.lt_succ_self _⟩ binding value filled observation active
  · rw [fixAction_of_ne _ _ same]
    have different : current.val ≠ event.val := fun equal => same (Fin.ext equal)
    have window : (start ≤ current.val ∧ current.val < event.val + 1) ↔
        (start ≤ current.val ∧ current.val < event.val) := by omega
    have outputs : after.outputs current = before.outputs current := by
      obtain ⟨result, _, rfl⟩ := PMF.support_map .. ▸ moved
      exact before.complete_output_of_ne event current ready action result same
    simp only [freezeBindingsBefore, window, outputs]

/-- Freezing reads only the stored binding outputs. -/
theorem freezeBindingsBefore_eq_of_outputs_eq (profile : graph.BehavioralProfile)
    (start rank : Nat) {left right : graph.Config} (same : left.outputs = right.outputs) :
    graph.freezeBindingsBefore profile start rank left =
      graph.freezeBindingsBefore profile start rank right := by
  funext who event actor observation active
  simp only [freezeBindingsBefore, same]

end Vegas.EventGraph
