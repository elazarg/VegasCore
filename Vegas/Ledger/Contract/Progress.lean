module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Invariant

@[expose] public section

/-! # Progress of the contract, whatever the builder does

Completion is monotone, the logical clock has an explicit tick count, and
unfinished events retain their ready time. These facts compose across
command-based and reactive message protocols.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

namespace State

/-- Proved transition facts: completed events persist, time advances by the
specified number of ticks, and a live event never loses its original deadline. -/
structure RunProgress (inputs : graph.Inputs) (ticks : Nat)
    (before after : State graph) : Prop where
  invariant : after.Invariant inputs
  completed : before.config.cut.completed ⊆ after.config.cut.completed
  clock : after.clock = before.clock + ticks
  activated : ∀ event entered, before.readySince event = some entered →
    event ∉ after.config.cut.completed → after.readySince event = some entered

theorem RunProgress.refl {inputs : graph.Inputs} {state : State graph}
    (invariant : state.Invariant inputs) : RunProgress inputs 0 state state :=
  ⟨invariant, Finset.Subset.refl _, by omega, fun _ _ same _ => same⟩

theorem RunProgress.trans {inputs : graph.Inputs} {first second : Nat}
    {before middle after : State graph}
    (left : RunProgress inputs first before middle)
    (right : RunProgress inputs second middle after) :
    RunProgress inputs (first + second) before after := by
  refine ⟨right.invariant, left.completed.trans right.completed, ?_, ?_⟩
  · rw [right.clock, left.clock, Nat.add_assoc]
  · intro event entered activated unfinished
    exact right.activated event entered
      (left.activated event entered activated (fun done => unfinished (right.completed done)))
      unfinished

theorem RunProgress.ready_or_completed {inputs : graph.Inputs} {ticks : Nat}
    {before after : State graph} (progress : RunProgress inputs ticks before after)
    (event : graph.EventId) (ready : before.config.cut.Ready event) :
    event ∈ after.config.cut.completed ∨ after.config.cut.Ready event := by
  by_cases done : event ∈ after.config.cut.completed
  · exact Or.inl done
  · exact Or.inr ⟨done, ready.2.trans progress.completed⟩

end State

theorem handle_progress (deadlines : EventDeadlines graph)
    (inputs : graph.Inputs) (state next : State graph)
    (message : Message Player (Packet graph)) (invariant : state.Invariant inputs)
    (accepted : handle deadlines state message = some next) :
    State.RunProgress inputs 0 state next := by
  refine ⟨handle_invariant deadlines state next message invariant accepted,
    handle_completed_subset deadlines state next message accepted, ?_, ?_⟩
  · simpa using (handle_clock_readySince deadlines state next message accepted).1
  · exact handle_readySince_of_not_completed deadlines state next message invariant accepted

/-- Sampling completes any ready chance event, independently of the builder. -/
theorem environmentStep_sample_complete (deadlines : EventDeadlines graph)
    (state next : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (chance : graph.actor? event = none)
    (supported : next ∈ (environmentStep deadlines state (.executeSample event)).support) :
    event ∈ next.config.cut.completed := by
  cases view : nodeView graph event with
  | bind owner payload outputEq codeEq | resolve owner payload binding checks outputEq codeEq =>
      have ownerEq := congrArg EventGraph.EventCode.actor codeEq
      rw [EventGraph.EventCode.actor_cast outputEq (graph.nodes event)] at ownerEq
      change graph.actor? event = some owner at ownerEq
      simp only [chance] at ownerEq
      contradiction
  | sample payload law outputEq codeEq =>
      rw [environmentStep_executeSample_eq deadlines state event ready
        payload law outputEq codeEq view, PMF.support_map] at supported
      obtain ⟨config, step, same⟩ := supported
      have configEq := congrArg State.config same
      rw [← configEq, EventGraph.Config.step_cut _ _ _ _ _ step]
      exact Finset.mem_insert_self _ _

/-- Expiry completes a ready strategic event once its original deadline is due. -/
theorem environmentStep_expire_complete (deadlines : EventDeadlines graph)
    (state next : State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) (strategic : (graph.actor? event).isSome = true)
    (entered : Nat) (activated : state.readySince event = some entered)
    (due : deadlines.duration event ≤ state.clock - entered)
    (supported : next ∈ (environmentStep deadlines state (.expire event)).support) :
    event ∈ next.config.cut.completed := by
  cases view : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have ownerEq := congrArg EventGraph.EventCode.actor codeEq
      rw [EventGraph.EventCode.actor_cast outputEq (graph.nodes event)] at ownerEq
      change graph.actor? event = none at ownerEq
      simp [ownerEq] at strategic
  | bind owner payload outputEq codeEq =>
      rw [environmentStep_expire_bind_eq deadlines state event ready
        entered activated due owner payload outputEq codeEq view,
        PMF.mem_support_pure_iff _ _] at supported
      rw [supported]
      exact Finset.mem_insert_self _ _
  | resolve owner payload binding checks outputEq codeEq =>
      rw [environmentStep_expire_resolve_eq deadlines state event ready
        entered activated due owner payload binding checks outputEq codeEq view,
        PMF.mem_support_pure_iff _ _] at supported
      rw [supported]
      exact Finset.mem_insert_self _ _

end Vegas.Ledger
