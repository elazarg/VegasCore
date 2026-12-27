module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Prefix.BindingObservation
public import Vegas.Ledger.Concurrent.BindingRecords
public import Vegas.Ledger.Concurrent.HonestPrefix
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.Ledger.Client.FirstTurnMixture

@[expose] public section

/-! # Drawing a later commitment before the run

If the earlier commitments of a player in a run of commitments are fixed, then what it sees at its
next one is determined. Its action there can be drawn before the run starts, while the other clients
are arbitrary.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- At its turn, the player draws its commitment as in the program at the point `ghost`, if the two
have the same earlier actions of that player. -/
private theorem referencePolicy_of_binding_paths
    (relaxed : graph.RevealRelaxedOrdered) (profile : graph.BehavioralProfile)
    {seed : graph.Inputs} {origin ghost : graph.Config} {start : Nat}
    (originReach : origin.Reachable seed) (ordered : origin.cut.IsPrefix start)
    {current : (app).Execution}
    (currentPath : Relation.ReflTransGen Config.Step origin current.application.config)
    (ghostPath : Relation.ReflTransGen Config.Step origin ghost)
    {who : Player} {event : graph.EventId} (owned : graph.actor? event = some who)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (currentReady : current.application.config.cut.Ready event)
    (currentActive : who ∉ current.application.config.disqualified)
    (ghostReady : ghost.cut.Ready event) (ghostActive : who ∉ ghost.disqualified)
    (bindings : ∀ prior : graph.EventId, start ≤ prior.val → prior.val < event.val →
      ∃ owner payload, graph.outputLayout prior = .binding owner payload)
    (own : ∀ prior : graph.EventId, prior.val < event.val → graph.actor? prior = some who →
      completionOf current.application.config prior = completionOf ghost prior) :
    referencePolicy deadlines leaks (graph.prefixProfile profile) who (current.logs who)
        (current.observe (app) who) =
      (actionDistribution (graph.prefixProfile profile) ghost event).map
        (canonicalResponse deadlines leaks who (current.logs who) (current.observe (app) who)
          event) := by
  have turn := current.application.ownTurn?_of_ready (relaxed.actorSerial event) currentReady owned
  have law := prefixProfile_actionDistribution_of_binding_paths relaxed profile origin
    current.application.config ghost start originReach ordered currentPath ghostPath who event
    owned notPublication currentReady ghostReady currentActive ghostActive bindings own
  rw [referencePolicy_at_turn
    (graph.prefixProfile profile) who current event turn owned,
    dite_eq_right currentActive]
  rw [actionDistribution_of_actor _ _ owned, dite_eq_right currentActive] at law
  exact congrArg (PMF.map _) law

/-- **A later commitment can be drawn first.** The point `ghost` of the program has the earlier
commitments of the run, and `owner` is certain to repeat its own. Then its action at `event` may be
drawn at `ghost`, before the ledger runs. -/
theorem turnPolicy_binding_prefix_mixture
    {horizon turns start : Nat} {builder : (app).Builder} {bound : graph.EventId → Nat}
    {honest : Player → Prop} (relaxed : graph.RevealRelaxedOrdered)
    (profile : graph.BehavioralProfile) {owner : Player} (member : honest owner)
    {event : graph.EventId} (owned : graph.actor? event = some owner)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    {players : Player → (app).Policy}
    (follows : players owner = turnPolicy deadlines leaks bound turns
      firstTurnTiming (graph.prefixProfile profile) owner)
    (stop : (app).Execution → Prop) [DecidablePred stop] {execution : (app).Execution}
    (began : HonestPrefix inputs horizon builder bound honest start execution)
    {ghost : graph.Config}
    (ghostPath : Relation.ReflTransGen Config.Step execution.application.config ghost)
    (ghostReady : ghost.cut.Ready event) (ghostActive : owner ∉ ghost.disqualified)
    (bindings : ∀ prior : graph.EventId, start ≤ prior.val → prior.val < event.val →
      ∃ actor payload, graph.outputLayout prior = .binding actor payload)
    (fixed : CommitsFrom (graph.prefixProfile profile) (· = owner) start event.val ghost) :
    (app).runUntilHorizon builder players stop horizon execution =
      (actionDistribution (graph.prefixProfile profile) ghost event).bind fun action =>
        (app).runUntilHorizon builder
          (Function.update players owner (turnPolicy deadlines leaks bound turns firstTurnTiming
            (fixAction (graph.prefixProfile profile) event action) owner)) stop horizon
          execution := by
  classical
  let reference := graph.prefixProfile profile
  obtain ⟨seed, initialReach⟩ := began.reachable
  obtain ⟨trace⟩ := began.trace
  have startBefore : start ≤ event.val := by
    by_contra earlier
    have completed : event ∈ execution.application.config.cut.completed :=
      (began.ordered.2 event).mpr (by omega)
    exact ghostReady.1 (Config.Step.path_completed_mono ghostPath completed)
  refine turnPolicy_mixture (remaining := 0) builder bound reference owner event players follows
    stop _
    (fun current =>
      (∃ used, current ∈ ((app).runRounds builder players used execution).support) ∧
        Relation.ReflTransGen Config.Step execution.application.config current.application.config)
    ?_ ?_ execution (by rwa [Nat.zero_add]) ⟨⟨0, by
      simp only [ReactiveApplication.runRounds, PMF.mem_support_pure_iff]⟩, .refl⟩ ?_
  · intro left current currentTrace valid _ selected middle moved turn
    have sameApplication := activation_application (deadlines := deadlines) leaks current middle
        owner moved
    have middleReady : middle.application.config.cut.Ready event :=
      (middle.application.publicView_eventReady event).mp
        (middle.application.publicView.ownTurn?_spec owner event turn).1
    have currentReady : current.application.config.cut.Ready event := by
      rwa [sameApplication] at middleReady
    have currentActive : owner ∉ current.application.config.disqualified :=
      current.application.active_of_ready_owned
        (legalFacts deadlines leaks inputs horizon builder _ currentTrace).quiescent currentReady
          owned
    have middlePath : Relation.ReflTransGen Config.Step execution.application.config
        middle.application.config := by
      rw [sameApplication]
      exact valid.2
    refine referencePolicy_of_binding_paths relaxed profile initialReach began.ordered middlePath
      ghostPath owned notPublication middleReady (by rwa [sameApplication]) ghostReady ghostActive
      bindings ?_
    intro prior earlier actor
    by_cases old : prior.val < start
    · have completed : prior ∈ execution.application.config.cut.completed :=
        (began.ordered.2 prior).mpr old
      obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
        ((completionOf_isSome_iff execution.application.config prior).mpr completed)
      rw [Config.Step.path_completionOf_of_some middlePath prior record found,
        Config.Step.path_completionOf_of_some ghostPath prior record found]
    · have lower : start ≤ prior.val := Nat.le_of_not_gt old
      obtain ⟨actual, payload, binding⟩ := bindings prior lower earlier
      obtain rfl : actual = owner := Option.some.inj
        ((EventCode.actor_eq_of_binding (graph.nodes prior) binding).symm.trans actor)
      obtain ⟨result, commits, committed⟩ := fixed prior lower earlier actual payload binding rfl
      have priorCompleted : prior ∈ current.application.config.cut.completed :=
        (relaxed.ready_visible_iff current.application.config.cut currentReady owned
          (EventCode.output_visible_of_actor (graph.nodes prior) actual actor)
          (IndependentReveals.not_of_not_publication_right notPublication)
          (IndependentReveals.not_of_not_publication_left notPublication)).mpr earlier
      obtain ⟨used, reached⟩ := valid.1
      have recorded := (fixed_commitment_recorded commits follows began.toHonestHistory member
        (began.untouched prior lower) (fun completed => old ((began.ordered.2 prior).mp completed))
        reached priorCompleted).resolve_left currentActive
      rw [sameApplication]
      exact recorded.record.trans committed.record.symm
  · intro left current _ valid _ next reached
    refine ⟨?_, valid.2.trans
      (reactive_round_graph_steps deadlines leaks builder players current next reached)⟩
    obtain ⟨used, before⟩ := valid.1
    refine ⟨used + 1, ?_⟩
    rw [(app).runRounds_add builder players used 1, PMF.mem_support_bind_iff]
    exact ⟨current, before, by
      simpa only [ReactiveApplication.runRounds, PMF.bind_pure] using reached⟩
  · intro entry member turn
    exact began.untouched event startBefore owner entry member
      (entry.beforeView.application.publicView.ownTurn?_spec owner event turn).1

end Vegas
