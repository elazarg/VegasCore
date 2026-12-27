module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.EventIntervals
public import Vegas.Game.PrefixDeviation.Chance
public import Vegas.Game.PrefixDeviation.CommitmentRun
public import Vegas.Game.PrefixDeviation.Publication
public import Vegas.Game.SourceServiceFactorization

@[expose] public section

/-! # What a deviating client can gain on the ledger

Whatever the client does, a player of the program at its position can gain at least as much. The
proof goes backward through the program: the comparison holds at its end, and each random draw,
run of commitments and run of reveals carries it one step toward the start.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph Interaction GameTheory.Math.Probability EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}

/-- The comparison holds at every point of the program. -/
theorem bounded_at [Finite Player] (D : ClientDeviation setup Parameter)
    {Γ : SourceCtx Player L} {names : Finset VarId} {rest : SourceProgram Player L Γ names}
    {rank : Nat} (point : ProgramPoint setup D.profile rest rank) : D.BoundedAt point := by
  generalize size : D.graph.order.eventCount - rank = left
  induction left using Nat.strong_induction_on generalizing Γ names rest rank with
  | ind left ih =>
    have total : rank + eventCount rest = D.graph.order.eventCount := point.count_eq
    have later {finish : Nat} (after : rank < finish) (bounded : finish ≤ D.graph.order.eventCount)
        {Δ : SourceCtx Player L} {names : Finset VarId} {tail : SourceProgram Player L Δ names}
        (last : ProgramPoint setup D.profile tail finish) : D.BoundedAt last :=
      ih _ (by omega) last rfl
    cases rest with
    | ret payoff => exact .ended point rfl
    | sample name fresh distribution next =>
        exact .sample point (later (by omega) (by simp only [eventCount] at total; omega) _)
    | commit name owner fresh guard next =>
        have hidden : ¬ (D.graph.outputLayout point.event).IsPublic := by
          rw [show D.graph.outputLayout point.event = _ from point.commit_layout]
          exact fun impossible => impossible
        obtain ⟨finish, commits⟩ := exists_commitRun hidden
        rw [point.event_val] at commits
        exact .commits commits (later commits.nonempty commits.bounded)
    | reveal published owner name fresh selected unresolved next =>
        have publication : (D.graph.outputLayout point.event).IsPublication := by
          rw [show D.graph.outputLayout point.event = _ from point.reveal_layout]
          trivial
        obtain ⟨finish, reveals⟩ := exists_revealRun publication
        rw [point.event_val] at reveals
        exact .reveals point reveals (later reveals.nonempty reveals.bounded)

variable (D : ClientDeviation setup Parameter)

/-- Both runs before anything has happened. -/
private abbrev start (initial : State L setup.context) : D.Run setup.context where
  source := Config.initial initial
  ghost := EventGraph.Config.initial (graph := setup.informationGraph) (setup.eventInputs initial)
  members := D.reference
  execution := ReactiveApplication.Execution.initial D.app
    (EventGraphRuntime.State.initial (graph := D.graph) (setup.eventInputs initial))

private theorem start_at {initial : State L setup.context}
    (supported : initial ∈ setup.initialDistribution.support) :
    (D.start initial).At (.whole setup D.profile) where
  position := {
    reads := ⟨rfl, rfl, SourceCheckpoint.initial setup initial⟩
    reachable := ⟨setup.eventInputs initial, .initial⟩
    history := by
      have legal : setup.intendedProtocol.Legal setup.intendedProtocol.initHistory.state
          (fun _ => none) := setup.intendedProtocol.legal_of_legalOption
            (fun impossible => impossible) (fun _ impossible => impossible)
      have reached : some (ProtocolState.entry setup.program (Config.initial initial)) ∈
          (setup.intendedProtocol.step setup.intendedProtocol.initHistory.state
            ⟨_, legal⟩).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨initial, supported, rfl⟩
      exact ⟨setup.intendedProtocol.initHistory.extend legal reached, rfl⟩ }
  submits := D.graph.submitsBindings_submitProfile _
  future := fun _ _ _ _ _ _ => rfl
  boundary := by
    refine ⟨?_, EventOrder.Cut.empty_isPrefix _, fun _ _ _ _ member => by cases member⟩
    change _ ∈ (D.app.roundsFrom (serviceInitialDistribution setup D.deps) D.scheduler _ 0).support
    simp only [ReactiveApplication.roundsFrom, ReactiveApplication.runRounds,
      serviceInitialDistribution]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨initial, supported, rfl⟩,
      (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  within := Nat.zero_le _
  key := rfl

/-- **A deviating client gains no more than a player of the program can.** Private inputs may be
correlated, and the client may use everything it has seen. -/
theorem bounded [Finite Player] :
    ∃ policy : setup.informationGraph.BehavioralPolicy D.focal,
      expect (D.app.roundsFrom (serviceInitialDistribution setup D.deps) D.scheduler
        (D.players D.reference) D.horizon) D.ledgerPayoff ≤
      expect ((setup.graphInputs setup.informationDependencies).bind
        (setup.informationGraph.runPolicies setup.informationGraph.canonicalScheduler
          (Function.update (setup.informationGraph.prefixProfile D.reference) D.focal policy)))
        D.programPayoff := by
  obtain ⟨noise, factor⟩ := source_initial_traffic_factorization setup
    (deps := D.deps) (duration := D.duration) D.leaks D.focal
  obtain ⟨policy, compare⟩ := D.bounded_at (.whole setup D.profile)
    (setup.initialDistribution.map D.start)
    (fun run member => by
      obtain ⟨initial, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact D.start_at supported)
    ⟨noise, by
      have tagged := congrArg (PMF.map fun seen : Config Player L setup.context × _ =>
        ((seen.1, EventGraph.Config.initial (graph := setup.informationGraph)
          (setup.eventInputs seen.1.state)), seen.2)) factor
      rw [PMF.map_comp, PMF.map_bind, PMF.bind_map] at tagged
      rw [PMF.map_comp, PMF.map_comp, PMF.bind_map]
      refine tagged.trans (bind_congr_on_support _ fun initial _ => ?_)
      exact PMF.map_comp _ _ _⟩
  refine ⟨policy, ?_⟩
  have count : setup.informationGraph.order.eventCount = eventCount setup.program := rfl
  simpa only [count, Function.comp_def, ReactiveApplication.roundsFrom, Setup.graphInputs,
    serviceInitialDistribution, PMF.bind_map, ReactiveApplication.runToHorizon, Run.finish,
    ReactiveApplication.Execution.initial, List.length_nil, Nat.sub_zero, EventGraph.runPolicies,
    EventGraph.run] using compare

end ClientDeviation

end Vegas
