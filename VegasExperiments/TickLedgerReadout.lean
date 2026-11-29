module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerAdvanceLaw
public import VegasExperiments.TickLedgerSettlement
public import GameTheoryExtensions.Analysis.Protocol.StoppedReadout

@[expose] public section

/-! # Whole-run readout from local continuation equations -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (timeouts : EventTimeouts setup.informationGraph)
  (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
  (reference : setup.informationGraph.BehavioralProfile)

local notation "compiled" => compiledContract (Watcher := Watcher) setup timeouts
local notation "machine" => TickLedger.protocol service (compiled)
local notation "model" => game setup timeouts service

/-- The abstract continuation reports the same typed terminal readout
as the compiler, without inspecting physical timing or traffic. -/
def graphReadoutLaw (state : setup.informationGraph.Config) :
    PMF (Option (Config Player L setup.program.terminalCtx)) := by
  classical
  exact (canonicalContinuation reference state).map (fun final =>
    if done : final.cut.Terminal then
      some (setup.graphReadout setup.informationDependencies ⟨final, done⟩)
    else none)

def canonicalReadoutLaw (state : (machine).State) :
    PMF (Option (Config Player L setup.program.terminalCtx)) :=
  state.elim ((compiled).initial.bind (fun app => graphReadoutLaw setup reference app.config))
    (fun world => graphReadoutLaw setup reference world.app.config)

private theorem canonicalReadout_at_initial
    (profile : Profile (model).behavioralSignature) (history : (machine).History)
    (before : history.state = none) :
    ((model).runBehavioralFrom profile 1 history).bind
        (fun next => canonicalReadoutLaw setup timeouts service reference next.state) =
      canonicalReadoutLaw setup timeouts service reference history.state := by
  have running : ¬ (machine).terminal history.state := by
    rw [before]
    exact not_false
  rw [(model).runBehavioralFrom_succ_of_not_terminal profile 0 running, PMF.bind_bind]
  calc
    _ = ((model).behavioralJoint profile history.trace running).bind
        (fun _ => canonicalReadoutLaw setup timeouts service reference none) := by
      apply bind_congr_on_support _
      intro draw _
      rw [bindOnSupport_bind]
      have init (state : (machine).State) (choice : {joint // (machine).Legal state joint})
          (empty : state = none) :
          (machine).step state choice =
            (compiled).initial.map (fun app => some (TickLedger.State.start app)) := by
        cases empty
        rfl
      calc
        _ = ((machine).step history.state draw).bind
            (canonicalReadoutLaw setup timeouts service reference) := by
          apply bindOnSupport_eq_bind_of_eq_on_support
          intro reached supported
          rw [InformationModel.runBehavioralFrom, ExecutionProtocol.runRandomizedFor_zero,
            PMF.pure_bind]
          rfl
        _ = _ := by rw [init history.state draw before, PMF.bind_map]; rfl
    _ = _ := by rw [PMF.bind_const, before]

/-- Local laws at supported, initialized decisions suffice for honest
readout equality at settlement. The initial draw and terminal readout
are checked using the actual compiler's definitions. -/
theorem run_readout_eq_of_local_laws
    (enough : setup.informationGraph.order.eventCount * deadlineSpan timeouts ≤ service.settle)
    (profile : Profile (model).behavioralSignature)
    (localLaw : ∀ elapsed history, history ∈ ((model).runBehavioral profile elapsed).support →
      history.state.isSome →
      ((model).runBehavioralFrom profile 1 history).bind
        (fun next => canonicalReadoutLaw setup timeouts service reference next.state) =
      canonicalReadoutLaw setup timeouts service reference history.state) :
    (((model).runBehavioral profile (service.settle + 1)).map (readout setup timeouts service)) =
      (compiled).initial.bind (fun app => graphReadoutLaw setup reference app.config) := by
  let unfoldRead (history : (machine).History) :=
    canonicalReadoutLaw setup timeouts service reference history.state
  have atEach (elapsed : Nat) (history : (machine).History)
      (reached : history ∈ ((model).runBehavioral profile elapsed).support) :
      ((model).runBehavioralFrom profile 1 history).bind unfoldRead = unfoldRead history := by
    cases current : history.state with
    | none =>
        exact canonicalReadout_at_initial setup timeouts service reference profile history current
    | some world => exact localLaw elapsed history reached (by simp [current])
  have across := (model).runBehavioralFrom_bind_eq_of_oneStep profile (machine).initHistory
    unfoldRead atEach (service.settle + 1)
  refine Eq.trans ?_ across
  rw [← PMF.bind_pure_comp]
  apply bind_congr_on_support _
  intro history reached
  have settled := run_readout_isSome setup timeouts service enough profile history reached
  cases current : history.state with
  | none =>
      simp only [readout, current, Option.map_none, readConfig, Option.bind_none] at settled
      cases settled
  | some world =>
      have done : world.app.config.cut.Terminal := by
        by_contra incomplete
        simp only [readout, current, Option.map_some, readConfig, Option.bind_some,
          dite_eq_right incomplete, Option.isSome_none, Bool.false_eq_true] at settled
      have endGraph := (world.app.config.terminal_iff_remaining_zero).mp done
      change PMF.pure (readConfig setup (history.state.map TickLedger.State.app)) =
        canonicalReadoutLaw setup timeouts service reference history.state
      rw [current]
      change PMF.pure (readConfig setup (some world.app)) =
        (canonicalContinuation reference world.app.config).map _
      rw [canonicalContinuation, endGraph, EventGraph.runPlan, PMF.pure_map]
      rfl

end VegasExperiments.TickLedgerCompiler
