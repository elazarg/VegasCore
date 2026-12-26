module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Program
public import Vegas.Game.GraphCharge
public import Vegas.Pending.ReactiveAsyncContract
public import Vegas.Pending.ReactiveCountAudit
public import Vegas.Pending.ReactiveFiniteResponses
public import GameTheory.Analysis.Protocol.SequentialExistence
public import GameTheoryExtensions.Analysis.Protocol.TerminalAudit
public import Interaction.ReactiveFiniteAssessment
public import Interaction.ReactiveOwnPlay

@[expose] public section

/-! # A ledger whose last block has one place

Each player has two turns. A packet that is sent at the first turn enters a block at once, and
nothing else competes with it. The second turns come after a tick of the clock, and one block
follows them (`Vegas.Examples.WaitingGame.lastPlace`). It has a single place. If one of the two
reveals is already over, then the place is for the other player. If both are open, then the
builder tosses a fair coin. After another tick the reveals that are still open expire.
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

/-- Both reveals expire two ticks after they become ready. -/
abbrev deadlines : EventTimeouts graph := serviceTimeouts setup dependencies fun _ => 2

abbrev Leaks := MessageNetwork.ObservationRule Player (WitnessedPacket graph)

variable (leaks : Leaks)

abbrev app := reactiveApplication deadlines leaks
abbrev initial : PMF (app leaks).State := serviceInitialDistribution setup dependencies

variable {leaks} in
/-- The latest waiting packet of a player, if there is one. -/
def includeLatest (who : Player) (view : (app leaks).EnvironmentView) : (app leaks).Command :=
  match view.network.pending.reverse.find? (fun message => message.sender == who) with
  | none => .wait
  | some message => .include message.id

variable {leaks} in
/-- The player that gets the place in the last block. -/
def lastPlace (view : (app leaks).EnvironmentView) : PMF Player :=
  if reveal alice ∈ view.application.observation.completionOrder then PMF.pure bob
  else if reveal bob ∈ view.application.observation.completionOrder then PMF.pure alice
  else mix (1 / 2) (by norm_num) (by norm_num) (PMF.pure alice) (PMF.pure bob)

def command (slot : ℕ) (view : (app leaks).EnvironmentView) : PMF (app leaks).Command :=
  match slot with
  | 0 | 5 => PMF.pure (.activate alice)
  | 1 => PMF.pure (includeLatest alice view)
  | 2 | 6 => PMF.pure (.activate bob)
  | 3 => PMF.pure (includeLatest bob view)
  | 4 | 8 => PMF.pure (.application .advanceClock)
  | 7 => (lastPlace view).map fun who => includeLatest who view
  | 9 => PMF.pure (.application (.expire (reveal alice)))
  | 10 => PMF.pure (.application (.expire (reveal bob)))
  | _ => PMF.pure .wait

def scheduler : (app leaks).Scheduler := fun past view => command leaks past.length view

abbrev horizon := 11

instance [leaks.FiniteSupport] : (app leaks).FiniteNature (initial leaks) (scheduler leaks) where
  toFiniteEnvironment := inferInstance
  initial_finite := serviceInitialDistribution_support_finite setup dependencies
  scheduler_finite past view := by
    change (command leaks past.length view).support.Finite
    unfold command
    split <;> try simp only [PMF.support_pure, Set.finite_singleton]
    rw [PMF.support_map]
    exact (Set.toFinite _).image _

/-- The values that a packet may carry. -/
def bounds : MessageBounds graph where
  candidateCount := horizon
  values := Finset.univ.image fun bit : Bool => (⟨.bool, bit⟩ : Raw simpleExpr)

/-- A player may send any packet, or none. -/
abbrev menu := bounds.rawMenu deadlines leaks

/-- The payoffs of the ledger: what the two results are worth according to the program, less the
deposit of a player that has sent a forbidden packet. -/
def payoff (loss reward : ℝ) (deposit : Player → ℝ) (state : (app leaks).ProtocolState)
    (who : Player) : ℝ :=
  TerminalAudit.utility
    (fun state who => state.elim 0 fun control =>
      setup.graphConfigPayoff dependencies (fun _ => ()) (utility loss reward)
        control.execution.application.config who)
    (app leaks).stateTraffic (countAudit deadlines leaks fun actual => PMF.pure actual) deposit
    state who

/-- The assessments of the ledger that are sequential equilibria. -/
def IsEquilibrium [leaks.FiniteSupport] (loss reward : ℝ) (deposit : Player → ℝ)
    (assessment : ((menu leaks).information (initial leaks) horizon
      (scheduler leaks)).BehavioralAssessment) : Prop :=
  assessment.IsSequentialEquilibrium
    ((menu leaks).decisionInformationAntichain (initial leaks) horizon (scheduler leaks))
    ((menu leaks).bounded (initial leaks) horizon (scheduler leaks)).wellFoundedHistories
    fun who h => payoff leaks loss reward deposit h.state who

theorem equilibrium_exists [leaks.FiniteSupport] (loss reward : ℝ) (deposit : Player → ℝ) :
    ∃ assessment, IsEquilibrium leaks loss reward deposit assessment :=
  ((menu leaks).information (initial leaks) horizon (scheduler leaks)).exists_sequentialEquilibrium
    ((menu leaks).decisionRecall (initial leaks) horizon (scheduler leaks))
    (fun _ _ => Classical.arbitrary _) _
    ((menu leaks).bounded (initial leaks) horizon (scheduler leaks)).wellFoundedHistories

end Vegas.Examples.WaitingGame
