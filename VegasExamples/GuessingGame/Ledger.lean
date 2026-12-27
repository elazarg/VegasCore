module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.FiniteAssessment
public import Interaction.Packet.LatestInclusion
public import Interaction.Menu.OwnPlay
public import GameTheory.Analysis.Protocol.SequentialExistence
public import VegasExamples.GuessingGame.Program
public import Vegas.Game.Graph.Charge
public import Vegas.Ledger.Menu.FiniteResponses

@[expose] public section

/-! # A ledger on which a late packet may be left out

The builder follows a calendar (`Vegas.Examples.GuessingGame.calendar`). Each player has a turn at
once, and what it sends enters the next block. After a tick of the clock each player has a second
turn. The packet that Bob sends at this turn enters a block in time, too. For Alice there is a
risk: if Bob's commitment is not on the ledger yet, then with probability `risk` the packet of
Alice only gets into the block after the deadline. The deadline comes with the next tick.
Later both players have a turn for opening their commitments.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

/-- The time for an event, in ticks after it became ready. -/
def patience (event : graph.EventId) : ℕ := if event.val < 2 then 2 else 3

abbrev deadlines : EventTimeouts graph := ledgerTimeouts setup dependencies patience

abbrev Leaks := MessageNetwork.ObservationRule Player (WitnessedPacket graph)

/-- What the builder does at one step. -/
inductive Duty where
  /-- Give a player a turn. -/
  | turn (who : Player)
  /-- Make a block that takes the latest packet of a player. -/
  | block (who : Player)
  /-- Make a block that may leave out the packet of Alice. -/
  | lottery
  | tick
  /-- Close an event whose time is over. -/
  | close (event : Fin 4)
  | rest
  deriving DecidableEq

def calendar : ℕ → Duty
  | 0 | 5 | 13 => .turn alice
  | 1 | 12 | 14 => .block alice
  | 2 | 7 | 15 => .turn bob
  | 3 | 8 | 16 => .block bob
  | 6 => .lottery
  | 4 | 9 | 17 | 18 | 19 => .tick
  | 10 => .close 0
  | 11 => .close 1
  | 20 => .close 2
  | 21 => .close 3
  | _ => .rest

/-- The lottery that leaves out nothing. -/
def safe : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩

variable (risk : Set.Icc (0 : ℝ) 1) (leaks : Leaks)

abbrev app := reactiveApplication deadlines leaks
abbrev initial : PMF (app leaks).State := ledgerInitialDistribution setup dependencies

/-- How the builder fulfills a duty. -/
def perform (duty : Duty) (view : (app leaks).EnvironmentView) : PMF (app leaks).Command :=
  match duty with
  | .turn who => PMF.pure (.activate who)
  | .block who => PMF.pure ((app leaks).includeLatest who view)
  | .lottery =>
      if commit bob ∈ view.application.observation.completionOrder then
        PMF.pure ((app leaks).includeLatest alice view)
      else mix risk.1 risk.2.1 risk.2.2 (PMF.pure .wait)
        (PMF.pure ((app leaks).includeLatest alice view))
  | .tick => PMF.pure (.application .advanceClock)
  | .close event => PMF.pure (.application (.expire event))
  | .rest => PMF.pure .wait

def builder : (app leaks).Builder := fun past view =>
  perform risk leaks (calendar past.length) view

abbrev horizon := 22

theorem perform_finite (duty : Duty) (view : (app leaks).EnvironmentView) :
    (perform risk leaks duty view).support.Finite := by
  unfold perform
  split <;> try simp only [PMF.support_pure, Set.finite_singleton]
  split
  · simp only [PMF.support_pure, Set.finite_singleton]
  · refine Set.Finite.subset (Set.toFinite {.wait, (app leaks).includeLatest alice view}) ?_
    intro command member
    rcases support_mix_subset _ _ _ _ _ member with first | second
    · exact .inl ((PMF.mem_support_pure_iff _ _).mp first)
    · exact .inr ((PMF.mem_support_pure_iff _ _).mp second)

instance [leaks.FiniteSupport] :
    (app leaks).FiniteNature (initial leaks) (builder risk leaks) where
  toFiniteEnvironment := inferInstance
  initial_finite := ledgerInitialDistribution_support_finite setup dependencies
  builder_finite past view := perform_finite risk leaks (calendar past.length) view

/-- The values that a packet may carry. -/
def bounds : MessageBounds graph where
  candidateCount := horizon
  values := Finset.univ.image fun bit : Bool => (⟨.bool, bit⟩ : Raw simpleExpr)

/-- A player may send any packet, or none. -/
abbrev menu := bounds.rawMenu deadlines leaks

/-- The ledger as a game tree, with the information of the players. -/
abbrev model := (menu leaks).information (initial leaks) horizon (builder risk leaks)

/-- The payoffs of the ledger are those that the program gives to the published results. -/
def payoff (loss : ℝ) (state : (app leaks).ProtocolState) (who : Player) : ℝ :=
  state.elim 0 fun control => setup.graphConfigPayoff dependencies secret (utility loss)
    control.execution.application.config who

/-- The assessments of the ledger that are sequential equilibria if a state is worth `value` to the
players. -/
def IsEquilibriumFor [leaks.FiniteSupport] (value : Player → (app leaks).ProtocolState → ℝ)
    (assessment : (model risk leaks).BehavioralAssessment) : Prop :=
  assessment.IsSequentialEquilibrium
    ((menu leaks).decisionInformationAntichain (initial leaks) horizon (builder risk leaks))
    ((menu leaks).bounded (initial leaks) horizon (builder risk leaks)).wellFoundedHistories
    fun who h => value who h.state

/-- The assessments of the ledger that are sequential equilibria. -/
def IsEquilibrium [leaks.FiniteSupport] (loss : ℝ)
    (assessment : (model risk leaks).BehavioralAssessment) : Prop :=
  IsEquilibriumFor risk leaks (fun who state => payoff leaks loss state who) assessment

theorem equilibrium_exists [leaks.FiniteSupport] (loss : ℝ) :
    ∃ assessment, IsEquilibrium risk leaks loss assessment :=
  (model risk leaks).exists_sequentialEquilibrium
    ((menu leaks).decisionRecall (initial leaks) horizon (builder risk leaks))
    (fun _ _ => Classical.arbitrary _) _
    ((menu leaks).bounded (initial leaks) horizon (builder risk leaks)).wellFoundedHistories

end Vegas.Examples.GuessingGame
