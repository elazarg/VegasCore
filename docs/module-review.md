# Modules outside the paper and test paths

Use this guide to decide where a standalone result belongs and what would
be lost by dropping it. Each linked Lean file has a role in at least one of
two review queues.

* The import walk starts at `Paper`, `VegasTests`, `InteractionTests` and
  `GameTheoryExtensionsTests`. It finds modules those builds can omit, including
  examples, tools and library entry points.
* The declaration walk also starts at examples and tools. It follows constants
  through types and proofs, including private helpers. It can identify a
  library whose imports are needed but whose own results have no caller among
  these roots. For anonymous examples the walk also checks unambiguous name
  mentions. A missing edge is a reason to inspect a proof by hand.

Run `python3 scripts/report-unreached.py --check-review` after a warning-free
build. It checks the union of both queues against the Lean links on this page.
An entry should explain a concrete use or the mathematical distinction that
justifies keeping the module. Coverage of the list alone cannot verify that
explanation. See the [cleanup plan](repository-cleanup.md) for the inventory
and the [architecture guide](module-architecture.md) for the main proof paths.

## Standalone mathematical interfaces

| Modules | What they establish |
| --- | --- |
| [Incentive readouts](../GameTheoryExtensions/Analysis/IncentiveReadout.lean) | Push comparisons and simulations through randomized settlement. The recovery condition explains when observing the settlement preserves the converse implication. |
| [Bounded Bayes completion](../GameTheoryExtensions/Analysis/Protocol/BoundedBayesCompletion.lean) | Construct consistent beliefs with a common tremble for countable menus under a bounded horizon. At an unreached site the construction controls which histories can retain mass. |
| [Unilateral payoff bounds](../GameTheoryExtensions/Analysis/Protocol/UnilateralPayoffBound.lean) | Prove a terminal payoff bound against adaptive policies from support closure and a one-step inequality for each pure request. This works without constructing a coupling to a source response. |
| [Pooled decisions](../GameTheoryExtensions/Analysis/Protocol/PooledDecision.lean) | Test a single lottery across several information sites with different interpretations of each option. The criterion uses the assessment's conditional beliefs and allows zero-reach sites. |
| [Monetary exit](../Vegas/Game/MonetaryExit.lean) | Determine when a fixed integer transfer realizes a specified exit utility. Two post-default valuations for the same initial draw can rule out every draw-dependent exit. |
| [Asynchronous intended equilibria](../Vegas/Game/IntendedAsyncNash.lean) | Transfer an approximate Nash equilibrium of the intended game to turn-counted clients, given a bound on every native deviation against the first-turn clients. |
| [Audited clients as an implementation](../Vegas/Game/ClientImplementation.lean) and [distance from the attained laws](../GameTheoryExtensions/Analysis/Protocol/ImplementationDistance.lean) | State preservation as implementation of a target law, with a separate choice of what else a candidate has to satisfy. An implementation that is faithful to the assessment is the same as a compilation certificate, and a law that no equilibrium attains has a positive distance from those that are attained. |
| [Compiled binding failure](../Vegas/Compile/BindingFailure.lean) | Trace a failed binding through its resolving publication to the owner's default and positive failure count. This connects graph provenance to settlement. |

## Physical execution and observation

| Modules | Why the distinction matters |
| --- | --- |
| [Stopped recovery](../Interaction/ReactiveStoppedRecovery.lean) | `clientPolicy_runUntilHorizon` uses policy recovery from a supported execution to prove `firstTurn_client_event_config_distribution`. The separate terminal law starts at initialization and does not give this intermediate guarantee. |
| [Stopped prefixes](../Vegas/Pending/StoppedPrefixDistribution.lean) and [source projection](../Vegas/Game/SourceClientPrefixDistribution.lean) | Stop the actual clients at the first completion of a chosen event. Recover the canonical rank prefix, the normalized source state and the original typed state and public defaults. Automatic completion may advance beyond the chosen event. |
| [Initial decision](../Vegas/Pending/InitialDecisionSimulation.lean) | When a player's only decision is first, a graph policy reproduces the full configuration law of an arbitrary native deviation against a realizable reference. Later events can belong to other players. |
| [Physical distance](../Interaction/ReactiveImplementationDistance.lean) and [late-opening readout](../Vegas/Examples/LateOpeningLedger/ReadoutDistance.lean) | Transfer compactness to decoded client execution. In the late-opening game an unattainable typed readout has a nearest equilibrium law at positive distance for each strictly funded deposit. |
| [Finite fidelity](../Vegas/Game/FiniteClientFidelity.lean) and [finite compilation](../Vegas/Game/FiniteClientCompilation.lean) | Express one-packet fidelity atom by atom and build a client compilation from verified finite readouts. Applying this to exported tables still requires matching their indices and probabilities to a specific service. |

## Standalone games and clients

| Modules | Concrete check |
| --- | --- |
| [Monty Hall](../Vegas/Examples/MontyHall.lean) | Three doors, legal host choices and randomized tie breaking give a minimax switching value of 2/3. |
| [Commit timing](../Vegas/Examples/CommitTimingInformationSource.lean) | The honest source admits a sequential equilibrium, and Alice's expected value is 1/2 for every honest behavioral profile. |
| [Two-binding funding](../Vegas/Examples/TwoBindingFunding.lean) | At quarter coverage, the least deposits certified for coordination and Odds–Evens are 80 and 800 respectively. |
| [Matching client](../Vegas/Examples/Coordination/MatchingClient.lean) and [mismatch incentives](../Vegas/Examples/Coordination/MismatchIncentive.lean) | Check when matching strictly improves the receiver's payoff and bound the probability of a contrary publication required by a preserving equilibrium after disclosure. |
| [Protected publication](../Vegas/Examples/LateOpeningLedger/EquilibriumProtection.lean) | Under the strict forfeit inequality, every supported early execution of an equilibrium completes the sender's event at the protected opportunity. |
| [Off-path audit](../Vegas/Examples/OffPathAudit/Implementation.lean) | The same game and law admit faithful implementation and exclude faithful implementation with entirely rational strategy rows. |
| [Payment runtime](../Vegas/Examples/ProgramPayments/Runtime.lean) and [native representation](../Vegas/Examples/ProgramPayments/NativeRepresentation.lean) | Compare source and runtime Nash choices as the bonus changes. Two actual executions with equal graph configurations require different handles, so the configuration cannot determine the callback observation or opening. |
| [Late, droppable message](../Vegas/Examples/LateDrop.lean) | An entry point for the two versions of one game that differ only in a late opening. The paper states what is lost (`Vegas.Paper.lateDrop_result_lost`). |
| [Seen and dropped opening](../Vegas/Examples/DroppedOpening.lean) | An entry point for a compiled program whose decisions no sequential equilibrium of its one-packet game keeps (`Vegas.Paper.droppedOpening_decisions_lost`). |

### Waiting together

[The waiting game](../Vegas/Examples/WaitingGame.lean) is the program in which every sequential
equilibrium of the concurrent ledger excludes a player, although no play of the program does
(`Vegas.Examples.WaitingGame.equilibrium_excludes`). See
[why concurrency breaks sequential equilibrium](concurrent-sequential-equilibrium.md).

* [Program](../Vegas/Examples/WaitingGame/Program.lean) and
  [Ledger](../Vegas/Examples/WaitingGame/Ledger.lean) define the two games.
  [Results](../Vegas/Examples/WaitingGame/Results.lean),
  [Calendar](../Vegas/Examples/WaitingGame/Calendar.lean) and
  [Values](../Vegas/Examples/WaitingGame/Values.lean) say what can happen at each step whatever
  the players send, and what it is worth.
* [Clients](../Vegas/Examples/WaitingGame/Clients.lean),
  [Phases](../Vegas/Examples/WaitingGame/Phases.lean) and
  [Continuations](../Vegas/Examples/WaitingGame/Continuations.lean) compute what a player earns
  with a client that opens at a chosen turn, against any policy of the other player.
* [Deviations](../Vegas/Examples/WaitingGame/Deviations.lean),
  [Subgame](../Vegas/Examples/WaitingGame/Subgame.lean) and
  [Equilibrium](../Vegas/Examples/WaitingGame/Equilibrium.lean) apply these deviations at the
  start and in the subgame that begins when Alice stays silent.
* [Service](../Vegas/Examples/WaitingGame/Service.lean) proves that the builder is timely, and
  [Nash](../Vegas/Examples/WaitingGame/Nash.lean) applies the Nash theorem to the same ledger. There
  the compiled clients are a Nash equilibrium that excludes nobody
  (`Vegas.Examples.WaitingGame.nash_but_not_sequential`).
* [Subgame perfection](../GameTheoryExtensions/Analysis/Protocol/SequentialSubgamePerfection.lean)
  of sequential equilibria, its [form for ledger policies](../Interaction/ReactiveSubgames.lean) and
  [invariants of alternating turns](../Interaction/ReactiveTurnInvariant.lean) are general, and only
  this example and the next one use them.

### Guessing with a small risk

[The guessing game](../Vegas/Examples/GuessingGame.lean) is the program in which a builder that
leaves out one late packet with a small probability moves every sequential equilibrium at least one
half away from the program (`Vegas.Examples.GuessingGame.small_risk`). See
[why concurrency breaks sequential equilibrium](concurrent-sequential-equilibrium.md#the-guessing-game-on-the-ledger).

* [Program](../Vegas/Examples/GuessingGame/Program.lean) and
  [Ledger](../Vegas/Examples/GuessingGame/Ledger.lean) define the two games.
  [Blind](../Vegas/Examples/GuessingGame/Blind.lean) computes the law of the guess in the program.
* [Results](../Vegas/Examples/GuessingGame/Results.lean),
  [Calendar](../Vegas/Examples/GuessingGame/Calendar.lean) and
  [Values](../Vegas/Examples/GuessingGame/Values.lean) say what can happen at each step whatever
  the players send, and what it is worth.
* [Turns](../Vegas/Examples/GuessingGame/Turns.lean),
  [Runs](../Vegas/Examples/GuessingGame/Runs.lean) and
  [Plans](../Vegas/Examples/GuessingGame/Plans.lean) compute what the clients used as deviations
  achieve, against any policy of the other player.
* [Choices](../Vegas/Examples/GuessingGame/Choices.lean) shows that in equilibrium Alice opens,
  Alice commits once Bob has, and Bob's timing tells its bit.
  [FirstBlock](../Vegas/Examples/GuessingGame/FirstBlock.lean) and
  [Equilibrium](../Vegas/Examples/GuessingGame/Equilibrium.lean) conclude that no wrong guess is
  published (`Vegas.Examples.GuessingGame.equilibrium_right`).
* [Service](../Vegas/Examples/GuessingGame/Service.lean) proves that the builder is timely,
  [Nash](../Vegas/Examples/GuessingGame/Nash.lean) applies the Nash theorem to the same ledger, and
  [Separation](../Vegas/Examples/GuessingGame/Separation.lean) compares the two equilibrium notions.

### Odds–Evens

* [Commitment observation](../Vegas/Examples/OddsEvens/CommitmentObservation.lean)
  checks the fair posterior at Odd's first ready callback.
  [Honest commitment](../Vegas/Examples/OddsEvens/HonestCommitment.lean)
  excludes premature opening evidence and identifies the policy at that turn.
  [Commitment payoff](../Vegas/Examples/OddsEvens/CommitmentPayoff.lean)
  characterizes optimal fair play by equality of the opposing success masses.
* [Settlement selection](../Vegas/Examples/OddsEvens/SettlementSelection.lean)
  obtains a sequential equilibrium with the fair payoff law and no supported
  defaults or failed publications.
* [Decision](../Vegas/Examples/OddsEvens/ExecutableClient.lean),
  [input](../Vegas/Examples/OddsEvens/ClientInput.lean),
  [opening](../Vegas/Examples/OddsEvens/ClientOpening.lean) and
  [output](../Vegas/Examples/OddsEvens/ClientOutput.lean) implement a callback
  driven by one coin. [Canonical slots](../Vegas/Pending/BoundedCanonicalSlot.lean)
  support its bounded binding encoder.
* [Recall](../Vegas/Examples/OddsEvens/ClientRecall.lean) identifies the candidate
  slots a publication can use. [Admissibility](../Vegas/Examples/OddsEvens/ClientAdmissibility.lean)
  proves the responses fit the actual menu. [Execution](../Vegas/Examples/OddsEvens/ClientExecution.lean)
  checks equality of full prefix laws when either or both clients are installed,
  allowing arbitrary opponents.

## Validators and replay

[Tools](../Tools.lean) dispatches the [paper audit](../Tools/PaperAudit.lean)
and [witness checker](../Tools/CheckFiniteClientWitness.lean). These are
separate executable entry points so proof libraries stay independent of the
validators.

* [Tables](../Tools/FiniteClientTables.lean) and [rows](../Tools/FiniteClientRows.lean)
  load the finite inputs and check algebraic sampling cuts.
  [Replay](../Tools/FiniteClientReplay.lean) checks a joint rational assignment
  against the input, including the callback projection.
  [Replay tests](../Tools/FiniteClientReplayTests.lean) exercise the checker.
* [Typed witnesses](../Tools/FiniteClientWitness.lean) and
  [indexed witnesses](../Tools/IndexedClientWitness.lean) connect replay to
  [assessment rows](../GameTheoryExtensions/Analysis/Protocol/AssessmentRow.lean),
  [common trembles](../GameTheoryExtensions/Analysis/Protocol/FiniteTrembles.lean)
  and [finite assessment certificates](../GameTheoryExtensions/Analysis/Protocol/FiniteAssessmentCertificate.lean).
  [Finite observation](../GameTheoryExtensions/Math/Probability/FiniteObservation.lean)
  connects the sums over observation fibers to pushforward laws. The
  [finite client guide](finite-client-compilation.md) states the additional
  hypotheses for native equilibrium.

## Public imports

These files expose complete directory interfaces for downstream imports.
The boundary check requires each aggregator to cover its subtree. A proof
can import only the specific module it needs.

* [Game theory extensions](../GameTheoryExtensions.lean),
  [interaction](../Interaction.lean) and [Vegas](../Vegas.lean) are the
  public library roots. The first contains the theorem about
  [delivered games](../GameTheoryExtensions/Analysis/Protocol/Delivery.lean).
* Vegas exposes [expressions](../Vegas/Expr.lean), [source](../Vegas/Source.lean),
  [event graphs](../Vegas/EventGraph.lean), [compilation](../Vegas/Compile.lean),
  [pending messages](../Vegas/Pending.lean) and [games](../Vegas/Game.lean).
* [One-packet compilation](../Vegas/Game/OnePacket.lean) groups
  [replay](../Vegas/Game/OnePacket/Replay.lean),
  [choice](../Vegas/Game/OnePacket/Choice.lean), [history](../Vegas/Game/OnePacket/History.lean),
  [delivery](../Vegas/Game/OnePacket/Delivery.lean) and
  [raw assessment lifting](../Vegas/Game/OnePacket/Raw.lean).
* [Examples](../Vegas/Examples.lean) groups standalone games and the
  [auction](../Vegas/Examples/Auction.lean),
  [coordination](../Vegas/Examples/Coordination.lean),
  [late-opening](../Vegas/Examples/LateOpeningLedger.lean),
  [Odds–Evens](../Vegas/Examples/OddsEvens.lean) and
  [program payment](../Vegas/Examples/ProgramPayments.lean) families.
