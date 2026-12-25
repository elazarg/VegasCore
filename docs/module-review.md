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

| [Late, droppable message](../Vegas/Examples/LateDrop.lean): [game](../Vegas/Examples/LateDrop/Game.lean), [limits](../Vegas/Examples/LateDrop/Limits.lean), [beliefs](../Vegas/Examples/LateDrop/Beliefs.lean), [rationality](../Vegas/Examples/LateDrop/Rationality.lean) and [equilibria](../Vegas/Examples/LateDrop/Equilibria.lean) | Two versions of one game that differ only in a late opening. Offering it removes the decisions of a sequential equilibrium, and its result law when the insider's information is correlated with the sender's. |

### Record games

These modules prove that sending actions over a
[network](../Vegas/Game/RecordGame/Network/Basic.lean) preserves the law over final states
of every sequential equilibrium when records are independent and failures pay their owner
a fixed amount. Messages can be late, lost, and seen while pending. No paper result uses
them. They state the positive half of the late-message comparison.

* [Basic](../Vegas/Game/RecordGame/Basic.lean) defines the games,
  [protocol](../Vegas/Game/RecordGame/Protocol.lean) gives their histories and
  recall, and [play](../Vegas/Game/RecordGame/Play.lean) and
  [beliefs](../Vegas/Game/RecordGame/Beliefs.lean) compute outcomes and beliefs.
* [Equilibrium](../Vegas/Game/RecordGame/Equilibrium.lean) passes between
  sequential equilibria and limits of tables.
* [Deadlines](../Vegas/Game/RecordGame/Deadlines.lean) says where players may fail.
* [Timing](../Vegas/Game/RecordGame/Network/Timing.lean) says when a player sends,
  [weights](../Vegas/Game/RecordGame/Network/Weights.lean) and
  [beliefs](../Vegas/Game/RecordGame/Network/Beliefs.lean) show what the others learn from
  it, [values](../Vegas/Game/RecordGame/Network/Values.lean) compares payoffs, and
  [preservation](../Vegas/Game/RecordGame/Network/Preservation.lean) proves the theorem.
  [Mempool](../Vegas/Game/RecordGame/Network/Mempool.lean) is a network on which everyone
  sees pending messages.

The next modules apply the theorem to programs whose initial state is known and whose guards
accept everything.

* [Record form](../Vegas/Game/RecordGame/RecordForm/Basic.lean) says when a protocol is a
  record game. [Game](../Vegas/Game/RecordGame/RecordForm/Game.lean) builds that game,
  [results](../Vegas/Game/RecordGame/RecordForm/Results.lean) shows that both have the same
  results, and [failures](../Vegas/Game/RecordGame/RecordForm/Failures.lean) gives it
  deadlines.
* [Shared decisions](../GameTheoryExtensions/Analysis/Protocol/SharedDecisions.lean)
  carries sequential equilibria between two games with the same decisions, and
  [padding](../GameTheoryExtensions/Analysis/Protocol/Padding.lean) derives this
  from conditions on single steps when the games differ in forced moves.
* [Omission](../Vegas/Source/Omission.lean) shows that a player who follows the rules or omits
  an action fails only by omitting it. If the guards accept everything, then
  [every action is of this kind](../Vegas/Source/Unguarded.lean).
* The [record form of a program](../Vegas/Game/ProgramRecordGame.lean) and the
  [theorems over a network](../Vegas/Game/ProgramNetwork.lean) put these together.
  [Odds–Evens](../Vegas/Examples/OddsEvens/Network.lean) is an instance.

The next modules prepare the delivery theorem for programs in which players may omit an
action. They put no condition on guards.

* [Exits](../Vegas/Game/RecordGame/RecordForm/Exits.lean) treats games in record form in which
  players can leave, and says that leaving keeps the proportions of what the others may know. It
  uses the [weights](../Vegas/Game/RecordGame/RecordForm/Weights.lean) of plays. The game may
  offer [fewer actions](../Vegas/Game/RecordGame/RecordForm/Restriction.lean).
* In a [program](../Vegas/Game/ProgramExits.lean) a player leaves by omitting an action.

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
  [correlated bits](../Vegas/Examples/CorrelatedInitialBits.lean),
  [late-opening](../Vegas/Examples/LateOpeningLedger.lean),
  [Odds–Evens](../Vegas/Examples/OddsEvens.lean) and
  [program payment](../Vegas/Examples/ProgramPayments.lean) families.
