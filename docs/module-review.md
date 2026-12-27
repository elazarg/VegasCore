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
| [Bounded Bayes completion](../GameTheoryExtensions/Analysis/Protocol/Beliefs/BoundedBayesCompletion.lean) | Construct consistent beliefs with a common tremble for countable menus under a bounded horizon. At an unreached site the construction controls which histories can retain mass. |
| [Unilateral payoff bounds](../GameTheoryExtensions/Analysis/Protocol/Decisions/UnilateralPayoffBound.lean) | Prove a terminal payoff bound against adaptive policies from support closure and a one-step inequality for each pure request. This works without constructing a coupling to a source response. |
| [Pooled decisions](../GameTheoryExtensions/Analysis/Protocol/Decisions/PooledDecision.lean) | Test a single lottery across several information sites with different interpretations of each option. The criterion uses the assessment's conditional beliefs and allows zero-reach sites. |
| [Monetary exit](../Vegas/Game/Program/MonetaryExit.lean) | Determine when a fixed integer transfer realizes a specified exit utility. Two valuations after a disqualification for the same initial draw can rule out every draw-dependent exit. |
| [Asynchronous intended equilibria](../Vegas/Game/Nash/IntendedApproximate.lean) | Transfer an approximate Nash equilibrium of the intended game to turn-counted clients, given a bound on every ledger deviation against the first-turn clients. |
| [Audited clients as an implementation](../Vegas/Game/Client/Implementation.lean) and [distance from the attained laws](../GameTheoryExtensions/Analysis/Protocol/Transfer/ImplementationDistance.lean) | State preservation as implementation of a target law, with a separate choice of what else a candidate has to satisfy. An implementation that is faithful to the assessment is the same as a compilation certificate, and a law that no equilibrium attains has a positive distance from those that are attained. |
| [Compiled binding failure](../Vegas/Compile/Readout/BindingFailure.lean) | Trace a failed binding through its resolving publication to the owner's disqualification and positive failure count. This connects graph provenance to settlement. |

## Ledger execution and observation

| Modules | Why the distinction matters |
| --- | --- |
| [Stopped recovery](../Interaction/Trace/StoppedRecovery.lean) | `clientPolicy_runUntilHorizon` uses policy recovery from a supported execution to prove `firstTurn_client_event_config_distribution`. The separate terminal law starts at initialization and does not give this intermediate guarantee. |
| [Stopped prefixes](../Vegas/Ledger/ProgramOrder/StoppedPrefix.lean) and [source projection](../Vegas/Game/Ledger/PrefixDistribution.lean) | Stop the actual clients at the first completion of a chosen event. Recover the canonical rank prefix, the normalized source state and the original typed state and disqualifications. Automatic completion may advance beyond the chosen event. |
| [Initial decision](../Vegas/Ledger/ProgramOrder/InitialDecision.lean) | When a player's only decision is first, a graph policy reproduces the full configuration law of an arbitrary ledger deviation against a realizable reference. Later events can belong to other players. |
| [Ledger distance](../Interaction/Equilibrium/ImplementationDistance.lean) and [late-opening readout](../Vegas/Examples/LateOpeningLedger/ReadoutDistance.lean) | Transfer compactness to decoded client execution. In the late-opening game an unattainable typed readout has a nearest equilibrium law at positive distance for each strictly funded deposit. |
| [Finite fidelity](../Vegas/Game/Client/FiniteFidelity.lean) and [finite compilation](../Vegas/Game/Client/FiniteCompilation.lean) | Express one-packet fidelity atom by atom and build a client compilation from verified finite readouts. Applying this to exported tables still requires matching their indices and probabilities to a specific service. |

## Standalone games and clients

| Modules | Concrete check |
| --- | --- |
| [Monty Hall](../Vegas/Examples/MontyHall.lean) | Three doors, legal host choices and randomized tie breaking give a minimax switching value of 2/3. |
| [Commit timing](../Vegas/Examples/CommitTimingInformationSource.lean) | The honest source admits a sequential equilibrium, and Alice's expected value is 1/2 for every honest behavioral profile. |
| [Two-binding funding](../Vegas/Examples/TwoBindingFunding.lean) | At quarter coverage, the least deposits certified for coordination and Odds–Evens are 80 and 800 respectively. |
| [Matching client](../Vegas/Examples/Coordination/MatchingClient.lean) and [mismatch incentives](../Vegas/Examples/Coordination/MismatchIncentive.lean) | Check when matching strictly improves the receiver's payoff and bound the probability of a contrary publication required by a preserving equilibrium after disclosure. |
| [Protected publication](../Vegas/Examples/LateOpeningLedger/EquilibriumProtection.lean) | Under the strict forfeit inequality, every supported early execution of an equilibrium completes the sender's event at the protected opportunity. |
| [Off-path audit](../Vegas/Examples/OffPathAudit/Implementation.lean) | The same game and law admit faithful implementation and exclude faithful implementation with entirely rational strategy rows. |
| [Payments](../Vegas/Examples/ProgramPayments/Equilibrium.lean) and [ledger representation](../Vegas/Examples/ProgramPayments/Representation.lean) | Compare source and ledger Nash choices as the bonus changes. Two actual executions with equal graph configurations require different handles, so the configuration cannot determine the activation observation or opening. |

### Odds–Evens

* [Commitment observation](../Vegas/Examples/OddsEvens/CommitmentObservation.lean)
  checks the fair posterior at Odd's first ready activation.
  [Honest commitment](../Vegas/Examples/OddsEvens/HonestCommitment.lean)
  excludes premature opening evidence and identifies the policy at that turn.
  [Commitment payoff](../Vegas/Examples/OddsEvens/CommitmentPayoff.lean)
  characterizes optimal fair play by equality of the opposing success masses.
* [Settlement selection](../Vegas/Examples/OddsEvens/SettlementSelection.lean)
  obtains a sequential equilibrium with the fair payoff law and no supported
  disqualifications or failed publications.
* [Decision](../Vegas/Examples/OddsEvens/ExecutableClient.lean),
  [input](../Vegas/Examples/OddsEvens/ClientInput.lean),
  [opening](../Vegas/Examples/OddsEvens/ClientOpening.lean) and
  [output](../Vegas/Examples/OddsEvens/ClientOutput.lean) implement an activation
  driven by one coin. [Canonical slots](../Vegas/Ledger/Response/BoundedCanonicalSlot.lean)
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
  against the input, including the activation projection.
  [Replay tests](../Tools/FiniteClientReplayTests.lean) exercise the checker.
* [Typed witnesses](../Tools/FiniteClientWitness.lean) and
  [indexed witnesses](../Tools/IndexedClientWitness.lean) connect replay to
  [assessment rows](../GameTheoryExtensions/Analysis/Protocol/Finite/AssessmentRow.lean),
  [common trembles](../GameTheoryExtensions/Analysis/Protocol/Finite/Trembles.lean)
  and [finite assessment certificates](../GameTheoryExtensions/Analysis/Protocol/Finite/AssessmentCertificate.lean).
  [Finite observation](../GameTheoryExtensions/Math/Probability/FiniteObservation.lean)
  connects the sums over observation fibers to pushforward laws. The
  [finite client guide](finite-client-compilation.md) states the additional
  hypotheses for ledger equilibrium.

## Entry files

A file such as `Vegas/Ledger.lean` that only imports its folder needs no entry here.
The boundary check requires it to import the whole folder.
