# Modules outside the paper and test paths

Use this guide to decide where a standalone result belongs and what would
be lost by dropping it. Each linked Lean file has a role in at least one of
two review queues.

* The import walk starts at `Paper`, `VegasTests` and `InteractionTests`. It finds modules those builds can omit, including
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
| [Distance from the attained laws](../Vegas/Game/Client/ImplementationDistance.lean) | The client game has compact equilibrium laws with finite nature and closed fidelity. Under outcome-only fidelity, any impossible law is separated by a positive distance. The general [distance theorem](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/ImplementationDistance.lean) applies to both ledger and non-ledger protocols. |

## Ledger execution and observation

| Modules | Why the distinction matters |
| --- | --- |
| [Ledger distance](../Interaction/Equilibrium/ImplementationDistance.lean) and [late-opening terminal configuration](../VegasExamples/LateOpeningLedger/OutcomeDistance.lean) | Transfer compactness to decoded client execution. In the late-opening game an unattainable terminal configuration has a nearest equilibrium law at positive distance for each strictly funded deposit. |

## Standalone games and clients

| Modules | Concrete check |
| --- | --- |
| [Monty Hall](../VegasExamples/MontyHall.lean) | Three doors, legal host choices and randomized tie breaking give a minimax switching value of 2/3. |
| [Commit timing](../VegasExamples/CommitTimingInformationSource.lean) | The honest source admits a sequential equilibrium, and Alice's expected value is 1/2 for every honest behavioral profile. |
| [Two-binding funding](../VegasExamples/TwoBindingFunding.lean) | At quarter coverage, the least deposits certified for coordination and Odds–Evens are 80 and 800 respectively. |
| [Matching client](../VegasExamples/Coordination/MatchingClient.lean) and [mismatch incentives](../VegasExamples/Coordination/MismatchIncentive.lean) | Check when matching strictly improves the receiver's payoff and bound the probability of a contrary publication required by a preserving equilibrium after disclosure. |
| [Expired opening](../VegasExamples/DroppedOpening/ExpiredOpening.lean) | At two first chances with the same view of the program, every sequential equilibrium of the raw ledger answers differently. So after a failure a client has to read more than the program, which decides what the filling of the [client](client-language.md) may read. |
| [Protected publication](../VegasExamples/LateOpeningLedger/EquilibriumProtection.lean) | Under the strict forfeit inequality, every supported early execution of an equilibrium completes the sender's event at the protected turn. |
| [Off-path audit](../VegasExamples/OffPathAudit/Implementation.lean) | The same game and law admit faithful implementation and exclude faithful implementation with entirely rational strategy rows. |
| [Payouts](../VegasExamples/ProgramPayouts/Equilibrium.lean) and [ledger representation](../VegasExamples/ProgramPayouts/Representation.lean) | Compare source and ledger Nash choices as the bonus changes. Two actual executions with equal graph configurations require different handles, so the configuration cannot determine the activation observation or opening. |

### Odds–Evens

* [Commitment observation](../VegasExamples/OddsEvens/CommitmentObservation.lean)
  checks the fair posterior at Odd's first ready activation.
  [Honest commitment](../VegasExamples/OddsEvens/HonestCommitment.lean)
  excludes premature opening evidence and identifies the policy at that turn.
  [Commitment payoff](../VegasExamples/OddsEvens/CommitmentPayoff.lean)
  characterizes optimal fair play by equality of the opposing success masses.
* [Settlement selection](../VegasExamples/OddsEvens/SettlementSelection.lean)
  obtains a sequential equilibrium with the fair payoff law and no supported
  disqualifications or failed publications.
* [Decision](../VegasExamples/OddsEvens/ExecutableClient.lean),
  [input](../VegasExamples/OddsEvens/ClientInput.lean),
  [opening](../VegasExamples/OddsEvens/ClientOpening.lean) and
  [output](../VegasExamples/OddsEvens/ClientOutput.lean) implement an activation
  driven by one coin. [Canonical slots](../Vegas/Ledger/Response/BoundedCanonicalSlot.lean)
  support its bounded binding encoder.
* [Recall](../VegasExamples/OddsEvens/ClientRecall.lean) identifies the candidate
  slots a publication can use. [Admissibility](../VegasExamples/OddsEvens/ClientAdmissibility.lean)
  proves the responses fit the actual menu. [Execution](../VegasExamples/OddsEvens/ClientExecution.lean)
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
  [assessment rows](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Finite/AssessmentRow.lean),
  [common trembles](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/Trembles.lean)
  and [finite assessment certificates](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/AssessmentCertificate.lean).
  [Finite observation](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Math/Probability/FiniteObservation.lean)
  connects the sums over observation fibers to pushforward laws. The
  [finite client guide](finite-client-compilation.md) states the additional
  hypotheses for ledger equilibrium.

## Entry files

A file such as `Vegas/Ledger.lean` that only imports its folder needs no entry here.
The boundary check requires it to import the whole folder.
