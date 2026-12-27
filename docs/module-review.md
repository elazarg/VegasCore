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
| [Audited clients as an implementation](../Vegas/Game/Client/Implementation.lean) and [distance from the attained laws](../GameTheoryExtensions/Analysis/Protocol/Transfer/ImplementationDistance.lean) | State preservation as implementation of a target law, with a separate choice of what else a candidate has to satisfy. An implementation that is faithful to the assessment is the same as a compilation certificate, and a law that no equilibrium attains has a positive distance from those that are attained. |

## Ledger execution and observation

| Modules | Why the distinction matters |
| --- | --- |
| [Stopped recovery](../Interaction/Trace/StoppedRecovery.lean) | `clientPolicy_runUntilHorizon` uses policy recovery from a supported execution to prove `firstTurn_client_event_config_distribution`. The separate terminal law starts at initialization and does not give this intermediate guarantee. |
| [Ledger distance](../Interaction/Equilibrium/ImplementationDistance.lean) and [late-opening readout](../VegasExamples/LateOpeningLedger/ReadoutDistance.lean) | Transfer compactness to decoded client execution. In the late-opening game an unattainable typed readout has a nearest equilibrium law at positive distance for each strictly funded deposit. |

## Standalone games and clients

| Modules | Concrete check |
| --- | --- |
| [Monty Hall](../VegasExamples/MontyHall.lean) | Three doors, legal host choices and randomized tie breaking give a minimax switching value of 2/3. |
| [Commit timing](../VegasExamples/CommitTimingInformationSource.lean) | The honest source admits a sequential equilibrium, and Alice's expected value is 1/2 for every honest behavioral profile. |
| [Two-binding funding](../VegasExamples/TwoBindingFunding.lean) | At quarter coverage, the least deposits certified for coordination and Odds–Evens are 80 and 800 respectively. |
| [Matching client](../VegasExamples/Coordination/MatchingClient.lean) and [mismatch incentives](../VegasExamples/Coordination/MismatchIncentive.lean) | Check when matching strictly improves the receiver's payoff and bound the probability of a contrary publication required by a preserving equilibrium after disclosure. |
| [Expired opening](../VegasExamples/DroppedOpening/ExpiredOpening.lean) | At two first chances with the same view of the program, every sequential equilibrium of the raw ledger answers differently. So after a failure a client has to read more than the program, which decides what the holes of the [client language](client-language.md) may read. |
| [Client with holes](../GameTheoryExtensions/Analysis/Protocol/Delivery/Client.lean) and [the Nash policy as such a client](../Vegas/Game/Nash/PromptClient.lean) | The profiles that the delivery theorem constructs, and the policy of the Nash theorems, are one kind of client with different fillings. This is the first step towards one definition of a client, see the [client language](client-language.md). |
| [Any filling of the holes](../Vegas/Game/Nash/ClientFillings.lean) and [a deviation against clients](../GameTheoryExtensions/Analysis/Protocol/Delivery/Deviation.lean) | In the one-packet game with a fixed exit payoff, what a deviating player earns does not depend on how the others fill their holes. So the clients of a Nash equilibrium are a Nash equilibrium for every filling. On the bounded raw ledger this holds under a [funded count audit](../Vegas/Game/OnePacket/Raw/NashExtension.lean), for any behaviour after a forbidden packet. Its two general steps are [leaving a smaller menu](../Interaction/Menu/ExtraResponse.lean) and [renaming responses](../Interaction/Alias/Nash.lean). |
| [Protected publication](../VegasExamples/LateOpeningLedger/EquilibriumProtection.lean) | Under the strict forfeit inequality, every supported early execution of an equilibrium completes the sender's event at the protected opportunity. |
| [Off-path audit](../VegasExamples/OffPathAudit/Implementation.lean) | The same game and law admit faithful implementation and exclude faithful implementation with entirely rational strategy rows. |
| [Payments](../VegasExamples/ProgramPayments/Equilibrium.lean) and [ledger representation](../VegasExamples/ProgramPayments/Representation.lean) | Compare source and ledger Nash choices as the bonus changes. Two actual executions with equal graph configurations require different handles, so the configuration cannot determine the activation observation or opening. |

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
