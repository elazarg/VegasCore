# Concurrent commitment preservation

The graph correspondence is checked in
[Graph/PrefixCorrespondence](../Vegas/Game/Graph/PrefixCorrespondence.lean). The ledger
correspondence `Vegas.ledger_compileAbstractExtension_isεNash_iff` is in
[Concurrent/Correspondence](../Vegas/Game/Concurrent/Correspondence.lean), with the
forfeit instance `Vegas.ledger_compileAbstractExtension_implements`. The
correspondences are pinned in [Paper.lean](../Paper.lean), which also states that the
concrete combined binding/reveal relaxation is a dependency choice. The ledger theorem uses the existing dependency-parametric
`Vegas.ledgerGame` and application.

## Checked scope

Both results are uniform over valid dependencies satisfying
`Vegas.EventGraph.RevealRelaxedOrdered`: retain public barriers, causal reads
and same-owner order, while permitting independent private bindings and
independent reveals to complete in either order. The combined instance is
`setup.dataflowGraph.bindingDependencies setup.revealDependencies`.
Private inputs may be correlated.

Payoffs are arbitrary up to one condition,
`Vegas.SourceProgram.Setup.FailuresUnprofitable`: a player that failed a reveal
receives at most its payoff in every completed play from the same initial state in
which no reveal failed. Then an abstract profile is an ε-Nash equilibrium exactly
when its clients are one, for the same payoffs. The converse needs no payoff
condition. A forfeit covering the utility spread, failure payouts and a low disqualification
payoff all meet the condition;
[Odds-Evens](../VegasExamples/OddsEvens/ConcurrentLedger.lean) meets it with its
declared payouts alone.

For every abstract ε-Nash equilibrium and every supplied extension under the
full admission rule, the ledger first-turn effective-opening source-prefix
clients preserve the same ε against arbitrary raw ledger policies. The joint
law uses the actual `Vegas.rankedSourceConfig?` and actual payoff vector. It equals the abstract law of the complete terminal source configuration
and ordinary payoff vector. Supported ledger runs terminate without public
disqualifications or failed reveals.

The ledger theorem assumes well formedness, finite players, finite binding
payload types and initial support, bounded payoffs with unprofitable failures, and
a timely builder whose bounds fit the deadlines. There is no source
source attempts, independent-prior, audit, deposit or finite raw-menu premise.
The graph result uses every extension that attempts every reveal and every public scheduler.

The [honest ledger law](../Vegas/Game/Concurrent/OutcomeDistribution.lean) separately
preserves the full configuration/payoff law and clean terminal play of every
abstract extension without equilibrium, finite binding catalogue, finite initial
support, source attempts or utility-bound premises.

## Prescribed clients

At event rank `e`, the prescribed observation is the source-ranked prefix before
`e`, with one slot for a disqualification per instruction and only the owner's earlier actions,
in rank order. Public-event disqualification markers are retained; private-binding slots
carry `none`, including bindings not yet completed. The typed projected store
is unchanged. Binding omission is replaced by an opaque unopenable submission.

The graph theorem uses clients that open every active reveal. Ledger clients
apply effective opening to the prescribed source-prefix profile: they open exactly when the
opening would be accepted, and otherwise stay silent. The final theorem uses
these clients of the original supplied extension, with no premise on attempts.
Deviators retain their full actual observations, timing, pending traffic and
available ledger responses.

## Proof ownership and remaining scope

[Concurrent/Deviation](../Vegas/Game/Concurrent/Deviation.lean) composes actual
stopped binding, publication and chance phases into one policy of the existing
source information-graph game that bounds the expected ledger deviation payoff.
Its conditional sampling retains the full source state and remaining honest suffix
jointly with ledger traffic; no product prior is assumed. Intermediate ledger
cuts need not be source prefixes. Disqualifications and source debt are connected
to failed ledger publications before bounding the payoff of a failure.

[Concurrent/Nash](../Vegas/Game/Concurrent/Nash.lean) derives binding repair
and forced source attempts internally, retaining the original effective-opening
clients, and combines the deviation bound with the honest full law. A value fixed by
the initial state separates the payoffs of failures from those of completed play.
Subtracting it gives an internal comparison with a fixed disqualification utility; the ledger equilibrium
and final joint law use the declared payoffs.

Full-source exact correspondence under relaxed dependencies and concurrent
sequential-equilibrium preservation remain separate questions. The checked SE
compiler retains the program-order graph.
