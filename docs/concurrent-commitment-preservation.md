# Concurrent commitment preservation

The graph correspondence is checked in
[SourcePrefixCorrespondence](../Vegas/Game/Graph/PrefixCorrespondence.lean). The native
correspondence `Vegas.native_compileIntendedExtension_isεNash_iff` is in
[PrefixClientCorrespondence](../Vegas/Game/Concurrent/Correspondence.lean), with the
forfeit instance `Vegas.native_compileIntendedExtension_implements`. The
correspondences are pinned in [Paper.lean](../Paper.lean), which also states that the
concrete combined binding/reveal relaxation is a dependency choice. The native theorem uses the existing dependency-parametric
`Vegas.serviceGame` and application.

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
which no reveal failed. Then an intended profile is an ε-Nash equilibrium exactly
when its clients are one, for the same payoffs. The converse needs no payoff
condition. A forfeit covering the utility spread, failure payouts and a low exit
payoff all meet the condition;
[Odds-Evens](../Vegas/Examples/OddsEvens/ConcurrentNative.lean) meets it with its
declared payouts alone.

For every intended ε-Nash equilibrium and every supplied extension under the
full commitment interface, the native first-turn effective-opening source-prefix
clients preserve the same ε against arbitrary raw native policies. The joint
law uses the actual `Vegas.serviceRankedReadout` and actual payoff vector. It equals the intended law of the complete terminal source configuration
and ordinary payoff vector. Supported native runs terminate without public
disqualifications or failed reveals.

The native theorem assumes well formedness, finite players, finite binding
payload types and initial support, bounded payoffs with unprofitable failures, and
the existing asynchronous service and timeliness contracts. There is no source
disclosure, independent-prior, audit, deposit or finite raw-menu premise.
The graph result uses every disclosing extension and every public scheduler.

The [honest native law](../Vegas/Game/Concurrent/OutcomeDistribution.lean) separately
preserves the full configuration/payoff law and clean terminal play of every
intended extension without equilibrium, finite binding catalogue, finite initial
support, source disclosure or utility-bound premises.

## Prescribed clients

At event rank `e`, the prescribed observation is the source-ranked prefix before
`e`, with one slot for a disqualification per instruction and only the owner's earlier actions,
in rank order. Public-event disqualification markers are retained; private-binding slots
carry `none`, including bindings not yet completed. The typed projected store
is unchanged. Binding omission is replaced by an opaque unopenable submission.

The graph theorem uses clients that disclose every active reveal. Native clients
apply effective opening to the prescribed source-prefix profile: they open exactly when the
opening would be accepted, and otherwise stay silent. The final theorem uses
these clients of the original supplied extension, with no disclosure premise.
Deviators retain their full actual observations, timing, pending traffic and
available native responses.

## Proof ownership and remaining scope

[PrefixClientDeviation](../Vegas/Game/Concurrent/Deviation.lean) composes actual
stopped binding, publication and chance phases into one policy of the existing
source information-graph game that bounds the expected native deviation payoff.
Its conditional sampling retains the full source state and remaining honest suffix
jointly with native traffic; no product prior is assumed. Intermediate native
cuts need not be source prefixes. Disqualifications and source debt are connected
to failed native publications before bounding the payoff of a failure.

[PrefixClientNash](../Vegas/Game/Concurrent/Nash.lean) derives binding repair
and forced source disclosure internally, retaining the original effective-opening
clients, and combines the deviation bound with the honest full law. A value fixed by
the initial state separates the payoffs of failures from those of completed play.
Subtracting it gives an internal comparison with a fixed exit; the native equilibrium
and final joint law use the declared payoffs.

Full-source exact correspondence under relaxed dependencies and concurrent
sequential-equilibrium preservation remain separate questions. The checked SE
compiler retains the source information graph.
