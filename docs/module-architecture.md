# Module ownership

Start at the statement for the relevant claim in [Paper.lean](../Paper.lean). Imports name its proof owners. The externally pinned GameTheory library supplies behavioral protocols, probability, Nash equilibrium, and sequential assessments.

| Layer | Contents |
| --- | --- |
| Vegas.Foundation and Vegas.Expr | Typed values, environments, expression and distribution interfaces, and the concrete expression language. |
| Vegas.Source | Programs, dependent guards, source execution, observations, and the full and intended games. |
| Vegas.EventGraph and Vegas.Compile | Event order, executable graph construction, graph execution, and decoding back to the typed source. |
| Interaction | Authenticated traffic, builder and player observations, recall, menu protocols, and evidence delivery. |
| Vegas.Pending | The graph's ledger application, deadlines, service obligations, packet acceptance, and count audit. |
| GameTheoryExtensions | Mathematical results about probabilities, beliefs, and strategic comparisons used in these proofs. |
| Vegas.Game | Composition of the above layers at each equilibrium concept. |
| Vegas.Examples and VegasTests | Concrete witnesses for the claims and checked execution fixtures. |
| Tools | Independent validation of paper statements and their guarded axiom reports. |

## Proof paths

- **Ordinary compilation.** [Graph execution](../Vegas/Compile/EventGraphDistribution.lean) relates compiled steps to source execution. [Physical first-turn completion](../Vegas/Game/SourceServiceFirstTurnCompletion.lean) and [unilateral deviation simulation](../Vegas/Game/AsyncDeviationDistribution.lean) compare initialized and prefix laws. The Nash results use the appropriate settlement and readout.
- **Concurrent intended play.** The [source-prefix forfeit proof](../Vegas/Game/SourcePrefixForfeit.lean) handles the relaxed graph. The [native Nash proof](../Vegas/Game/PrefixClientNash.lean) controls deviations at binding intervals, publication blocks, and chance events. A stopped execution retains the actor's observable history and the completed source prefix.
- **Sequential equilibrium.** [One-packet preservation](../Vegas/Game/OnePacket/Incentives/EquilibriumPreservation.lean) constructs a common consistent assessment, compares legal continuations, and retains its replay beliefs. [Sequential compilation](../Vegas/Game/SequentialCompilation.lean) extends it through the count audit to raw responses. [Client specification](../Vegas/Game/ClientSpecification.lean) gives the hypotheses, off-path continuation guarantees, and joint settlement law. The [shared-signal proof](../Vegas/Game/ObservedComponentEquilibrium.lean) combines component assessments under common funding.
- **Funding and counterexamples.** The [venue deposit proof](../Vegas/Examples/Coordination/DepositBound.lean) follows an actual certified disclosure and the receiver's optimal reply. The [uniform budget proof](../Vegas/Examples/Coordination/CompilerBudget.lean) uses the rare-opera family and payoff scaling. The [late-opening separation](../Vegas/Examples/LateOpeningLedger/Separation.lean) uses the actual native receipt and the resulting posterior.
- **Execution fixtures.** [Source semantics](../VegasTests/SourceSemantics.lean) and [event messages](../VegasTests/EventMessages.lean) follow the same mixed, guarded program from typed decisions through packet acceptance and cash settlement.

Search a proof's owning layer with `rg` and inspect signatures with `python3 lean-defs.py <files>`. The default roots are in [lakefile.toml](../lakefile.toml).
