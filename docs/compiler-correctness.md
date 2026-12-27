# Compiler correctness

The [source compiler](../Vegas/Compile/EventGraphCompiler.lean) lowers typed
instructions to an event graph. The graph is instantiated as an Interaction
application, and ledger clients use the translated policies. Results about
outcomes concern every admitted source profile and do not assume equilibrium.
Results about equilibria restrict the source game to intended play and extend an
equilibrium under stated penalty hypotheses.

## Capstones

| Boundary | Theorem | Scope |
| --- | --- | --- |
| Source to graph | `Vegas.scheduled_setup_distribution` | Exact complete source configuration law under every permitted public graph scheduler. |
| Raw ledger to graph | `Vegas.EventGraphRuntime.reactive_protocol_graph_refinement` | Every transition between initialized controls follows a finite supported graph path, including automatic completion. Every initialized raw history has a graph-reachable configuration; service completion makes all terminal fields available. |
| Ledger event to graph event | `Vegas.EventGraphRuntime.firstTurn_client_event_config_distribution` | Starting at each reached first-turn boundary, the ledger configuration at the next completion has the law of one graph event followed by automatic completion of ready events belonging to disqualified players. |
| Ledger run to graph run | `Vegas.EventGraphRuntime.firstTurn_client_config_distribution` | The recovered clients implement the full terminal configuration distribution of canonical execution on a sequentialized graph. The interface takes a graph input law, a realizable graph profile, and asynchronous service and timing hypotheses. |
| Source profile to graph client | `Vegas.compileEventProfile_realizable` | A source profile with authentic disclosures supplies graph-realizable actions at every reachable, ready event. Disclosure normalization supplies authenticity for arbitrary source profiles. |
| Source to ledger | `Vegas.sourceServiceClientPolicy_source_observation_distribution_eq` | The same clients preserve the joint typed-state/default source law for every source profile, without a finite wire catalogue, equilibrium, audit, utility-bound or independent-prior premise. |
| Original compiled profile to ledger | `Vegas.sourceServiceClientPolicy_graph_observation_distribution_eq` | The clients and canonical execution of the original profile's compiled policy have the same law through every total reader of typed state and disqualifications. |
| Raw unilateral deviation to source | `Vegas.asyncClientDeviation_prefix_and_readout_distributions_eq` | One source deviation against the original opponents matches the typed cells and the record of disqualifications at every event boundary and at completion. The terminal-only form `Vegas.asyncClientDeviation_readout_distribution` also covers infinite player types. |

The owners are [graph compilation](../Vegas/Compile/EventGraphScheduling.lean),
[operational refinement](../Vegas/Ledger/Execution/Refinement.lean) and
[physical compiler correctness](../Vegas/Game/Ledger/FirstTurnCompletion.lean).
[CompilerCorrectness](../Vegas/Game/Client/Correctness.lean) realizes the laws in
bounded menus under their value-coverage and capacity interfaces.
[Paper.lean](../Paper.lean) pins exactly the results stated in the manuscript;
helpers stay in their owning modules.

## Source to graph

[EventGraphAssembly](../Vegas/Compile/EventGraphAssembly.lean) constructs the
declared-read dataflow graph and the source information graph. The full-source
laws use the information graph's total source order. Public omission is
observable: a later player can condition on an earlier player's disqualification, so
moving a decision before that public cause can change the game. Dependency
choices and relaxations that expose other orders are described in the
[dependency design](event-graph-dependencies.md), and their Nash preservation in
[concurrent commitments](concurrent-commitment-preservation.md).

The graph has one executor, `Config.step`, in
[Execution](../Vegas/EventGraph/Execution.lean). It normalizes requested actions
of disqualified owners, records every completion and retains the exact public
history. [Information](../Vegas/EventGraph/Information.lean) records public
disqualification timing; own-action recall excludes automatic completions.

[EventGraphDistribution](../Vegas/Compile/EventGraphDistribution.lean) proves the
complete source configuration law, and
[EventGraphScheduling](../Vegas/Compile/EventGraphScheduling.lean) extends it to
every permitted public scheduler: the compiled order has a unique ready event.
These laws need no finite payload catalogue, independent initial law, runtime
service or equilibrium premise. At a completed prefix, the graph store, actions
and disqualifications determine the source protocol state
([EventGraphSourceResidual](../Vegas/Compile/EventGraphSourceResidual.lean)). With
a finite player type, iterating the mixed event law matches every bounded source
prefix under the setup's joint prior.

[EventGraphDeviation](../Vegas/Compile/EventGraphDeviation.lean) backtranslates
every graph deviation to one source policy chosen before initialization,
retaining the full terminal configuration law under arbitrary correlated priors.
[EventCompilation](../Vegas/Game/Graph/Compilation.lean) derives approximate
Nash equivalence from the same correspondence.

## Graph to ledger

[EventApplication](../Vegas/Ledger/Contract/Basic.lean) defines one native
`State`: graph configuration, accepted handles, immutable candidate meanings and
relative-clock metadata. The set of disqualified players is read from the graph configuration.
An accepted unopenable binding stays opaque. Silence stutters until the relevant
deadline. Traffic authored after disqualification is rejected.

[Automatic completion](../Vegas/Ledger/Contract/AutomaticCompletion.lean) implements
bounded automatic completion directly on that state
(`Vegas.EventGraphRuntime.State.completeAutomatic_step`). Each completion is a
supported step of the graph executor. It preserves existing cells, handles,
candidates, clocks and the set of disqualified players, and appends a silent completion
record. The drain terminates with no ready event owned by a disqualified player.

[ReactiveRuntime](../Vegas/Ledger/Execution/Application.lean) defines the compiled
Interaction application. Players send authenticated envelopes to a pending
network. A scheduler chooses activations, inclusion, clock advances and expiry;
the application records included envelopes and executes its permitted
transitions. Policies observe their actual recall and the specified reception
rule. Inclusion and environment service atomically drain automatic completions,
so one physical command can complete several graph events.
[GraphRefinement](../Vegas/Ledger/Execution/Refinement.lean) therefore relates raw
transitions to finite supported graph paths, including stuttering. This is
execution safety, not a probability comparison for arbitrary raw policies.

A completion boundary records a supported execution and its completed prefix. For
each such boundary, the next ledger stop has the same graph configuration
distribution as sampling the graph action, executing that event, and draining
automatic completions. The whole-run law follows by iteration. The source adapter
applies the typed decoder to the full graph configuration law for the normalized
profile, then uses the source-to-graph theorem. The graph history comparison uses
the normalized profile because normalization can change a player's recorded action.

Against fixed compiled opponents, the
[unilateral readout theorem](../Vegas/Game/Nash/DeviationReadout.lean)
`Vegas.asyncClientDeviation_readout_range_eq` gives equality of the sets of
terminal typed-cell and disqualification laws attainable by one full-interface
source replacement or one unrestricted ledger policy. A readout that includes
traffic fees or the audit verdict requires its own payoff comparison.

## Equilibria

[SequentialCompilation](../Vegas/Game/Client/SequentialEquilibrium.lean) preserves
each intended sequential equilibrium in the bounded raw-menu game. It uses one
consistent limit assessment and the stated service, utility, coverage and deposit
hypotheses. The law of the initial draw is arbitrary. The implementing path has no
disqualifications or audit charges and preserves the joint full source
law of configuration, disqualifications and payoffs. This covers every intended
equilibrium law; it does not characterize all target equilibria or assert
uniqueness. The [semantic compiler](semantic-client-compiler.md) packages the
assessment and its physical clients uniformly.

[PaymentPreservation](../Vegas/Game/Client/Payments.lean) applies to every
supplied compilation. Its assessment and physical clients preserve the joint
initial cells, typed terminal state, disqualifications, public result and executable
cash law, with the declared exit transfer and the separately supplied exit
valuation. The count audit charges protocol violations. Permitted source omission
and authentic guard rejection retain their declared game payoffs without an extra
audit charge.

The [source-prefix theorem](../Vegas/Game/Concurrent/Correspondence.lean)
preserves intended Nash equilibrium under the independent binding and reveal
relaxations.

## Hypotheses

The graph backend takes a sequentialized graph, a runtime with relative deadlines,
and first-opportunity timing. Its simulation theorems work for any player type with
decidable equality. A realizable graph profile requests an opening only when the
binding has a value at that reached configuration. A deferred guard may still
reject the opening. The asynchronous contract supplies, on every legal raw history,
opportunities, protected inclusion of the specified event identifier and completion;
`AsyncTimely` requires the reaction and inclusion bounds to sum to strictly less
than each owned event's deadline. Theorems quantify over supplied relative event
durations, not only one calendar. Pending observation and correlated initial inputs
are allowed. Finite nature, wire-value coverage and candidate capacity are
obligations of the bounded-menu interfaces, not of the physical laws. The count
audit separately assumes authentic evidence and conditional coverage adequate for
the stated deposit inequality.

The terminal availability conclusion uses the completion clause explicitly: finite
protocol fuel alone is not a proof of application completion. Timely inclusion
alone does not establish evidence availability, and an engine step is not
automatically elapsed blockchain time. These premises must be derived for a
concrete deployment.

## Commitments and authentication

The runtime uses ideal immutable candidate meanings and authentic opening evidence.
An opaque binding handle carries no observable candidate value; an opening must
match the accepted owned handle and the relevant guards. Persistent private inputs
are distinct from fresh commitment handles. These are semantic interfaces, not
implementations of signatures, cryptographic hiding or binding. A concrete
refinement must preserve authentication, opaque observations, session/event binding
and the modeled readiness evidence. A sender-written identifier alone is not a proof
of historical readiness.

Parsing, extraction, cryptographic refinement and machine execution are outside the
typed-source-to-ledger-model boundary. A source-independent compiler for arbitrary
canonical policies on public-barrier graphs, joint backtranslation of arbitrary
Interaction profiles, and concurrent raw-runtime sequential equilibrium are separate
targets; see the [open problems](sequential-se-open-problems.md).
