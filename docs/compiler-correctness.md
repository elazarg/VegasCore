# Compiler correctness

The [source compiler](../Vegas/Compile/Lowering/Basic.lean) lowers typed
instructions to an event graph. The graph is instantiated as an Interaction
application, and ledger clients use the translated policies. Results about
outcomes concern every admitted source profile and do not assume equilibrium.
Results about equilibria restrict the game with disqualification to abstract play and extend an
equilibrium under stated penalty hypotheses.

## Capstones

| Boundary | Theorem | Scope |
| --- | --- | --- |
| Source to graph | `Vegas.scheduled_setup_distribution` | Exact complete source configuration law under every permitted public graph scheduler. |
| Raw ledger to graph | `Vegas.Ledger.reactive_protocol_graph_refinement` | Every transition between initialized controls follows a finite supported graph path, including automatic completion. Every initialized raw history has a graph-reachable configuration; service completion makes all terminal fields available. |
| Ledger event to graph event | `Vegas.Ledger.firstTurn_event_config_distribution` | Starting at each reached first-turn boundary, the ledger configuration at the next completion has the law of one graph event followed by automatic completion of ready events belonging to disqualified players. |
| Ledger run to graph run | `Vegas.Ledger.firstTurn_config_distribution` | The clients implement the full terminal configuration distribution of canonical execution on a sequentialized graph. The interface takes a graph input law, a realizable graph profile, and asynchronous ledger and timing hypotheses. |
| Source profile to graph client | `Vegas.compileEventProfile_realizable` | A source profile with authentic attempts supplies graph-realizable actions at every reachable, ready event. Attempt normalization supplies authenticity for arbitrary source profiles. |
| Source to ledger | `Vegas.compiledClient_source_observation_distribution_eq` | The same clients preserve the joint typed-state/default source law for every source profile, without a finite wire catalogue, equilibrium, audit, utility-bound or independent-prior premise. |
| Original compiled profile to ledger | `Vegas.compiledClient_graph_observation_distribution_eq` | The clients and canonical execution of the original profile's compiled policy have the same law through every total reader of typed state and disqualifications. |
| Raw unilateral deviation to source | `Vegas.asyncClientDeviation_prefix_and_finalState_distributions_eq` | One source deviation against the original opponents matches the typed variables and the record of disqualifications at every event boundary and at completion. The terminal-only form `Vegas.asyncClientDeviation_finalState_distribution` also covers infinite player types. |

The owners are [graph compilation](../Vegas/Compile/Correctness/Scheduling.lean),
[operational refinement](../Vegas/Ledger/Execution/Refinement.lean) and
[ledger compiler correctness](../Vegas/Game/Ledger/FirstTurnCompletion.lean).
[Client/Correctness](../Vegas/Game/Client/Correctness.lean) realizes the laws in
bounded menus under their value-coverage and capacity conditions.
[Paper.lean](../Paper.lean) pins exactly the results stated in the manuscript;
helpers stay in their owning modules.

## Source to graph

[Lowering/Assembly](../Vegas/Compile/Lowering/Assembly.lean) constructs the
declared-read dataflow graph and the program-order graph. The full-source
laws use the program-order graph's total program order. Public omission is
observable: a later player can condition on an earlier player's disqualification, so
moving a decision before that public cause can change the game. Dependency
choices and relaxations that expose other orders are described in the
[dependency design](event-graph-dependencies.md), and their Nash preservation in
[concurrent commitments](concurrent-commitment-preservation.md).

The graph has one executor, `Config.step`, in
[Execution/Basic](../Vegas/EventGraph/Execution/Basic.lean). It normalizes requested actions
of disqualified owners, records every completion and retains the exact public
history. [Information/Basic](../Vegas/EventGraph/Information/Basic.lean) records public
disqualification timing; own-action recall excludes automatic completions.

[Correctness/Distribution](../Vegas/Compile/Correctness/Distribution.lean) proves the
complete source configuration law, and
[Correctness/Scheduling](../Vegas/Compile/Correctness/Scheduling.lean) extends it to
every permitted public scheduler: the compiled order has a unique ready event.
These laws need no finite payload catalogue, independent initial law, premise on
the builder or equilibrium. At a completed prefix, the graph store, actions
and disqualifications determine the source protocol state
([Point/Residual](../Vegas/Compile/Point/Residual.lean)). With
a finite player type, iterating the mixed event law matches every bounded source
prefix under the setup's joint prior.

[Correctness/Deviation](../Vegas/Compile/Correctness/Deviation.lean) backtranslates
every graph deviation to one source policy chosen before initialization,
retaining the full law of the terminal configuration under arbitrary correlated priors.
[Graph/Compilation](../Vegas/Game/Graph/Compilation.lean) derives approximate
Nash equivalence from the same correspondence.

## Graph to ledger

[The contract](../Vegas/Ledger/Contract/Basic.lean) defines one ledger
`State`: graph configuration, accepted handles, immutable candidate meanings and
relative-clock metadata. The set of disqualified players is read from the graph configuration.
An accepted unopenable binding stays opaque. Silence stutters until the relevant
deadline. Traffic authored after disqualification is rejected.

[Automatic completion](../Vegas/Ledger/Contract/AutomaticCompletion.lean) implements
bounded automatic completion directly on that state
(`Vegas.Ledger.State.completeAutomatic_step`). Each completion is a
supported step of the graph executor. It preserves existing variables, handles,
candidates, clocks and the set of disqualified players, and appends a silent completion
record. The drain terminates with no ready event owned by a disqualified player.

[The contract on the network](../Vegas/Ledger/Execution/Application.lean) defines the compiled
Interaction application. Players send authenticated envelopes to a pending
network. A builder chooses activations, inclusion, clock advances and expiry;
the application records included envelopes and executes its permitted
transitions. Policies observe their actual recall and the specified reception
rule. Inclusion and commands of the builder atomically drain automatic completions,
so one ledger command can complete several graph events.
[Refinement](../Vegas/Ledger/Execution/Refinement.lean) therefore relates raw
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
[theorem on unilateral deviations](../Vegas/Game/Nash/DeviationFinalState.lean)
`Vegas.asyncClientDeviation_finalState_range_eq` gives equality of the sets of
terminal typed-variable and disqualification laws attainable under the full rule by one
source replacement or one unrestricted ledger policy. An observable that includes
traffic fees or the audit verdict requires its own payoff comparison.

## Equilibria

[Client/SequentialEquilibrium](../Vegas/Game/Client/SequentialEquilibrium.lean) preserves
each abstract sequential equilibrium in the bounded raw-menu game. It uses one
consistent limit assessment and the stated builder, utility, coverage and deposit
hypotheses. The law of the initial draw is arbitrary. The implementing path has no
disqualifications or audit charges and preserves the joint full source
law of configuration, disqualifications and payoffs. This covers every abstract
equilibrium law; it does not characterize all target equilibria or assert
uniqueness. The [semantic compiler](semantic-client-compiler.md) packages the
assessment and its ledger clients uniformly.

[Client/Payouts](../Vegas/Game/Client/Payouts.lean) applies to every
supplied compilation. Its assessment and ledger clients preserve the joint
initial variables, typed terminal state, disqualifications, public result and executable
cash law, with the declared disqualification transfer and the separately supplied disqualification
valuation. The count audit charges protocol violations. Permitted source omission
and authentic guard rejection retain their declared game payoffs without an extra
audit charge.

The [source-prefix theorem](../Vegas/Game/Concurrent/Correspondence.lean)
preserves abstract Nash equilibrium under the independent binding and reveal
relaxations.

## Hypotheses

The graph backend takes a sequentialized graph, a ledger with relative deadlines,
and first-turn timing. Its simulation theorems work for any player type with
decidable equality. A realizable graph profile requests an opening only when the
binding has a value at that reached configuration. A deferred guard may still
reject the opening.

The theorem on a [deviating client](../Vegas/Ledger/ProgramOrder/Deviation.lean) asks more
of the other players: they open only values that will be accepted. This is proved for the
compiled clients and is not a premise of the Nash theorems. An owner can evaluate the guard
from its own view, so the compiler replaces an opening that would be rejected by
[silence](../Vegas/Source/Choice/AttemptBehavioral.lean). Both disqualify the owner, and
the final state and the disqualifications keep their joint law. The condition is needed
because a rejected opening still shows the value to those who see pending packets, while
the program only shows that the reveal failed. The deviating client may send such an
opening.

A timely builder supplies, on every legal raw history,
opportunities, protected inclusion of the specified event identifier and completion;
`MeetsDeadlines` requires the reaction and inclusion bounds to sum to strictly less
than each owned event's deadline. Theorems quantify over supplied relative event
durations, not only one calendar. Pending observation and correlated initial inputs
are allowed. Finite nature, wire-value coverage and candidate capacity are
obligations of the bounded-menu interfaces, not of the ledger laws. The count
audit separately assumes authentic evidence and conditional coverage adequate for
the stated deposit inequality.

The terminal availability conclusion uses the completion clause explicitly: finite
protocol fuel alone is not a proof of application completion. Timely inclusion
alone does not establish evidence availability, and an engine step is not
automatically elapsed blockchain time. These premises must be derived for a
concrete deployment.

## When can a ledger round change a continuation law?

The [owned-event criterion](../Vegas/Ledger/Execution/GraphSteps.lean)
applies to any mixture of ready bindings and publications. Fix the current
execution and arbitrary client policies. Suppose a property holds now, holds
after every handled message, and is invariant under automatic completion.
It holds after every supported round under every builder **if and only if**
it holds after mechanically failing each due event separately. An event is due
when it is ready, has a ready time, and has exhausted its budget.
A builder can force any such failure in one round.

For the publication results, suppose every ready event is a publication.
Take a ready-independent reference that opens every active publication.
Each handled opening preserves the full continuation key law, so only due
events of active owners need checking.

| Observation or property | Exact test for preservation under all builders |
| --- | --- |
| [Full key law](../Vegas/Ledger/Outcome/KeyPublication.lean) | No active publication is due. The recorded decision distinguishes withholding from opening even if both fail. |
| [Key-determined observable ignoring the decisions of disqualified players](../Vegas/Ledger/Outcome/Accepted.lean) | For each due active publication whose opening would succeed, mechanical failure must give the same outcome law as the reference. If the terminal configuration distinguishes success from failure, even one such event gives disjoint supports. |
| [Full key law outside specified disqualifications](../Vegas/Ledger/Outcome/Publication.lean) | If the reference never disqualifies a player, each due owner's singleton set of disqualified players must be an allowed exception. |
| [Property of the set of disqualified players at a binding frontier](../Vegas/Ledger/Execution/GraphSteps.lean) | A property that holds now must still hold after adding each due binding's owner separately. |

The [guard-rejection example](../VegasTests/GuardRejectedTraffic.lean)
separates full and erased keys at the same deadline. These criteria concern
one round with arbitrary scheduling. An individual builder can refrain
from expiring a due event.

The [first-turn deadline theorem](../Vegas/Ledger/Event/FirstTurnDeadline.lean)
uses a timely builder to rule out expiry. The owner must
have no other simultaneously ready event. At earlier configurations where
the event is ready and its owner active, each supported action must produce
an effective submission. This allows randomized decisions.
[Fixed binding clients](../Vegas/Ledger/Concurrent/BindingRun.lean) submit a
binding. [Publication clients](../Vegas/Ledger/Event/PublicationTimeliness.lean) can
remain silent at a failed binding. Effective opening also permits silence at
a rejected opening. The [acceptance test](../Vegas/Ledger/Event/AcceptedPublications.lean)
uses the owner's observation. Its verdict persists as the store grows.

## Commitments and authentication

The ledger uses ideal immutable candidate meanings and authentic certificates.
An opaque binding handle carries no observable candidate value; an opening must
match the accepted owned handle and the relevant guards. Persistent private inputs
are distinct from fresh commitment handles. These are semantic interfaces, not
implementations of signatures, cryptographic hiding or binding. A concrete
refinement must preserve authentication, opaque observations, session/event binding
and the modeled readiness credential. A sender-written identifier alone is not a proof
of historical readiness.

Parsing, extraction, cryptographic refinement and machine execution are outside the
typed-source-to-ledger-model boundary. A source-independent compiler for arbitrary
canonical policies on public-barrier graphs, joint backtranslation of arbitrary
Interaction profiles, and concurrent raw-ledger sequential equilibrium are separate
targets; see the [open problems](sequential-se-open-problems.md).
