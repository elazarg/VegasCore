# Module ownership

The core library supports the paper-facing results, the sequential monetary
specialization, concrete runtime instances and checked concurrency adapters.
Regression tests and examples exercise these APIs. Umbrellas expose coherent
library surfaces; research prototypes stay outside them. Checked library
results and paper-facing results use the same strict proof policy.

| Layer | Responsibility and main owners |
| --- | --- |
| GameTheory | Separately managed protocol, probability and equilibrium foundation.  |
| GameTheoryExtensions | Probability, belief transport, consistency and enforcement adapters required by the retained results. |
| Interaction | Authenticated message network, actual recall, partial observation, scheduler laws and evidence. |
| Vegas.Foundation / Vegas.Expr | Typed values, environments and executable expressions. |
| Vegas.Source | Source instructions, initial law, information and guard/completion invariants. |
| Vegas.EventGraph | Typed dependencies, execution, observations and readout. |
| Vegas.Pending | Submission, inclusion, relative deadlines, operational graph refinement, automatic completion, service and count-audit contracts. |
| Vegas.Compile | Source-to-graph compiler and source/scheduler correspondence. |
| Vegas.Game | Ordinary compiler correctness, intended-source extension, Nash correspondence and raw non-concurrent SE preservation. |
| Tools | Lean-native paper validation; theorem libraries cannot import this layer. |
| Tests and examples | Retained semantic regressions and concrete consumers. |

Use [ImplementationProblem](../GameTheoryExtensions/Analysis/Implementation.lean)
to state preservation or impossibility for a specified readout and equilibrium
predicate. The [strategic implementation guide](strategic-implementation.md)
maps the general results to the Nash, assessed ledger and physical readout
adapters. For a new audit obstruction, start with
[ClientGame](../Vegas/Game/ClientSpecification.lean) so that the question is
independent of sufficient compiler assumptions.

The [cross-protocol SE interface](../GameTheoryExtensions/Analysis/Protocol/SequentialIncentiveTransfer.lean)
uses the GameTheory comparison-family implication across runtime
boundaries. For a fixed utility, [gain coverage](../GameTheoryExtensions/Analysis/UtilityComparison.lean)
transfers Nash across different game forms. [Continuation comparisons](../GameTheoryExtensions/Analysis/Protocol/CoupledContinuations.lean)
can establish the deviation bound after the two policies are fixed.
The [stochastic readout adapter](../GameTheoryExtensions/Analysis/IncentiveReadout.lean)
transports these comparisons through terminal settlement kernels.
If a choice of one game has to be delivered in the other, the theorem about
[delivered games](../GameTheoryExtensions/Analysis/Protocol/Delivery.lean) carries
over whole sequential equilibria. The
[research notes](sequential-se-open-problems.md#interfaces-between-compilation-passes)
spell out the separate semantic, incentive and consistency obligations.

The [concrete expression instance](../Vegas/Expr/Simple.lean) supports signed 32-bit
frontend arithmetic, ordering and conversion of bounded integer values. The
[frontend integration tests](https://github.com/elazarg/vegas/blob/d546328/src/test/kotlin/vegas/backend/vegascore/SourceProgramTest.kt)
evaluate emitted guards and public payouts. For the first-price private-value
auction, Lean checks a settlement formula for every pair of successful or
failed publications and compares all sixteen cases with the Kotlin IR evaluator.
The strategic second-price auction in this repository has its own typed core
program and equilibrium proof.

Source execution has one configuration-based evaluator, `SourceProgram.runFrom`.
The source protocol uses the same sample, binding and revelation successors;
it does not reproduce their state updates in another interpreter.

The [absorbing-default semantics](source-absorbing-failure.md) checks that this source
executor and the graph executor preserve full configurations under compilation.
The compiler first constructs declared dataflow dependencies, then adds the
source information order to retain public completion and default timing. The
full-source scheduling proof uses the information graph's unique ready event.
[EventGraphSourceResidual](../Vegas/Compile/EventGraphSourceResidual.lean)
relates each completed cut to the remaining typed source program.
[EventGraphPrefixReadout](../Vegas/Compile/EventGraphPrefixReadout.lean)
reads the full source protocol state from the graph's store, actions, and defaults.
Fixed graph actions and mixed behavioral events preserve the decoded source law.
Under the setup's joint input law and a finite player type, the canonical graph
runner preserves this law at every bounded prefix. The terminal suffix law in
[EventGraphDistribution](../Vegas/Compile/EventGraphDistribution.lean) also applies to arbitrary
aligned suffix configurations and permits any player type with decidable equality.

The [dependency design](event-graph-dependencies.md) separates these choices
from edge relaxation and actor service. The sole ledger application
derives default control from the graph configuration and performs bounded
automatic completion. Its raw transitions refine finite supported graph paths;
initialized histories retain reachability, cells, deadlines and quiescence.
The [ready roster](../Vegas/Pending/ReadyRosterService.lean) runs on the
sequentialized event graph with any law on its typed inputs. Its owner roster
provides a service contract without a separate activation-coverage proof.
Each owned event has one activation and each chance event has a sample slot.
Protected inclusion takes zero clock ticks. The calendar proof follows every
legal history through automatic completion.
Completed native configurations freeze readout and fixed-exit payoff. Sequential
completion geometry uses finite paths and actual prefix ranks.
`Vegas.EventTimeouts graph` supplies only per-event timeout durations, measured
from readiness in clock ticks. The state, handlers and execution machinery
belong to the `Vegas.EventGraphRuntime` namespace.
For a sequentialized event graph, first-turn clients implement any realizable
graph profile under the asynchronous service contract and timing budget.
At each reached event boundary the distribution of the native configuration
at completion equals one canonical graph step followed by automatic completion.
This gives equality of the complete terminal graph configuration distributions,
including recorded actions.
[FirstTurnSimulation](../Vegas/Pending/FirstTurnSimulation.lean) proves both
laws for the turn policy, and
[FirstTurnClientSimulation](../Vegas/Pending/FirstTurnClientSimulation.lean)
proves them for the recovered ledger clients.
[StoppedPrefixDistribution](../Vegas/Pending/StoppedPrefixDistribution.lean) stops the physical run
at a specified event's completion. Restricting the resulting configuration to
that event's rank recovers the exact canonical prefix distribution whenever
the full configuration law holds. This also covers stops at which several
defaulted events completed in one native round.
[SourceClientPrefixDistribution](../Vegas/Game/SourceClientPrefixDistribution.lean) decodes those
actual stops into the full source protocol state after the corresponding
number of instructions, for the disclosure-normalized client profile and a
finite player type.
The source compiler instantiates this result with its disclosure-normalized
profile and projects it through the typed decoder, preserving the joint
typed-state/public-default law of the original profile.
[SourceServiceFirstTurnCompletion](../Vegas/Game/SourceServiceFirstTurnCompletion.lean)
and [SourceServiceSiteBridge](../Vegas/Game/SourceServiceSiteBridge.lean)
give the source specialization and projection.
The full-source interfaces in
[ServiceHonestDistribution](../Vegas/Game/ServiceHonestDistribution.lean) use the source information
graph directly. Asynchronous service retains arbitrary public scheduling and
per-event deadlines under its service contract.
The actual [periodic service](../Vegas/Pending/PeriodicServiceCompletion.lean)
supplies the raw-history contract for any graph with two players and at most
four owned events, under arbitrary dependencies, input laws and pending
observations. It uses deadlines six, reaction bounds three and inclusion bounds
two. [OddsEvensService](../Vegas/Examples/OddsEvens/Service.lean) specializes this
shared service to the source-ordered game and its empty pending observations.
[PeriodicServiceDelivery](../Vegas/Pending/PeriodicServiceDelivery.lean)
implements the calendar using a builder queue delivered at the clock advance.
The builder processes the delivered queue in order during the next block.
Client wake-ups depend only on the calendar. The proof transfers the periodic
service contract along arbitrary raw histories. The bounded auction uses this
delivery-based scheduler.
The queue step and its no-callback property belong to
[Interaction](../Interaction/ReactivePendingProcessing.lean). The periodic
[calendar](../Vegas/Pending/PeriodicService.lean),
[clock](../Vegas/Pending/PeriodicServiceClock.lean),
[opportunity](../Vegas/Pending/PeriodicServiceOpportunity.lean),
[receipt](../Vegas/Pending/PeriodicServiceReceipts.lean), and
[completion](../Vegas/Pending/PeriodicServiceCompletion.lean) proofs share that
step. The receipt records inclusion and its verdict. The
[handler](../Vegas/Pending/EventApplication.lean) owns authentication,
readiness, and successful acceptance. The
[runtime scenarios](../VegasTests/RuntimeScenarios.lean) exercise accepted and
rejected calls and their receipt and state effects.
[Timed delivery](../Interaction/TimedDelivery.lean) projects an authenticated
recipient archive from the emission trace and supplies a clock-dependent
activation branch. [Ledger delivery](../Vegas/Pending/TimedDelivery.lean)
relates these local views to readiness credentials and sender count reports.
The [Odds–Evens instance](../Vegas/Examples/OddsEvens/TimedDelivery.lean) checks
the opening barrier on arbitrary legal raw prefixes.
The pending observation rule reads an
[observation context](../Interaction/MessageNetwork.lean): the pending pool,
all authored traffic, the clock, and the clock and admission count before
each service action. Delivery can therefore depend on packet age and on the
recipient. The context is a function of the scheduler's recall and view, so
hidden states that the scheduler cannot distinguish have the same delivery
law; the operational comparisons use exactly this fact. Sampling from the
pending list alone is the special case `ObservationRule.fromPending`.
The [Nash and sequential problems](../GameTheoryExtensions/Analysis/Protocol/Implementation.lean)
use the same implementation relation. The transfer theorems compare games
with different legal actions and histories through a common readout.
The [bounded-payoff SE proof](../GameTheoryExtensions/Analysis/Protocol/BoundedSequentialIncentives.lean)
can use Nash and optimality at unreached sites on infinite history carriers.
[DisclosureObstruction](../GameTheoryExtensions/Analysis/Protocol/DisclosureObstruction.lean)
uses sequential rationality at certified views to prove an implementation
impossibility under shared payoffs.
[UnilateralPayoffBound](../GameTheoryExtensions/Analysis/Protocol/UnilateralPayoffBound.lean)
composes support closure and expected payoff drift for one pure request
at a time against full adaptive policies.
[BoundedBayesCompletion](../GameTheoryExtensions/Analysis/Protocol/BoundedBayesCompletion.lean)
constructs consistent beliefs from a common tremble on countable menus.
[CompilerCorrectness](../Vegas/Game/CompilerCorrectness.lean)
realizes the law with bounded-menu clients under the supplied value-coverage
and capacity interfaces. For the normalized profile, its bounded-menu run
retains the entire terminal
graph configuration, including the action history. The [initialized menu
law](../Interaction/ReactiveRestrictedContinuation.lean) transports physical
execution results to that run. The lower graph APIs retain genuinely nonordered
results, including the different raw reveal-order laws in
[ConcurrentRevealOrderDistribution](../Vegas/Examples/ConcurrentRevealOrderDistribution.lean).
[Event intervals](../Vegas/EventGraph/EventIntervals.lean) identify the next
public barrier after a private binding and the end of a run of publications.
The honest-play and unilateral-deviation proofs use the same intervals.
[Run keys](../Vegas/EventGraph/RunKey.lean) retain the completed cut, store and
per-event records. The player view is independent of the order of these records
after normalization. At a [phase boundary](../Vegas/Game/RevealPhaseBoundary.lean),
the [submission invariant](../Vegas/Game/RevealSubmissions.lean) and the
unfinished interval supply the starting conditions for the
[traffic comparison](../Vegas/Game/RevealRunCoupling.lean).

## When can a ledger round change a continuation law?

The [owned-event criterion](../Vegas/Pending/ReactiveGraphSteps.lean)
applies to any mixture of ready bindings and publications. Fix the current
execution and arbitrary client policies. Suppose a property holds now, holds
after every handled message, and is invariant under automatic completion.
It holds after every supported round under every scheduler **if and only if**
it holds after mechanically failing each due event separately. An event is due
when it is ready, has an activation time, and has exhausted its budget.
A scheduler can force any such failure in one round.

For the publication results, suppose every ready event is a publication.
Take a ready-independent reference that opens every active publication.
Each handled opening preserves the full continuation key law, so only due
events of active owners need checking.

| Observation or property | Exact test for preservation under all schedulers |
| --- | --- |
| [Full key law](../Vegas/Pending/CanonicalKeyPublication.lean) | No active publication is due. The recorded decision distinguishes withholding from opening even if both fail. |
| [Key-determined readout ignoring defaulters' decisions](../Vegas/Pending/CanonicalOutcomeAccepted.lean) | For each due active publication whose opening would succeed, mechanical failure must give the same outcome law as the reference. If the readout distinguishes success from failure, even one such event gives disjoint supports. |
| [Full key law outside specified defaults](../Vegas/Pending/CanonicalOutcomePublication.lean) | If the reference never defaults, each due owner's singleton default set must be an allowed exception. |
| [Property of the default set at a binding frontier](../Vegas/Pending/ReactiveGraphSteps.lean) | A property that holds now must still hold after adding each due binding's owner separately. |

The [guard-rejection example](../VegasTests/GuardRejectedTraffic.lean)
separates full and erased keys at the same deadline. These criteria concern
one round with arbitrary scheduling. An individual scheduler can refrain
from expiring a due event.

The [first-turn deadline theorem](../Vegas/Game/SourceServiceFirstTurnDeadline.lean)
uses the asynchronous service contract to rule out expiry. The owner must
have no other simultaneously ready event. At earlier configurations where
the event is ready and its owner active, each supported action must produce
an effective submission. This allows randomized decisions.
[Fixed binding clients](../Vegas/Game/BindingBlockCompletion.lean) submit a
binding. [Publication clients](../Vegas/Game/RevealServiceTimely.lean) can
remain silent at a failed binding. Effective opening also permits silence at
a rejected opening. The [acceptance test](../Vegas/Pending/AcceptedPublications.lean)
uses the owner's observation. Its verdict persists as the store grows.

## Source and runtime preservation

The dependency-parametric graph result in
[SourcePrefixCorrespondence](../Vegas/Game/SourcePrefixCorrespondence.lean) covers independent
bindings and reveals under `RevealRelaxedOrdered`. Its source-prefix clients
always submit bindings and disclose active reveals; deviations retain their
actual observations.
[PrefixClientCorrespondence](../Vegas/Game/PrefixClientCorrespondence.lean) proves
`Vegas.native_compileIntendedExtension_isεNash_iff` for the same dependency
condition and any payoffs under which failed reveals are unprofitable, including the combined binding/reveal relaxation. Every supplied
intended extension has first-turn effective-opening source-prefix clients with
the same ε-Nash error against arbitrary raw native policies, no supported
defaults or failed reveals, and the intended joint law of the actual full
runtime readout and payoff vector. No caller disclosure,
independent-prior, audit or deposit premise is needed.
[PrefixClientDeviation](../Vegas/Game/PrefixClientDeviation.lean) owns the
native-deviation comparison with the existing information-graph game. Its
[boundary](../Vegas/Game/PrefixDeviation/Boundary.lean) specifies the joint
source checkpoint, observed traffic, and continuation comparison. The
[binding](../Vegas/Game/PrefixDeviation/Binding.lean),
[publication](../Vegas/Game/PrefixDeviation/Publication.lean), and
[chance](../Vegas/Game/PrefixDeviation/Chance.lean) proofs establish separate
cases of that comparison.
Both results use the existing dependency-parametric `Vegas.serviceGame` and
native application.

[OwnedCompletionConfig](../Vegas/Pending/OwnedCompletionConfig.lean) derives a
focal decision from actual native recall at a solitary active event. When the
joint law of the current configuration and native traffic factors through the
focal graph observation, the induced action is observation-local and its graph
step followed by automatic completion has the exact stopped native
configuration law. The initial graph observation supplies the traffic factor
for initialized executions, including correlated inputs. For a graph whose
only event is focal-owned, this realizes the full native deviation
configuration law by one graph policy. [InitialDecisionSimulation](../Vegas/Pending/InitialDecisionSimulation.lean)
extends this deviation law to an arbitrary foreign and chance suffix when
the first event is the focal player's sole decision. It uses first-turn clients
for the other players and the existing service, timing and realizability
hypotheses.
A defaulted event already completed
by automatic service advances its graph checkpoint without another native
round. When the selected owner follows the first-turn reference, the
configuration step and automatic completion law also holds with arbitrary
policies for the other players.

[EffectiveOpeningSimulation](../Vegas/Pending/EffectiveOpeningSimulation.lean)
proves a direct deviation law between the native ledger and the canonical
execution of a sequentialized event graph. Against first-turn clients that only
disclose successful openings, one graph behavioral policy realizes any raw unilateral ledger policy
at every graph rank and on the full terminal configuration. The inputs can have
any joint distribution. The hypotheses are the asynchronous service contract
and its timing budget. Opponents can randomize, including withholding a valid
opening. Neither the binding policy nor the deviator needs an opening-safety
condition. For a ready owner roster, apply this theorem with
[readyRoster_owner_contract](../Vegas/Pending/ReadyRosterService.lean) and
[rosterScheduler_asyncTimely](../Vegas/Pending/ServiceRosterAsync.lean).
[SingleOwnerSimulation](../Vegas/Pending/SingleOwnerSimulation.lean) needs only
completion when every decision belongs to the deviator. It allows arbitrary
client timing and interleaved public samples.

[PhysicalPrefix](../Vegas/Pending/PhysicalPrefix.lean) stops the actual
initialized execution at successive graph events. Several events can share
one physical stop when service automatically completes a defaulted owner's
instructions. Restricting the cut, store and chronological history to the
requested rank recovers the primary graph checkpoint. At each rank the proof
factors the joint law of this checkpoint and the deviator's observed traffic
through the deviator's graph observation. Own decisions use recalled actions,
public samples use their visible value, foreign bindings expose admission, and
foreign publications expose their result.
[PhysicalPrefixPolicy](../Vegas/Pending/PhysicalPrefixPolicy.lean) assembles
the resulting observation-local choices into one graph policy for the entire run.
The [source prefix law](../Vegas/Game/SourceClientPrefixDistribution.lean) also reads the
entire typed protocol state at any such stop for the recovered first-turn
source clients with normalized disclosures.

Realizability alone permits a client to transmit a private value that its
publication guard rejects. In the two-event witness, the next actor sees the
initial Boolean in the included packet even with pending observation disabled.
Both values give that actor the same graph view and hence the same graph
response law. [GuardRejectedTraffic](../VegasTests/GuardRejectedTraffic.lean)

The full honest native law in
[PrefixClientOutcomeDistribution](../Vegas/Game/PrefixClientOutcomeDistribution.lean) needs no
equilibrium, finite binding catalogue, finite initial support, disclosure or
utility-bound premise. Private-binding traffic opacity, conditional table
sampling and checkpoint restoration retain the existing graph configurations
and source checkpoints. Concurrent SE preservation remains open.

At the source-to-graph boundary, simultaneous behavioral deviations by any set of
players can be backtranslated while preserving every outsider’s original source
policy. One translated profile matches the terminal configuration distribution for
every initial state and every public scheduler, including after mixing over a
setup’s joint initial distribution. Each player uses the observations and randomness
of the existing behavioral strategy interface.
[EventGraphDeviation](../Vegas/Compile/EventGraphDeviation.lean)

For the information graph, the
[physical deviation law](../Vegas/Game/AsyncDeviationReadout.lean)
backtranslates every raw unilateral policy against first-turn clients to one
behavioral source policy with the same typed-state/public-default law. Compiling the
changed source policy gives the reverse inclusion, so both sets of laws coincide. The
[compiler opening-safety lemma](../Vegas/Compile/OpeningSafety.lean) proves
that the compiled opponents satisfy the graph simulation hypothesis on every
reachable ready configuration. The [source deviation law](../Vegas/Game/AsyncDeviationDistribution.lean)
applies that simulation, reads the terminal graph configuration and
backtranslates its single graph policy across the whole input distribution.
For finite player types the same source policy matches all typed cells and the
public default record at every instruction boundary under the original opponents,
even when they prescribe guard-invalid reveals. Exact private action recall is
also preserved when those opponents prescribe only effective disclosures.
Both claims use the deployed first-turn clients. The terminal typed-state and
public-default law applies to arbitrary player types. The
[exact first-turn Nash correspondence](../Vegas/Game/AsyncServiceRawNash.lean)
uses equality of prescribed expected payoffs, exact compilation of source
deviations, and a source payoff bound for every raw deviation. Arbitrary
real-valued utilities are integrable on these finite games. The deferred-client
estimate uses an actual-history settlement
range (`AsyncServiceSpec.SettlementRange`) to price the deviation in total variation. The concrete monetary
runtime retains the joint typed-state/default-history/cash law. Native
sequential preservation and the uniform semantic client compiler use
this same runtime and preserve the complete source configuration and payoff law.

Start with [sequential preservation](../Vegas/Game/SequentialCompilation.lean),
[shared signals](../Vegas/Game/SharedSignalImplementation.lean) and
[component continuations](../Vegas/Game/ObservedComponentEquilibrium.lean),
[initial-draw outside options](../Vegas/Game/InitialDrawExit.lean) and their
[shared-signal implementation](../Vegas/Game/SharedSignalInitialExit.lean),
[monetary preservation](../Vegas/Game/PaymentPreservation.lean) and
the [one-packet raw extension](../Vegas/Game/OnePacket/Raw/Extension.lean).
Their imports identify the actual proof adapters. The
[open-problems guide](sequential-se-open-problems.md) distinguishes hypotheses
from future service, audit and source refinements.

The [ordinary compiler capstones](../Vegas/Game/CompilerCorrectness.lean)
compare actual bounded clients with source and canonical graph execution.
The [operational refinement](../Vegas/Pending/GraphRefinement.lean) covers
arbitrary raw responses and schedulers, with completion conditional on service.

The [Odds–Evens raw instance](../Vegas/Examples/OddsEvens/RawEquilibrium.lean)
consumes the forced-exit theorem and the
[imperfect-evidence adapter](../Vegas/Pending/ThinnedCountCollection.lean).
The [instance guide](sequential-se-instances.md) describes their exact scope.
The [semantic client compiler](../Vegas/Game/ClientCompiler.lean) selects
a consistent bounded-menu completion uniformly for each source equilibrium.
The [assessment fidelity contract](../Vegas/Game/OnePacket/AssessmentFidelity.lean)
retains intended decision laws, actual replay posteriors and clean-boundary
continuations of that completion. Every intended site has a genuine native site,
and every legal history in the source fiber is replayed there.

The one-packet game [delivers the program](../Vegas/Game/OnePacket/Delivery/Laws.lean),
and a failure costs its player
[what the general theorem asks](../Vegas/Game/OnePacket/Delivery/Payoffs.lean). This covers
two programs, the one in which players may omit actions and the one in which they may not. An
[outline](../Vegas/Game/ProgramOutline.lean) says what matters of a history in each. The
[one-packet equilibrium](../Vegas/Game/OnePacket/Delivery/Preservation.lean) is an
instance of the theorem about delivered games, and the
[fidelity proof](../Vegas/Game/OnePacket/Delivery/Fidelity.lean) reads the contract off
the delivered assessment.

The [raw assessment transport](../Vegas/Game/OnePacket/Raw/AssessmentExtension.lean)
keeps corresponding local laws and complete normalized history laws through
the audit and private response aliases. The
[physical fidelity adapter](../Vegas/Game/ClientAssessmentFidelity.lean) composes
that certificate with the existing callback decoder.
The [audited continuation contract](../Vegas/Game/ClientContinuation.lean)
retains complete normalized histories jointly with actual settled payoff from
matching legal starts, and clean source/physical continuations with ordinary
source utility. Its certificate and the retained native SE are stored in the
compiled artifact before selection.
[Ledger assessment realization](../Interaction/ReactiveLedgerAssessment.lean)
identifies complete physical continuations and source-independent client laws.
The [rational client compiler](../Vegas/Game/RationalClient.lean) takes
executable decision rows at native callbacks and gives the ordinary and
ledger-only policies the exact response laws of those rows. It uses the
[bounded-integer sampler](../Vegas/Foundation/RationalSampling.lean).
The [compiler guide](semantic-client-compiler.md) gives the representation
condition connecting the executable policies to a certified assessment.
[Physical rationality](../Interaction/ReactiveMenuRationality.lean) transports
whole-continuation comparisons to menu-admissible physical policies without
adding a game or an equilibrium definition. Client observable closure and
funding monotonicity live alongside the compiler; common-assessment utility
linearity belongs to the generic protocol analysis layer.

Use `rg` and `python lean-defs.py <files>` to inspect owners before adding
definitions. Share actual operations and isolate hypotheses that vary with a
runtime. Stronger sequential results should reuse the concrete execution and
information definitions; they do not require a universal runtime language.


The complete reactive evaluators in
[ReactiveEvaluation](../Interaction/ReactiveEvaluation.lean) and
[ReactiveResponseEvaluation](../Interaction/ReactiveResponseEvaluation.lean)
derive their evaluator budgets from the scheduler-round horizon and prove
equality with terminal play at every legal starting history. Compiler artifacts
and paper-facing results use complete execution and full sequential equilibrium;
finite-prefix fuel remains local to the corresponding proof adapters.

## Record games

A [record game](../Vegas/Game/RecordGame/Basic.lean) has a finite public tree
and one private record for each player. It is an abstract game class for studying
a single compilation step.
[Protocol](../Vegas/Game/RecordGame/Protocol.lean) presents it as a protocol
with perfect recall, [Play](../Vegas/Game/RecordGame/Play.lean) and
[Beliefs](../Vegas/Game/RecordGame/Beliefs.lean) reduce outcomes and Bayes
beliefs to recursions on the tree, and
[Equilibrium](../Vegas/Game/RecordGame/Equilibrium.lean) characterizes sequential
equilibria by limits of tables.

[Deadlines](../Vegas/Game/RecordGame/Deadlines.lean) says at which turns a player may
fail and what a failure means. The
[network theorem](../Vegas/Game/RecordGame/Network/Preservation.lean) compares such a game
with the one in which actions travel as messages.

Programs reach this theorem in two steps, and only the second one mentions them.

* A protocol is in [record form](../Vegas/Game/RecordGame/RecordForm/Basic.lean) if its
  states split into a public part and private parts. Its
  [record game](../Vegas/Game/RecordGame/RecordForm/Game.lean) has the same
  [results](../Vegas/Game/RecordGame/RecordForm/Results.lean), up to
  [forced moves](../GameTheoryExtensions/Analysis/Protocol/Padding.lean). If some actions are
  [failures](../Vegas/Game/RecordGame/RecordForm/Failures.lean), the network theorem applies.
  A protocol in record form in which players can
  [leave](../Vegas/Game/RecordGame/RecordForm/Exits.lean) has an outline for the
  [delivery theorem](../GameTheoryExtensions/Analysis/Protocol/Delivery/Outline.lean): what a
  player that left has kept does not matter any more. In the
  [program](../Vegas/Game/ProgramExits.lean) a player leaves by omitting an action.
* The [game of a program](../Vegas/Game/ProgramRecordGame.lean) is in record form. The split
  is that of its [states](../Vegas/Source/PublicState.lean). The theorems for programs are
  in [ProgramNetwork](../Vegas/Game/ProgramNetwork.lean).

[Adding ledger operations one at a time](gradual-compilation.md) discusses the steps.

## One-packet assessment layers

The [one-packet library](../Vegas/Game/OnePacket.lean) uses a single acyclic
order. Later parts can use earlier ones.

| Part | Responsibility |
| --- | --- |
| [Protocol](../Vegas/Game/OnePacket/Protocol.lean) | The protocol of the game and its information model. |
| [Replay](../Vegas/Game/OnePacket/Replay.lean) | The program history that the ledger has played, read from its state, and the debts of players who broke the rules. |
| [Choice](../Vegas/Game/OnePacket/Choice.lean) | As-if-honest play, commitments at a chosen slot, and first and later opportunities. |
| [History](../Vegas/Game/OnePacket/History.lean) | What a history records: submissions, sent packets, settled calls and what an owner can recall. |
| [Fidelity](../Vegas/Game/OnePacket/AssessmentFidelity.lean) and [payoffs](../Vegas/Game/OnePacket/ExclusionPayoff.lean) | When an assessment of the ledger realizes one of the program, and the payoff with disqualification. |
| [Delivery](../Vegas/Game/OnePacket/Delivery.lean) | The one-packet game as a delivery of the intended game: places, records, laws and payoffs. |
| [Raw](../Vegas/Game/OnePacket/Raw.lean) | The passage to the raw ledger: assessment extension, coverage and realized payoffs. |

The directory boundaries do not appear in the declaration names.
The [main assembly](../Vegas/Game/SequentialCompilation.lean) composes
these interfaces with the source specification.

## Standalone checked consumers

The [example index](../Vegas/Examples.lean) exposes entry modules for
[Odds–Evens](../Vegas/Examples/OddsEvens.lean),
[coordination](../Vegas/Examples/Coordination.lean),
[correlated initial bits](../Vegas/Examples/CorrelatedInitialBits.lean),
[late opening](../Vegas/Examples/LateOpeningLedger.lean),
[auctions](../Vegas/Examples/Auction.lean), and
[native payments](../Vegas/Examples/ProgramPayments.lean).
The venue and Odds–Evens examples share the two-binding source graph,
periodic service and compiler interfaces. Their individual utilities and
source equilibrium arguments supply the game-specific parts.

The test and example umbrellas are deliberate build roots. A standalone module's
checked assertions consume the production APIs even when no other module imports
its declarations. These standalone examples each protect a concrete behavior:

| Example | Checked behavior |
| --- | --- |
| [BoundedPaymentAuction](../Vegas/Examples/Auction/BoundedPaymentAuction.lean) | Executable bounded-auction transfers retain a profitable conditional-withholding misreport, so truth telling is not dominant for any integer withholding charge. |
| [BoundedPrivateValueAuctionSequential](../Vegas/Examples/Auction/BoundedPrivateValueAuctionSequential.lean) | Truthful bidding has a consistent intended sequential equilibrium and exact full configuration/payoff law for every prior over bounded private values. |
| [BoundedAuctionRoster](../Vegas/Examples/Auction/BoundedAuctionRoster.lean) | One fixed public builder realizes the truthful sequential equilibrium and exact joint configuration/surplus law under every joint valuation prior. |
| [BoundedAuctionService](../Vegas/Examples/Auction/BoundedAuctionService.lean) | One concrete compiled auction assessment retains sequential equilibrium, source-decision fidelity, clean raw and physical play, actual cash and expected utility 8/7 under full pending observation. |
| [CommitTimingInformationSource](../Vegas/Examples/CommitTimingInformationSource.lean) | Alice's honest expected value is one half because her first commitment cannot observe Bob's retained private bit. |
| [ConcurrentRevealOrderDistribution](../Vegas/Examples/ConcurrentRevealOrderDistribution.lean) | The actual raw callbacks at independent reveals yield different terminal store laws under two reveal orders. |
| [OddsEvensConcurrentNative](../Vegas/Examples/OddsEvens/ConcurrentNative.lean) | Actual concurrent bindings and reveals preserve the compiled fair Nash equilibrium and full configuration/payoff law under a checked periodic builder and full pending observation. |
| [TwoGuests](../Vegas/Examples/TwoGuests.lean) | A two-guest Monty Hall game whose open-door guard has three clauses with different completing reveals: exact dataflow and relaxed layers, wrong doors caught at once or only at the car's reveal even after a guest withholds, satisfiable guards with four doors but not three, and Nash preservation on the relaxed graph under every timely builder and in source order under a concrete roster. |
| [CorrelatedInitialBitsInformation](../Vegas/Examples/CorrelatedInitialBits/Information.lean) | Actual private views identify the shared-bit component of an information fiber and support the conditional Bayes-belief transport. |
| [CorrelatedInitialBitsEquilibrium](../Vegas/Examples/CorrelatedInitialBits/Equilibrium.lean) | Existence of intended sequential equilibrium and preservation of every supplied equilibrium on the periodic ledger with a common private bit. |
| [LateDrop.Equilibria](../Vegas/Examples/LateDrop/Equilibria.lean) | Offering a late opening that can be dropped removes a sequential equilibrium: always its decisions, and also its law of results when a type prefers to withhold. Nobody observes the dropped message. |
| [LateLeak.CalibratedPenaltyPreservation](../Vegas/Examples/LateLeak/CalibratedPenaltyPreservation.lean) | The finite late-leak game admits a preserving sequential equilibrium under the calibrated cost bounds, including a forfeit-only construction. |
| [LateLeak.ObservableOutcomeSeparation](../Vegas/Examples/LateLeak/ObservableOutcomeSeparation.lean) | Profitable deferral creates a positive total-variation gap in the observable result law of the finite late-leak game. |
| [LateLeak.SettleLatePreservation](../Vegas/Examples/LateLeak/SettleLatePreservation.lean) | A sufficiently high inclusion probability prevents preservation in the finite settle-late game despite arbitrary prescribed forfeit and charge margins. |
| [LateOpeningRuntimeSourceContinuation](../Vegas/Examples/LateOpeningLedger/SourceContinuation.lean) | The intended source continuation draws Bob's answer from his policy at the observed bit and retains the single private initial draw in its terminal law. |
| [ProgramPaymentsNativeRepresentation](../Vegas/Examples/ProgramPayments/NativeRepresentation.lean) | Equal graph configurations can have different native handle observations and acceptance behavior; the actual execution cannot factor through graph configuration alone. |
| [ProgramPaymentsRuntime](../Vegas/Examples/ProgramPayments/Runtime.lean) | The concrete bounded runtime has the specified Nash choices and exact joint typed-state, default-history and cash settlement law. |

The separate Lean-native validator parses and elaborates Paper in an isolated import
driver. It checks proof-valued declarations, ordinary command scope, and actual
axiom dependencies; the theorem libraries do not import the validator.

Every paper-stated mathematical result needs an exact guarded pin after its full local statement in
[Paper.lean](../Paper.lean). Library results have no separate pin requirement.
Central options, source policy and structural checks apply throughout the tree.
See [validation](../scripts/README.md) and [archived research](archives.md).
