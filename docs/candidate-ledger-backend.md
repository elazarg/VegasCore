# Event-ordered ledger candidate

Clients choose when to send, relay, or wait. Their local observations can
include both published ledger data and transactions learned through
off-chain gossip. An arrival can change what a client knows without a
scheduled callback. Builders and watchers also learn from their own
deliveries. The prototype can record a read of the local view as a peek.
Retained queues and reserved builder lanes give one way to implement a
protected inclusion service.

## Ordered compiler target

The [ordered compiler](../VegasExperiments/OrderedLedgerCompiler.lean)
takes a typed source program, its intended sequential assessment, and
the source, prior, and service certificates. Its output contains an
assessment over the full bounded raw menu, decoded clients, sequential
equilibrium, Nash, and the exact initialized joint typed and settled cash
law. The [two consumers](../VegasExperiments/OrderedLedgerExamples.lean)
instantiate this entry point for Odds–Evens with repeated decisions and
for the two-player auction with an arbitrary joint prior and one decision
opportunity per event.

The ordered [forfeit compiler](../VegasExperiments/OrderedLedgerNash.lean)
accepts an intended approximate Nash profile directly. Under a forfeit
covering the payoff spread, it preserves the same Nash error against all
native policies and retains the exact typed and payoff law. It uses the
same local driver with forfeiture as its enforcement mechanism.

The [ordered driver](../VegasExperiments/OrderedLedgerRuntime.lean)
replays player receipts through the transport at reads. At a protected
cutoff it delivers the reserved event and owner batch, gives the builder
its local inbox and ledger, and passes the packet actually published by
that builder to the contract. It can leave other pending packets outside
the builder's view. An honest or deviating call that qualifies as a timely
conforming sole submission settles with its accepting receipt when its
event completes, even if a rival sees it before that cutoff.

The player route takes the recipient, authenticated packet identity and
admission order. It may give different delay by recipient and order, or
omit a player delivery. The input type has no envelope body. The builder
route uses the registered event and owner address. An emission's presence
or order can still be informative, and eligibility for preservation is
subject to the compiler's source abstraction and prior conditions. The
settlement window separately bounds delivery to the watcher and subsequent
report delivery.

The current game schedules bounded opportunities to send or wait. Within
a service boundary the ordered transport and the local cutoff are executed
as a batch. The proof derives the boundary projection on every legal raw
prefix from authenticated identities, the actual ordered arrivals, and
the local publication rule. It compares to an abstract service with this
same metadata-dependent route, so each chosen route gets its own game and
beliefs. The source compiler's callers supply no transition-agreement
premise. This transfer covers the protected implementation. Optional
actions inside a delivery batch or missed protected cutoffs need their
own deviation and belief arguments.

## Reactive gossip compiler

The [public gossip compiler](../VegasExperiments/GossipLedgerCompiler.lean)
accepts any typed source and intended sequential equilibrium that meets
the compiler's source and prior conditions. A ready event has a bounded
public submission window. Every client can send a raw response, attach
received evidence, or stay silent at its configured opportunities. The public
calendar offers each client one opportunity per pass, and the service can
provide several passes. Time within a pass is abstracted to an order.
Reading the local view is part of deciding whether and what to send.

At each decision, the transport reads the clock, the pending pool, and
the admission history. The client receives the portion delivered to its
route, which can be empty. The age-dependent
realization supports recipient-specific delivery clocks that can depend
on when a packet was sent, and probabilistic delivery rates that depend
on packet age. Delivery can also follow service event order within a
single ledger tick. Recipients retain learned transactions. A packet can
be absent at one read and present at the next
while the pending list stays the same. The retained-queue witness checks
this on a legal trace and finds a raw response enabled by the arrival.
[Age-dependent delivery](../VegasExperiments/AgeGossip.lean) ·
[Raw witness](../VegasExperiments/RetainedQueueWitness.lean).

The memoryless transport is the case in which delivery probabilities
only read the pending list. The compiler takes any finitely branching
arrival law on the same transcript. When the proof compares two hidden
states with the same scheduling and admission transcript, both have the
same arrival law. The proof uses that law to compute the probability of
each operational step and to construct beliefs. Different transports can
give different probabilities and observations, and each gets its own
compiled assessment.

At cutoff, the checked gossip compiler filters the scheduler's full pool
to the event and author lane. Its scheduler is equal to the guarded
roster scheduler. This validates the protected service within the reactive
runtime. The separate ordered transport implements local builder delivery
and selection. The report service certifies a positive lower bound on capturing a
violation witness and submitting evidence on time. The compiler computes
the deposit by dividing the source payoff-gap bound by the guaranteed
collection probability. Neither player visibility nor builder access to
other lanes is used to justify audit coverage.

The artifact contains decoded clients, a sequential assessment on the
full bounded raw menu, a Nash guarantee, and exact joint typed and cash
readout under the prescribed clients. The checked two-player auction
uses one chance to respond for each client at each ready event. Its
truthful law holds for arbitrary joint valuation priors and agrees with
the periodic compiler's payments on the uniform prior. Odds–Evens uses
multiple passes, delivery by service event order, and the independent-prior
branch. Both use imperfect collection. [Compiler consumers](../VegasExperiments/GossipLedgerExamples.lean).

The [forfeit compiler](../VegasExperiments/GossipLedgerNash.lean) accepts
an intended approximate Nash profile directly. It uses the same service
and needs a forfeit covering the source payoff spread. It preserves the
same Nash error against arbitrary native response policies and gives
the exact typed and payoff law on honest play. Its hypotheses have no
private-prior or audit coverage condition.

## Events and decisions

A trace orders client requests, admissions, recipient-specific arrivals,
served peeks, builder cutoffs, ledger publications, and report and expiry
markers. The implementation supplies the causal constraints and a law for
races among enabled events. For example, a player can wait for the next
public block before sending, or send immediately after reading a local
inbox. A builder works with arrivals at its cutoff. Players observe their
own actions and results and the public and private events available to
them. A delivery to somebody else exposes no global trace index to a
player. Its timing may still be inferred from other observations.

Represent deadlines and observable timing by markers such as block
publication, an admission receipt, or a timeout notification. If a player
can measure elapsed time or learn from silence, retain the observations
that distinguish those histories. Two orders that end in the same global
state can yield different information when an arrival crosses a peek.
Two orders with the same local views can also yield different payoffs
when an arrival crosses a builder cutoff. Numerical delays can be omitted
when the order and observations encode their strategic consequences.

A finite extensive game must specify which waits and requests are
available at each information set, and how competing requests are ordered.
One implementation lets a client issue a request immediately or arm its
own wake condition, such as a chosen timer, a public block, or a local
notification. Unobserved deliveries run while the client is waiting. A
served peek or an observable wake condition can lead to its next choice.
Timer choices can share an action only when they induce the same relevant
law of observations and outcomes, or when a separate gain bound justifies
the reduction. Keep repeated polling wherever it can reveal a new view
or alter which requests beat a cutoff. A finite request bound needs a
service rate limit within the horizon or a proof that omitted requests
cannot improve a deviation.

The [ordered transport](../VegasExperiments/OrderedLedgerTransport.lean)
checks the local step semantics on the shared message pool. Moving a
delivery across a peek can change its result while leaving the final pool
state fixed. An unrelated delivery leaves the peek result unchanged. A
builder can include a pending packet once it arrives locally. In this
layer a send and its admission are one operation. An extensive game also
needs the ordering law, request opportunities, typed application steps,
and settlement.

## Components and authority

Share the typed event interface and the application readout between
targets. Keep the execution protocol, legal actions, information sets,
termination argument, and actual terminal payoffs in each target. The
global transition state records in-flight envelopes, local deliveries,
the application, and the published chain. Only the transition kernel
and proofs use that joint state. Each actor's policy takes its own view
and recall. A physical delivery law can read the emitted bytes, relay
requests, clocks, and network conditions modeled by the target. Histories
with the same inputs to that law have the same delivery probabilities.
Latent source values can affect delivery through those inputs, so message
timing and metadata still need an incentive check. Store a send position
or clock on the authenticated envelope record when a route needs it. Use
the clock and events actually exposed to each actor when constructing
that actor's information sets.

| Component | Determines | Boundary |
| --- | --- | --- |
| Transport | Admission, delivery and rebroadcast events, with an order or a joint probability law | The local receipt of a specific envelope. A receipt at one recipient implies receipt elsewhere only under a stated coupling. |
| Block construction | Selection and order using the builder's local pool, chain view and available capacity | A proposed block. An inclusion promise concerns selection and publication given timely receipt. |
| Contract | Which published calls advance typed state, enforce deadlines and make transfers | Typed transitions and executable payments. Contract code sees the published input and whatever authenticated evidence is submitted. |
| Clients and watchers | Send, wait, relay or report based on their own observed histories | Legal deviations and the evidence actually available. Fees and delays enter payoffs when the deployment charges for them. |

The builder can be a fixed local policy or a strategic actor. With a fixed
policy, a deployment guarantee can quantify over a family of such policies.
When builders are strategic, model their moves and incentives or prove the
service properties for every builder policy in the assumed class. Fixed
exogenous scheduling is a premise of the reactive compiler proof. The
checked ordered runner treats a successful build slot as immediately
published. A chain model that separates nomination, block construction and
canonical publication must check the last step against its deadline.

On Ethereum, start with a local pool and block candidate rule. A reserved
service with a hard inclusion bound and an ordinary public-pool service
with a chance of omission are different realizations of those components.
Each realization has to supply its own assumptions about proposer or
builder selection, delivery, capacity, priority, and chain publication.
[Ethereum block proposal](https://ethereum.org/developers/docs/consensus-mechanisms/pos/block-proposal/).

## Ethereum public mempool

The contract processes transactions through the published chain. An
off-chain player can also monitor pending transactions through an
execution node it uses. Each node has its own pool, populated by peer
gossip, and Geth can expose that pool through its txpool_content RPC. The
prototype's local inbox represents the pending information available to a
player from the nodes it can monitor. A local read can contain no relevant
transaction. A peer announcement can also reveal metadata before the
transaction body arrives. [Geth node architecture](https://geth.ethereum.org/docs/fundamentals/node-architecture),
[Geth transaction-pool API](https://geth.ethereum.org/docs/interacting-with-geth/rpc/ns-txpool),
[Ethereum transaction exchange](https://github.com/ethereum/devp2p/blob/master/caps/eth.md#transaction-exchange).

At a choice to send or wait, let the player use the gossip and chain
observations already available to it. Reading that information locally
can be part of the observation when it is immediate, private, and has no
effect on subsequent timing or delivery. The player can ignore any part
of the view. This removes an explicit peek at the same decision point
while retaining strategies that use pending information. The game still
has to cover waiting and reacting to later observations. A query to a
remote node can be an explicit action if its response, timing, or effect
on propagation gives the player a different choice.

Treat arrival at a builder and inclusion in a published block as
separate events. Ethereum builders choose among available candidates
under fee and block-space constraints. The protected lane and its
deadline require a separate service or a certificate for the modeled
inclusion rule. [Ethereum gas and fees](https://ethereum.org/developers/docs/gas/),
[Flashbots builder overview](https://docs.flashbots.net/flashbots-auction/overview#block-builders).

Use the signed transaction hash to identify a relayed copy. Different
signed transactions from the same account can share a nonce. Exact count
settlement therefore needs separate evidence for the application-level
sender sequence. A watcher can record what it observes, while complete
witness coverage by settlement is a service property to establish.
[Geth transaction-pool API](https://geth.ethereum.org/docs/interacting-with-geth/rpc/ns-txpool),
[Ethereum transaction lifecycle](https://ethereum.org/developers/docs/transactions/#transaction-lifecycle).

## Admission, visibility, and inclusion

The table describes a protected-service realization.

| Participant | Local state and decisions |
| --- | --- |
| Admission service | Verifies authorship and binds a fresh sender serial to a game, envelope digest, and admission receipt. Routes addressed traffic to its event lane. |
| Player | Sees the public ledger and available local observations, remembers its own requests, and can send from the raw catalogue, peek, relay, or wait. |
| Builder | Reads the ledger and the arrived candidates in the relevant event lane. Selects according to the published lane rule at its cutoff. |
| Watcher | Keeps its own archive and submits count reports from evidence it has obtained. Any interested party can run a watcher. |
| Settlement verifier | Checks receipts, sender identity, the reported sender prefix, and the count rule. One accepted report charges a sender once. |

An append-only admission log or a non-equivocating issuer binds a unique
envelope to each game, sender, and serial. Fresh responses take the next
serial. Relaying requires the authentic envelope and preserves its
identity. A relay can change the delivery order and hence what someone
learns before acting. An authored response that cites a packet has its
own serial and is audited separately. A deployment that folds rebroadcast
effects into background propagation needs a justification in its
deviation comparison.

Use open gossip as the public-network realization. Recipients may see
pending packets as soon as they arrive, including packets left behind by
a previous event. Recipient-gated delivery is another realization. A gate
that delays reception until the recipient has bound requires confidentiality
for early copies and metadata such as presence, volume, and receipt timing.
Public ledger projection is a separate choice. A deployment can expose
native fields or publish only authorized completion data and opaque
commitment references. The preservation certificate analyzes the actual
public and private observation law under either choice.

For a protected-service target, prove the following separately on legal
histories, including deviations.

* **Opportunity.** A ready owner can react early enough for the transport
  and publication bounds to fit before expiry. Bound the latest protected
  admission and the actual service load.
* **Arrival.** The sole eligible owner envelope admitted within the protected
  window reaches the relevant builder lane by its cutoff. A reserved route
  or a certified bound on delivery can establish this independently of
  player visibility.
* **Selection and publication.** A locally received qualifying envelope gets
  the slot and the resulting block or receipt is published before expiry.
  A reserve per event and author prevents other authors and rebroadcasts
  from consuming the slot. Multiple identifiers by the owner compete for it.
* **Completion.** The contract handles a published call and issues a receipt.
  Expiry or another explicitly modeled fallback settles an unfinished event.

For a release rule that protects already visible messages, use a
deadline-relative coupling. If a rival can use an eligible opening before
its next binding or other payoff-relevant choice, the relevant builder
must receive that opening by its last usable cutoff, and the selection
and publication certificate must still apply. Arrival at the builder may
follow the rival's observation. This coupling addresses the visible-but-dropped
branch. The arrival guarantee for prescribed calls also covers executions in
which no rival sees them. An unconditional implication from player knowledge
to simultaneous builder knowledge would be stronger than either premise.
The [local cutoff lemmas](../VegasExperiments/OrderedLedgerTransport.lean)
separate receipt and selection, and prove that a player can receive a
packet that every local builder policy is unable to publish at cutoff.

The [clocked roster prototype](../VegasExperiments/TimedRetainedQueue.lean)
is a service realization with callbacks inside fixed ledger ticks. It
checks open and gated player delivery for the existing ledger projection.
Its `freshCall_settled` theorem checks the late-drop boundary on every
legal timed history. For a sole, conforming owner call sent early enough
for the protected bound, completing its event requires an accepting
receipt. That excludes defaulting after dropping such an opening, even
if a rival saw it while pending. Calls outside the window, malformed
calls, and competing identifiers require their own incentive analysis.

## Settlement

At close, make the complete settlement evidence available. Watchers can
also keep earlier public arrivals. Allow time to capture evidence and
submit a report to the reserved report lane. Exact collection requires an
actual witness for each violating sender, including the lower serials
needed to establish the violation, and a timely report inclusion. Eventual
delivery alone gives no finite deadline for releasing escrow.

With certain collection, the deposit covers the largest relevant gain
from exceeding the count allowance, including the exit payoff. The
payoff-interval formula gives a conservative deposit. Charging fees or
pricing settlement latency changes the utility to be certified.

## Preservation and replacement criteria

Use the target's actual `ExecutionProtocol` and `InformationModel` at the
compiler boundary. Its clients induce the certified strategy on every legal
decision, including unreached ones. The same strategy supplies the outcome
law and incentive certificates. A stochastic settlement can be part of
the target's terminal execution, so the common readout retains the joint
typed outcome and actual cash law. The two machines may have different
clocks, history types, action menus, schedulers, and transition laws.
[Outcome implementation interfaces](../GameTheoryExtensions/Analysis/Protocol/OutcomeImplementation.lean).
The exact laws compose across passes. Whole-deviation gain bounds add their
errors. Each SE pass supplies consistent beliefs for its target assessment.

* **Semantic law.** Preserve the typed result and settled cash distribution
  under the prescribed clients. Prove protected inclusion, call decoding,
  and audit correctness separately.
* **Nash.** Compare every whole target deviation with a source or one-packet
  deviation. Account for how a peek, wait, or relay can change the client's
  information or which action succeeds at a cutoff. A pre-binding signal
  can improve the value of a choice that the source did not expose. At
  post-binding decisions, check what actions are still available and whether
  choosing among them changes continuation payoffs. An arrival that reveals
  the rival's choice before binding can rule out every Nash profile with the
  source law. A missed inclusion that still lets an opponent learn a pending
  opening can also change incentives and separate the equilibrium outcome
  laws. [Pre-binding arrival](../VegasExperiments/ArrivalIncentives.lean) ·
  [Late opening](../Vegas/Examples/LateLeak/ObservableOutcomeSeparation.lean).
* **Sequential equilibrium.** Construct consistent beliefs using the
  actual ordering law and a common sequence of fully mixed strategies.
  Apply the root comparison at reached sites under the existing recall
  hypotheses. Bound pure-alternative gains at unreached sites, including
  withholding, waiting, and relaying.

The [sequential comparison interface](../GameTheoryExtensions/Analysis/Protocol/SequentialIncentiveTransfer.lean)
accepts these incentive and belief obligations. The existing result for
repeated submission opportunities uses independence given an observed
common signal. The two-player single-opportunity branch handles arbitrary
joint priors when there is only one information-dependent submission
opportunity. A limit on accepted on-chain responses does not enforce that
constraint. For voluntary polling and correlated priors, the premise needs
a service certificate or a separate incentive argument.

The [window refinement](../VegasExperiments/GossipRefinement.lean) takes a
history-dependent conditional transport law. If its law of fresh arrivals
matches the compiler target, all raw transitions agree after projection.
Internal arrival order, replay and copies already known can differ. The
checked first-delivery transport drops duplicate arrivals and implements
the same game. The compiler handles different arrival laws directly when
their inputs fit the authenticated transcript. Other observations can need
new incentive comparisons. A [readout bound for Nash](../GameTheoryExtensions/Analysis/UtilityComparison.lean)
allows an approximate transfer between different runtimes given an honest
law bound and a separate bound for every unilateral deviation. For SE the
corresponding local checks at rare or unreached sites need consistent beliefs.

### When an assumption is necessary

State impossibility against the set of all legal target profiles that
realize the required law. Spell out which contract rules the argument
fixes, such as requiring a signed owner call before a deadline, who can
act with a given signal, or which evidence a settlement can use. A proof
about one compiled profile can refute that profile. A proof uniform over
the law-compatible profiles rules out every compiler into that class.
Allowing another commitment mechanism, a fallback, or additional evidence
changes the class and can change the answer.

| Omitted property | Checked obstruction and its scope |
| --- | --- |
| A physically necessary publication can occur by the deadline | If every legal client policy has a supported execution where all qualifying envelopes miss all usable cutoffs, an intended law requiring some such publication is impossible. Qualifying identifiers can depend on the actual sends and retries on that execution. Each cutoff can fail through missing delivery or through omission by its builder. A single missed cutoff on one optional route establishes only the local failure. [Ordered ledger obstruction](../VegasExperiments/OrderedLedgerImplementation.lean). |
| A rival cannot use a signal to profit before binding | For the fair wager, any target in which every fair-law profile leaves Odd a legal response that forces the opposite bit admits no implementation with Nash error below 26. This quantifies over arbitrary target strategy carriers. A checked delivery race provides that response. The result requires the signal to arrive in time to change an accepted binding. [Actionable arrival](../VegasExperiments/ArrivalIncentives.lean). |
| Avoidance of profitable visible but dropped openings | With the late-opening mechanism's payoff and action conditions, every SE has a positive gap from the intended result law, even after timing is erased. This rules out all SE compilers into that mechanism. Another inclusion service or another economic treatment of a dropped opening changes the hypotheses. [Late-opening separation](../Vegas/Examples/LateLeak/ObservableOutcomeSeparation.lean). |
| Sound evidence for an otherwise profitable deviation | For any finite sanction and randomized alarm based only on the supplied view, a profitable deviation whose view stays inside the views admitted by the soundness requirement cannot be deterred. Conversely, positive mass outside that set suffices for that individual comparison with a large enough penalty. One funded penalty for all deviations needs a bound on gain relative to collection probability. [Observable enforcement](../GameTheoryExtensions/Analysis/ObservableEnforcement.lean). |

Repeated opportunities, correlated priors and strategic relay effects
must be reflected in the target's legal deviations and beliefs. The
single-opportunity and independent-prior conditions are sufficient branches
of the compiler proof. A violation of either branch alone supplies no
universal impossibility theorem. A timing or relay restriction needs a
simulation, a gain bound, or a witness of a profitable action such as the
actionable arrival result above. The ordered compiler realizes the exact
protected service under bounded decision opportunities. A public gossip
target with possible omissions can use approximate Nash transfer if it
bounds the additional gain of every unilateral deviation. The drop rate
alone does not give that comparison or an SE result at rare decisions.
