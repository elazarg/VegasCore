# Event-ordered ledger candidate

Clients choose when to send, relay, or wait. Their local observations can
include both published ledger data and transactions learned through
off-chain gossip. An arrival can change what a client knows without a
scheduled callback. Builders and watchers also learn from their own
deliveries. The prototype can record a read of the local view as a peek.
Retained queues and reserved builder lanes give one way to implement a
protected inclusion service.

## Checked compiler target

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

At cutoff, the builder selects from the delivered event and author lane.
The service assumes that the reserved lane has received the eligible
owner packets by this cutoff. The checked scheduler provides reaction,
protected inclusion and completion for all legal raw histories. The
report service separately certifies a positive lower bound on capturing a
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

For protected service, place an admission cutoff after readiness and before
the builder cutoff. The owner can choose when to send. A sole qualifying
owner packet admitted within that window must reach the lane by the
cutoff. The builder selects the highest eligible sender serial already in
that lane. Other authors and relay copies cannot consume the reservation.
Competing identifiers by the same owner share it. The contract handles
the included call and publishes a receipt. An unfinished event defaults
at its expiry marker. Physical implementations budget transit and
publication at the latest permitted send and largest admitted occupancy.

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

Keep the compiler boundary at the typed source and the physical clients.
Use the following checks on the candidate's histories and policies.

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

The exact compiler is for the finite public-window service. Unrestricted
polling and transmission races, strategic rebroadcast that affects who
receives a packet, and missed builder cutoffs on Ethereum need further
certificates. The ordered transport and clocked roster give explicit
execution models for developing those comparisons.
