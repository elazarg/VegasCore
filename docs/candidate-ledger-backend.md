# Candidate ledger backend

Use a retained-queue service with authenticated ingress, separate delivery
routes, public release of pending traffic, and a finite audit window. Keep
the source graph, bounded raw catalogue, readiness credentials, default
semantics and typed readout. The unit of deployment is a game with reserved
capacity, such as a contract on an L2 with an admission service.

## State and trust boundary

| Participant | Local state and decisions |
| --- | --- |
| Admission service | Verifies authorship, assigns each new transmission a sender serial, and issues an authenticated receipt binding that serial to the game, clock and envelope digest. Routes addressed traffic to its event lane. |
| Player | Sees the public ledger and clock, its own private state and recall, and the packets delivered to it by the network. It can send a new bounded-menu response, stay silent, or rebroadcast a packet it possesses. |
| Builder | Reads the delivered inbox for a scheduled event and author, together with the ledger's readiness and receipt data. It applies the agreed lane-selection rule and publishes the result. |
| Watcher | Receives the released evidence into its own archive and submits count reports during settlement. Any interested party can run a watcher. |
| Settlement verifier | Checks receipts, packet identities, the reported sender prefix, and the count rule. One accepted witness charges the sender once. |

The admission service maintains a unique envelope for each
`(game, sender, serial)`. Each fresh authored response takes the next serial
in the sender's contiguous sequence. Rebroadcasts preserve that identity and carry the original receipt. A
player can also cite a received packet in an authored response. That response
gets its own serial and is evaluated under the raw menu and count rule.
One authored response per callback and the finite calendar bound total
admission traffic and size the protected lanes. A deployment implements
admission with reserved capacity and an authenticated append-only receipt
service. Ingress and the builder enforce the prescribed service and keep
their early inboxes private.

## From readiness to inclusion

1. The public clock advances independently of requests. When a source event
   becomes ready, its deadline is the readiness clock plus its configured
   duration. A public polling calendar determines which client can respond
   in each slot. A slot releases the recipient's inbox snapshot, admits one
   authored response, and closes early enough to leave the configured
   ingress-to-lane transit allowance before the builder cutoff. Deliveries
   between inbox releases are buffered for the next callback. The default
   calendar offers retries.
2. A response reaches ingress, which authenticates it and records its
   emission. An addressed packet starts travel to its event-and-author lane.
   Direct delivery and propagation to players follow separate routes.
3. At a lane cutoff the builder takes the highest sender serial among
   eligible unpublished packets already in the lane and includes it in
   the reserved slot. A packet arriving after cutoff remains pending for
   a later slot. The contract checks the call and records its receipt.
   Unaddressed traffic can remain available for gossip and audit.
4. A ready event whose deadline expires takes the existing public default
   transition. The service completes all events within its configured
   horizon.

The contract quantifies over all legal raw play. An owner gets a response
opportunity within the reaction bound. Its sole authored identifier sent
while the event is ready gets a receipt within the protected inclusion
bound, unless the event has already completed. Inclusion latency accounts
for ingress-to-lane transit, the cutoff, and publication. The sum of the
reaction and inclusion bounds fits strictly within each event deadline.
Additional identifiers by the same owner compete in its lane. Other
authors and relay copies cannot consume the protected owner's reservation.
The checked roster prototype places the callback, transit allowance, and
protected inclusion inside one ledger tick. A deployment chooses the
physical tick length and reserves time for each of those phases, including
the latest permitted response. The resulting bound must hold at the
largest admitted occupancy.

Retries use the existing prior condition based on independence given
an observed common signal. A deployment using the single-opportunity
branch must prove that the service offers only one information-dependent
response opportunity for the event. A limit on accepted on-chain responses
alone does not enforce that condition.

## Player reception and relays

Use a conservative release policy for the first candidate. A recipient
can learn pending packets only after its own binding events have resolved.
Earlier public source information remains available from the ledger.
At the first public snapshot satisfying the release policy, the player
route starts delivering previously authored packets. Delivery of each
packet is timed from the later of its emission and that release clock.
A callback exposes arrived packets that are still pending. The client
remembers what it received, including evidence from packets subsequently
included or expired. Packets may stay pending across several callbacks.

Ingress and relays enforce the release policy for each recipient. A relay
must possess the authenticated packet and can accelerate its arrival
after the recipient's release. This allows broadcast to a wider audience
without manufacturing a fresh author, serial, or evidence item. One
design realization is private ingress with recipient-gated delivery.
The deployment must also protect metadata such as presence, length,
sender serial, traffic volume and receipt timing before release. A
plaintext broadcast or an externally observable encrypted packet can
reveal timing before a recipient may read its payload.

Use fixed public publication slots for event updates. At a binding slot
publish the source-authorized readiness and completion fields and an
opaque commitment reference. Deliver submission receipts to their author.
Keep raw envelopes and rejected receipts in the admission archive until
their release policy permits disclosure. A reveal slot publishes the
source result that the event authorizes. This public projection is part
of the candidate's ledger interface.

The end-to-end certificate must show that the public projection before
binding has the right conditional law for the source information it
represents. This includes the timing of callbacks and completion
notices. The checked prototype implements the pending-message release
barrier and retains the existing public ledger projection. Deployment
of the projected ledger and protection of observable side traffic are
separate obligations.

## Settlement

Freeze the game at its close clock and release the admission archive for
audit. This lets players also act as watchers without adding a separate
in-game observation channel. Allow a capture window, followed by a
report-propagation window and the reserved report block. A watcher uses
authenticated envelopes that reached its archive to construct a count
report. Exact collection needs a verifiable witness for each
violating sender, including the lower serials needed to establish the
violation. One report per sender suffices. The reserved lane includes
valid reports received by its cutoff and the verifier charges each
sender at most once. The service certificate therefore includes actual
witness coverage and timely report inclusion. Eventual delivery alone
gives no finite release deadline for the escrow.

Under certain collection the deposit covers the largest relevant gain
from exceeding the count allowance, including the exit payoff. The
existing payoff-interval formula supplies a conservative deposit. This
candidate treats utility as independent of settlement delay. Pricing
latency or charging fees changes the utility to be certified.

## Preservation and replacement criteria

Keep the compiler boundary at the typed source and the resulting physical
clients with their certificates. Use the following checks on the candidate's
actual histories and policies.

* **Semantic law.** The prescribed clients preserve the initialized typed
  configuration, defaults, and settled cash distribution. Protected
  inclusion, response decoding and audit correctness give separate
  obligations.
* **Nash.** Project each whole target deviation to a legal source or
  one-packet deviation and bound its expected gain. Clock-dependent
  histories and relay actions can change deviation laws. A pre-binding
  signal about hidden source data must be accounted for in that
  projection. Once an authenticated count debt is irrevocable, the
  deposit can cover the remaining payoff range under the checked
  settlement guarantee.
* **Sequential equilibrium.** Establish one consistent target belief
  system using the actual delivery law under a common sequence of fully
  mixed strategies. Apply the root comparison at reached sites under
  the existing recall hypotheses. At unreached sites bound the gain of
  pure alternatives, including withholding, retrying and forwarding.
  Prove these bounds from the continuation payoff and available actions.
  A binding barrier by itself establishes neither opening optimality
  nor consistent beliefs.

The existing [sequential comparison interface](../GameTheoryExtensions/Analysis/Protocol/SequentialIncentiveTransfer.lean)
takes these incentive and belief obligations. The
[clocked retained-queue prototype](../VegasExperiments/TimedRetainedQueue.lean)
checks the release barrier and embeds actual timed traces in a support
envelope for service, authenticity, local audit and decision recall.
Its subset distribution is a reachability device. The prototype supplies
recipient and record-specific delays, while the full transport model also
needs state transitions for strategic relays. Assessment beliefs and
incentive comparisons use the timed game's own probabilities.

An end-to-end replacement certificate must cover the full timed response
and transport game. In particular it must exercise a late pending arrival
that changes a legal action, pre-binding metadata discipline, and a
zero-mass opening decision. Odds–Evens and the private-value auction
supply existing compiler consumers for comparing exact typed and cash
laws with the periodic runtime. Strategic transport relays, deployment
lane and release enforcement, and the timed incentive and belief
theorems remain proof obligations for this design.
