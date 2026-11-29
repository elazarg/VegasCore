# Target ledger model

The [tick ledger](../VegasExperiments/TickLedger.lean) is a target model
with public time, local reception, and fallible block construction. Its
[extensive game](../VegasExperiments/TickLedgerGame.lean) gives every
player an opportunity to act at every tick before settlement. The model
represents delivery failures, relay effects, builder omission, and
unpublished blocks. Service guarantees are hypotheses about particular
laws of this model.

## Parties and state

| Part | Role and local inputs |
| --- | --- |
| Players | At each tick choose one fresh submission, a relay of a held envelope, or a wait. They see the published chain, their own application projection, delivered envelopes, and their own recall. |
| Transport | Samples a joint batch of recipient-specific arrivals. It can use the authored wire traffic and the history of requests and arrivals. It can correlate deliveries and leave an envelope undelivered forever. |
| Builders | The selected builder chooses the order of nominations from its local inbox and the chain. The protocol checks possession, caps the proposal, and consumes published IDs once. The publication law can omit the entire proposal. |
| Contract | Handles only canonical published envelopes. It can reject a call and issue a failed receipt. A separate clock transition applies eligibility and expiry rules to the application state. |
| Watchers | Use their own received traffic and any released admission archive. They can send reports through the same network and local builder path as other traffic. Players can also send evidence as an application message where the contract permits it. |

The kernel samples the initial application state. In a slot, player and
watcher requests use the previous observations. The network samples
arrivals, a builder selects from its local view, publication may succeed,
and the clock advances. Empty published blocks and slots with no
published block are distinct. Every player can act while its decision is
open in the application, after that decision has closed, or while a
rival is waiting for a delivery. The contract determines which
submissions can affect its state. Unheld relay requests have no physical
effect.

Admission assigns a fresh author-local serial and records the send tick
separately from the wire envelope, which carries the fee label and body.
A forwarded copy keeps the original envelope. Each recipient can see its
own receipt ticks. The admission record implements the abstract identity check.
A submission can carry a private input to an admission codec. Transport,
builders, and watchers receive the encoded wire body. A codec that changes
application state must justify which changes are private and who can make them.
A deployment needs to justify which authenticated evidence realizes it.
The global state is available to the semantics and proofs. Node views
are projections of it. Only an optional post-close archive publication
exposes the entire pre-close admission record. Archive release may be
absent or too late for settlement.

The time abstraction is a public canonical slot clock and one bounded
block proposal per slot. The current builder and watcher policies are
exogenous. The model uses a transaction-count capacity and a fee label.
A deployment can supply fee priority, eligibility, and deadline rules
through the selection and contract laws. The model assumes common chain
visibility and abstracts subslot races, reorgs, signing, and replacement. Ethereum
execution clients build from transactions they have received locally.
Their transaction exchange involves announcements and peer requests, so
ignoring relay effects requires a separate argument.
[Ethereum block proposal](https://ethereum.org/developers/docs/consensus-mechanisms/pos/block-proposal/)
· [Ethereum transaction exchange](https://github.com/ethereum/devp2p/blob/master/caps/eth.md#transaction-exchange).

## Service conditions

State these conditions against the actual legal histories and policies
used by the proof, including deviations. Each is a distinct obligation.

* **Content blindness.** A transport that factors through authenticated
  identifiers, send ticks, fees, and the request and arrival history
  satisfies a checked property in the tick model. An opaque or padded
  body leaves presence, fees, order, and timing observable. A compiler
  must account for the information conveyed by those fields.
* **Relay effects.** The transport can respond to a legal relay. A compiler
  that erases relays needs equivalence of the relevant observation and
  outcome laws, or a bound on the gain of the extra policies. There is a
  checked content-blind route in which the rival already holds the packet
  and relaying it changes whether the builder receives it.
  [Relay witness](../VegasExperiments/TickLedgerWitnesses.lean).
* **Arrival and inclusion.** Condition the arrival bound on the history
  and the qualifying owner submission. A separate bound controls selection
  and publication by the deadline given usable receipt. State eligibility,
  capacity, and how duplicate envelopes and competing identifiers affect
  it. A node can get the packet in time and still omit it.
* **Visible openings.** If a rival can use a qualifying opening before a
  payoff-relevant choice, one sufficient protection for the late-leak
  mechanism is inclusion by the opening's last usable deadline. The
  builder may learn the opening after the rival. A bound must condition on
  that visibility event. Openings outside the protection still require an
  incentive comparison if a legal player can send them and a rival can
  see them.
* **Audit coverage.** A collection guarantee is a lower bound on the
  probability that a usable witness reaches a watcher, is reported, and
  the report is published by settlement. Authenticity is a soundness
  obligation. The capture route may require the forbidden envelope and
  its lower serials. A complete archive or a delivered report is useful
  only if it arrives in time.

## What a compilation proof needs

The [typed tick compiler](../VegasExperiments/TickLedgerCompiler.lean)
compiles the sequential source event graph into canonical call validation,
deadline expiry, and automatic source sampling. It installs local clients
from an intended behavioral profile. At a ready observation a client draws its move if it has no canonical
submission to retry. Further attempts reuse the first canonical
submission. A previous wait, relay or noncanonical request leaves the
source choice open. The checked admission codec uses ideal opaque
commitments and issues a readiness credential only at emission. The
contract accepts only player calls and uses on-chain forfeiture. The
generic tick model also admits application-defined watcher reports. On
every legal raw history, the resulting configuration is reachable by the
typed graph from a supported source input. This semantic safety property
includes invalid calls, expiry, and missed slots. Application deadlines use
the canonical tick clock throughout these histories. A successful binding
has an accepted handle with the same typed value. The provenance proof
reuses the source graph application's local invariants.
[Source execution safety](../VegasExperiments/TickLedgerSourceSafety.lean).

With no ready owner, raw submissions and relays cannot change the
graph during block handling. The clock sweep can still execute chance
events. This holds for every service and every joint request. Under the
reserved cutoff, the same block-handling property holds while the ready
owner waits or relays, even when other players send arbitrary calls.
Previously admitted identifiers have already been published, and a newly
accepted call must come from the ready event's owner. If the timer stays live
and the graph is clean, the whole waiting tick keeps the same configuration.
Invalid traffic can still change the views available at later slots.
The cutoff also isolates an active owner's block effect from arbitrary
foreign traffic. A successful call needs its event to have been ready
when its envelope was issued, and it must still be ready at inclusion.
Previously spent envelopes cannot be included again. An early raw opening
can still carry its authentic certificate without a readiness token.
Recipients can learn that value even though the call cannot execute.
The authentication proof covers evidence in local copies, published
blocks and the released admission archive, including carried certificates.
A certificate matching the publicly accepted handle identifies the
successful typed binding's value.
[Certificate provenance](../VegasExperiments/TickLedgerEvidence.lean)
· [Raw acceptance and block handling](../VegasExperiments/TickLedgerSourceSafety.lean)
· [Ready-owner silence at the cutoff](../VegasExperiments/TickLedgerCanonical.lean)
· [Clock sweep and continuation](../VegasExperiments/TickLedgerOwnedContinuation.lean).

For a graph with `N` events and maximum event timeout `D`, a settlement
clock of at least `N(1+D)` yields a complete source configuration on every
legal profile. Expiry drives completion even when every block is missed.
The completed configuration can contain failed or defaulted results.
[Settlement bound](../VegasExperiments/TickLedgerSettlement.lean).

The reserved cutoff service provides a concrete reference for comparing
delivery and publication faults. It routes fresh submissions to the selected
builder in their send slot and leaves player and watcher gossip free. The
builder selects from its local arrivals and the published chain. With capacity
for one submission per possible author, all admissions through each slot
appear on the chain on every legal history. The proof counts unique
authenticated admissions and covers malformed traffic and relays. A published
envelope can still be rejected by the contract. Same-slot arrival and certain
publication are guarantees of this reference service. If the revised service
retains a fraction `r` of each of its transitions, the probability that all
admissions through `n` transitions have been included is at least `r^n`, for
every policy of the revised game.
[Admission invariants](../VegasExperiments/TickLedgerAdmission.lean)
· [Cutoff service and bound](../VegasExperiments/TickLedgerCutoff.lean).

At the reserved cutoff, a timely canonical call from the sole sending
player executes its exact typed graph step. The proof uses the authenticated
packet as encoded on admission and the contract state before the clock
sweep. Watcher traffic may still be published. The typed compiler leaves
application state alone on watcher admission and rejects watcher calls.
At a first ready observation, the compiled request draws the graph
policy's action. If each supported action transmits and preserves a clean
configuration, the projected application after the cutoff has exactly
that event's graph law. The chance command in the sweep has its own exact
graph law on clean configurations. A separate invariant gives every player
a fresh prepared handle on every legal tick history. At a fixed sending
slot, fee and handle, changing the private binding result leaves the
transport's complete input unchanged. This property of admission gives
no restriction on how a policy chooses when to send.
[Binding admission](../VegasExperiments/TickLedgerHonestRequest.lean)
· [Canonical event laws](../VegasExperiments/TickLedgerCanonical.lean)
· [Fresh handles](../VegasExperiments/TickLedgerCandidates.lean).

On the sequential graph, a clean canonical call or an idle slot with
no ready owner preserves the remaining canonical law through the whole
tick. The clock sweep may run several chance events. A newly ready
owner's timer may already have aged one slot by the next observation,
so the proof uses a minimum timeout of two ticks for owned events.

The initialized compiled profile has exactly the intended source readout
law under the reserved cutoff service for every well-formed program and
arbitrary joint priors. The proof maintains that every previously observed
turn has completed and that the remaining canonical execution is clean.
These invariants give the first ready observation and ensure that the
supported bindings and openings can be encoded. Player and watcher gossip
is arbitrary under the cutoff guarantee. Clients can therefore receive
different packet histories while preserving the honest readout.
[Clock sweep](../VegasExperiments/TickLedgerAdvanceLaw.lean)
· [Supported submissions](../VegasExperiments/TickLedgerHonestRequest.lean)
· [Initialized compiler readout](../VegasExperiments/TickLedgerCompiledContinuation.lean).

The [protected ordered compiler](../VegasExperiments/OrderedLedgerCompiler.lean)
already certifies bounded decision windows with reserved delivery and
inclusion. Its proof uses the legal raw histories of that service. The
tick ledger's independent protocol adds a decision every tick and admits
missed arrivals, omissions, and strategically useful rebroadcasts. A proof
for the tick ledger needs an honest execution comparison and one-sided
payoff coverage for each complete unilateral replacement. The
[preservation interface](../VegasExperiments/TickLedgerPreservation.lean)
uses these facts to certify the actual compiled profile and report its
readout error. Exact Nash uses zero error in both comparisons. Exact SE
additionally needs a consistent assessment and continuation optimality
at its zero-mass sites. For countable request menus a common vanishing
tremble constructs a consistent assessment of the actual compiled
strategy. At each site its belief supports exactly the histories with the fewest
choices that had zero probability under the compiled strategy. A bound
on player moves before settlement keeps the rescaled probability mass
summable, including on infinite fibers.
An uncountable menu at a reached decision site rules out full mixing by
ordinary probability mass functions. The cutoff readout supplies honest
fidelity. The SE reduction allows pointwise continuation comparisons
on the supported histories of these beliefs.

A bounded continuation value gives a sufficient local test for both
incentive comparisons. For each player, choose a region of histories
closed under a single legal request with the other clients fixed.
Check that each request's expected next value is at most the current
value and that the value dominates the terminal payoff. These checks
over pure requests bound every mixed or adaptive unilateral policy.
At initialization the value must be at most the source equilibrium
payoff. For SE it must also bound gains at the histories supported by
the consistent completion at an unreached decision. This test requires
a bound on individual histories. The general gain comparison can also
use cancellations across hidden histories in a player's posterior.
The exact typed theorems are conditional on these incentive comparisons.
Honest readout and consistent beliefs under the protected cutoff alone
leave those comparisons to prove.
[Local payoff bounds](../GameTheoryExtensions/Analysis/Protocol/UnilateralPayoffBound.lean)
· [Bounded Bayes completion](../GameTheoryExtensions/Analysis/Protocol/BoundedBayesCompletion.lean)
· [Tick assessment](../VegasExperiments/TickLedgerPreservation.lean).
Existing exact proofs use prior and information hypotheses in addition
to service guarantees. The one-opportunity branch applies only
when there is one information-dependent opportunity, including any ability
to wait or observe before submitting. A limit on accepted transactions
alone supplies no such restriction.

For the checked approximate Nash transfer, suppose the intended source has Nash error `ε₀`,
the actual payoffs have width at most `W`, and the common honest readout
laws are within total variation `D_h`. If every unilateral target policy
can be matched with a source replacement whose readout law is within
`D_d`, the checked transfer gives error `ε₀ + W (D_h + D_d)`. Deriving
`D_h` and `D_d` requires coupling whole executions under those policies.
The typed tick theorem can take a one-sided deviation payoff error `G_d`
directly, giving `ε₀ + W D_h + G_d`. This allows intentional forfeits and
invalid calls to produce outcomes outside the intended source law.
Per-call failure rates need conditioning on the histories actually reached,
and repeated chances for failure accumulate. A small unconditional drop
rate supplies no uniform conditional gain bound for SE. The checked
two-signal comparison has root gain equal to the rare-signal probability
and conditional gain equal to one. At reached sites with consistent
beliefs, the checked bound is root Nash error divided by site reach mass.
[Nash transfer](../GameTheoryExtensions/Analysis/UtilityComparison.lean)
· [Conditional gains](../GameTheoryExtensions/Analysis/Protocol/BoundedSequentialIncentives.lean)
· [Rare observation](../VegasExperiments/TickLedgerWitnesses.lean).

The [service refinement theorem](../VegasExperiments/TickLedgerRefinement.lean)
applies when revised policies keep a fraction `r > 0` of the probability
of each reference transition under every joint request. Through `n`
transitions, every full policy's final readout moves by at most `1 - r^n`
in total variation. The proof permits new observations, outcomes, and
strategic responses on the remaining probability mass. Its continuation
version adds the error of comparing the posterior laws at the starting
site. It applies on a site where that posterior comparison is available.
Separately verified changes multiply their retained fractions.

Two service changes discharge the retained probability condition directly.
[Publication loss](../VegasExperiments/TickLedgerPublication.lean) adds
omission at rate `p` after the proposal. [Alternative delivery](../VegasExperiments/TickLedgerDelivery.lean)
samples a different batch with probability bounded by `p`, conditional
on the physical transport history. The alternative may change who gets
an envelope, deliver it early or late, or respond to a relay. Either
change gives `r = 1 - p`, including under deviations that react to those
events. The initialized cutoff readout gives the revised compiler a
total variation bound of `1 - r^(settle + 1)` against the intended source
law. The compiler's approximate Nash result can reuse an established
deviation comparison with the resulting error added.
[Compiled readout bound](../VegasExperiments/TickLedgerCompiledContinuation.lean).

## Checked impossibility boundaries

* **Required publication.** If each proposal under every builder input
  can go unpublished with positive probability, every legal policy has a
  supported execution with no new blocks up to the finite deadline. A law
  requiring canonical publication cannot then be implemented exactly.
  This includes policies that retry or choose alternate envelopes. It
  applies even if the conditional omission probability at each slot is
  small. A marginal per-slot failure rate can coexist with a guarantee
  that some retry succeeds.
  [Tick ledger obstruction](../VegasExperiments/TickLedgerLimits.lean).
  If the conditional omission probability is uniformly at least `p > 0`,
  every client policy has probability at least `p^n` of an empty chain after
  `n` transitions, counting initialization. Any outcome law requiring a
  published block is at least that far away in total variation. This bound
  uses the conditional guarantee at each proposal and allows correlated failures.
  [Quantitative publication obstruction](../VegasExperiments/TickLedgerPublication.lean).
* **Required canonical calls.** If every selected builder can nominate an
  empty proposal with positive probability at each of its views, every
  legal policy has a supported execution with no included transactions,
  even with guaranteed transport and publication. An exact readout
  requiring a canonical call or report is then impossible.
  [Tick ledger obstruction](../VegasExperiments/TickLedgerLimits.lean).
  In the typed compiler, every successful event binding needs an accepted
  handle, and admission and expiry cannot install that handle. The
  two publication obstructions therefore rule out both NE and SE with
  an exact readout requiring a successful event binding, for every
  client policy. The same lower bound on readout error applies when
  there is a uniform conditional omission bound. Initial input bindings
  are installed at initialization.
  [Typed binding obstruction](../VegasExperiments/TickLedgerBindingLimits.lean).
* **Actionable information before binding.** The fair-wager obstruction
  applies whenever an admissible response can force the opposite bit
  against any profile realizing the fair readout. The packet-presence
  example can send the same body at different times. Content blindness
  alone therefore cannot establish preservation. [Arrival incentives](../VegasExperiments/ArrivalIncentives.lean).
* **Credible disclosure under shared payoffs.** A protected service can
  publish an authentic signal before a later binding. If the recipient can
  then guarantee a higher common payoff, sequential rationality can make
  disclosure profitable even off the intended path. In the checked
  example, the typed source has an SE with a fair private-bit guess.
  On the tick ledger with guaranteed inclusion, fixed clients implement
  that law, and every SE puts probability one on a correct guess. At
  each history consistent with the recipient's certified view, guessing
  the certified bit pays both players one, compared with one half in
  expectation under the intended law. Every exact SE stays at least one
  half away from the intended law in total variation. The result
  quantifies over every target assessment for this contract, including
  assessments that respond to other raw traffic. The contract illustrates the
  obstruction in the tick runtime. It is a separate application from the
  general typed compiler.
  [Disclosure criterion](../GameTheoryExtensions/Analysis/Protocol/DisclosureObstruction.lean)
  · [Checked tick contract](../VegasExperiments/TickLedgerDisclosure.lean).
* **Visible but missed openings.** In the late-opening mechanism, under
  its explicit payoff and action hypotheses, every SE is separated from
  the intended result law. The obstruction concerns that mechanism and
  the allowed late actions. A different fallback or enforcement rule
  changes the hypotheses. [Late-opening separation](../Vegas/Examples/LateLeak/ObservableOutcomeSeparation.lean).
* **Invisible sanctionable actions.** An otherwise profitable deviation
  that stays within the observations a sound audit must leave uncharged
  cannot be deterred by any finite sound audit sanction. This explains why
  coverage needs evidence and successful collection, including on relevant
  deviating histories. [Observable enforcement](../GameTheoryExtensions/Analysis/ObservableEnforcement.lean).

These are scoped obstructions. A source law that assigns mass to timeouts
can accommodate a missed publication. A profitability witness requires
that the extra response can actually affect the payoff.
