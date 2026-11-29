# Timed delivery and local settlement experiment

The experiment lives in [VegasExperiments](../VegasExperiments.lean). It
builds with `lake --wfail build VegasExperiments`. The module boundary
checker enforces that dependencies point from the experiment to Vegas.
The paper's entry point is
[SequentialCompilation](../Vegas/Game/SequentialCompilation.lean).

The [candidate backend design](candidate-ledger-backend.md) combines the
retained queue with clocked player routes and optional recipient-gated delivery.
The [event-ordered ledger candidate](candidate-ledger-backend.md) specifies
voluntary client requests as the next runtime interface.

## Runtime and guarantees

The [timed kernel](../VegasExperiments/TimedRuntime.lean) assigns each
authored packet an emission clock. A player callback uses that player's
arrived packets that are still pending, the public ledger view, and the
player's own recall. Transit times are deterministic functions of the
recipient and the emission record, including its clock.

The [block service](../VegasExperiments/OddsEvensBlockService.lean)
processes the queue delivered by its cutoff, in order. During processing
the builder's action depends on that queue. This service supplies the
three-tick opportunity bound and two-tick protected-inclusion bound
against a six-tick event deadline. The bounds cover arbitrary legal
responses, including malformed submissions and silence.

The [settlement](../VegasExperiments/LocalCountSettlement.lean) models a
watcher reading its own delivered archive after a capture window. The
watcher deduplicates authenticated packet copies and broadcasts at most
one count-violation report per sender. Report propagation consumes a
second window. The settlement builder sees reports that have arrived by
its cutoff, and the following block reserves enough slots for those
reports. The verifier checks the count witness against the carried
authenticated envelopes. The watcher and verifier use local data.
Authentication and unique sender serials come from admission: each
authored packet gets a fresh ID. A deployment needs evidence of unique
admission, such as receipts binding each serial to one envelope. A
sender's signature alone permits conflicting envelopes for the same
serial. Reserved capacity and a watcher that submits evidence are also
service assumptions.

A charge requires an authentic packet in excess of the sender's allowance
and every lower sender serial needed to verify the count. The exact
charge vector needs one such witness per violating sender, including
when the archive is incomplete. The concrete window guarantees
direct capture of the authored traffic by inspection and inclusion of the
resulting reports before settlement. Replayed envelopes keep their
original identities and leave the final charge vector unchanged. The
checked certainty guarantee allows the deposit to be recalculated from
the old guaranteed expected charge. In Odds–Evens the deposit is 200.

## What transports

The block service drains older pending packets before each callback.
Every packet still pending at that decision was emitted in its current
block. Consequently only arrivals with zero transit time in the emission
block affect the callback's pending sample. This fact holds on all legal
histories. Changes to the positive transit times, including clock-driven
variations, may change transport without changing those decision samples.
[Packet ages at callbacks](../VegasExperiments/BlockPendingAge.lean)

The [step comparison](../VegasExperiments/TimedStepAgreement.lean)
uses equality of the active samples to construct a history
correspondence. [Equilibrium transport](../VegasExperiments/TimedEquilibrium.lean)
uses that correspondence for actions, beliefs, and the terminal state
law. [Audited timed compilation](../VegasExperiments/AuditedTimedCompilation.lean)
combines the comparison and the charge-vector proof with the existing
compiler. It accepts any compiler specification and timed delivery whose
next-step laws agree on every legal reference history. It produces a
single target profile that is Nash and part of a sequential equilibrium,
with the exact joint law of the initialized typed readout and settled
payoffs. The certain-collection reference and local runtimes also agree
on the joint settlement law for every strategy profile. This preserves
and reflects Nash at every error tolerance independently of a
sequential assessment.

[Odds–Evens with local settlement](../VegasExperiments/OddsEvensLocalSettlement.lean)
instantiates this for every intended SE assessment and every transit-time
variation preserving the immediate-arrival mask. Its fair case alternates
between one and two ticks on delayed player routes and uses positive
watcher and report delays. The [timed reference instance](../VegasExperiments/OddsEvensTimed.lean)
also provides the simpler demonstration with abstract count collection.

## What changes incentives

Equality of callback observations is one sufficient proof. When a model
changes what a player can see or do, check the continuation payoff of its
new signal-dependent alternatives. A profitable action conditional on a
positive-probability signal gives a profitable deviation at that signal.
Sequential equilibrium also needs consistent beliefs and optimal choices
at unreached decisions. The same initialized payoff and outcome law is a
separate obligation. [Preservation criteria](sequential-se-open-problems.md#preservation-criteria-independent-of-the-ledger)

[Arrival incentives](../VegasExperiments/ArrivalIncentives.lean) checks two
cases. An opaque envelope with data-dependent emission time lets the
second binder infer the first bit at the intermediate tick. In the
two-binding probe, every profile realizing the fair law earns 100 in
expectation for Odd, who can instead use the signal to guarantee 126.
This rules out every Nash implementation of that law in the probe.
At protected opening in Odds–Evens, success pays at least 74 and failure
pays zero, even if the peer's continuation reacts differently to each
choice. Arbitrary additional signals at that choice preserve this
comparison, including randomized signal-dependent replacements.

## An opening can be visible while pending

The [pending-opening runtime](../VegasExperiments/PendingOpening.lean)
puts Even's broadcast at tick one, Odd's private opening callback at
tick two, and inclusion at tick three. Both bindings precede the
broadcast. Odd receives Even's bit on a one-tick route and sees no
packet on a two-tick route. The packet is pending at the callback on
both routes. The builder has a separate protected inclusion guarantee.

A complete target deviation projects to its binding law in the fair
source. Until both bindings are fixed, neither player receives the
opponent's bit. After binding, the legal options at an opening are to
submit the bound bit or omit it. Against the prescribed peer, the
continuation payoff of any signal-dependent publication strategy is at
most that of successful publication for each pair of bits. The bound
yields Nash at every recipient delay. A common fully mixed sequence
supplies consistent beliefs for each target game. Opening optimality
also holds at unreached sites, including a missing packet on the fast
route. The resulting SE preserves the exact fair typed configuration and
cash law. This runtime uses two protected publication slots and a
restricted opening interface with one legal broadcast per player.
Admission, malformed traffic and raw-menu forwarding belong to the
separate audited runtime above. Strategic relays that change
pre-binding information require new deviation comparisons.

## Compiling to the retained queue

[RetainedQueueBackend.compile](../VegasExperiments/RetainedQueueCompiler.lean)
takes a typed source setup, a polling calendar, a finite observation law,
source requirements, a prior certificate, a settlement window and a
proved source assessment. The source requirements cover the wire catalogue,
candidate capacity, well-formedness, exit payoffs and bounds on ordinary
utilities. The adapter uses the supplied source graph, proves the service
guarantees for arbitrary legal raw responses and derives the deposit from
the payoff bounds. It returns the selected bounded raw assessment and
decoded physical clients, with SE, Nash and exact typed and cash laws under
local settlement. The decoded clients also satisfy continuation incentive
bounds against each admissible physical replacement under the same audit.

The [backend](../VegasExperiments/RetainedQueueBackend.lean) reserves a
lane for each event and author. Inclusion selects the latest eligible
packet from the delivered lane and consults published IDs. Unaddressed
traffic stays pending across events and clock advances. The full raw menu
allows malformed submissions, retries, and forwarding of received evidence.
A calendar can supply specific polling lists or use the shared owner
calendar with a chosen number of retries.

The [checked raw history](../VegasExperiments/RetainedQueueWitness.lean)
starts with a malformed packet emitted during Even's first binding block.
It passes a reserved inclusion slot, a clock advance, and expiry. At a
later callback Odd receives the old pending envelope and can reference
its ID in a legal forwarding response. The same response is unavailable
at the callback with an empty delivery. This change is in the actual
response menu, including on a legal history outside prescribed play.

## Compiler consumers and backend comparison

[Odds–Evens](../VegasExperiments/OddsEvensRetainedQueue.lean) supplies a
polling calendar with a designated first binder and repeated callbacks.
Its periodic and retained compilations agree on the joint typed and cash
law and on executable payments of the decoded clients.

The [bounded private-value auction](../VegasExperiments/AuctionRetainedQueue.lean)
uses the same entry point with a finite bid catalogue, private valuation
types, and one retry per owner. For every independent valuation prior,
the decoded retained clients produce the exact truthful typed result and
bidder-surplus law. The periodic and retained clients also agree on
executable payments for the uniform prior.

The [backend comparison](../VegasExperiments/BackendComparison.lean)
relates separately certified backends over a common source. Each compiler
uses its own histories, legal deviations and beliefs. The retained queue
assumes directed delivery at callbacks and protected arrival to an event
lane by its inclusion slot. The [age-dependent compiler target](candidate-ledger-backend.md)
uses the arrival law of the authenticated transcript directly on the full
raw menu. Its service still bounds the opportunities to act and protects
timely inclusion.
