# Timed delivery experiment

The experiment lives in [VegasExperiments](../VegasExperiments.lean). It
builds with `lake --wfail build VegasExperiments` and runs as a separate
default build target. Its dependencies point toward the existing Vegas
library. The module boundary checker rejects imports of experiments from
the main libraries and the paper audit. The paper's runtime entry point is
[SequentialCompilation](../Vegas/Game/SequentialCompilation.lean).

## The runtime

The [timed kernel](../VegasExperiments/TimedRuntime.lean) gives each
envelope an emission clock and delays it by a supplied natural number for
each recipient. At a player callback, the kernel learns only authentic
packets that have arrived and are still pending. The player also has its
ledger view and its own recall. Packet delays in this experiment are
deterministic functions of the recipient and the envelope.

The [block service](../VegasExperiments/OddsEvensBlockService.lean) delivers
a queue at the block boundary. The builder processes that delivered queue
in order during the processing phase. Its decisions in that phase are
independent of the current global pending view. Expiry, clock advance and
client callbacks follow the calendar. The service proof supplies the
opportunity bound of three ticks, the protected receipt bound of two and
the six-tick event deadline on arbitrary legal traces.

The [watcher](../VegasExperiments/OddsEvensTimed.lean) constructs count
reports from its delivered archive. Exact detection for a sender requires
that sender's envelopes to have arrived by inspection. The equilibrium
uses the existing bounded-menu count-collection and settlement law.
A deployment still needs an arrival and report-inclusion guarantee within
the settlement window to realize that law with a watcher.

## Equilibrium transport

The block calendar drains the previous block's pending queue before
running its callbacks. At a selected callback, every packet still pending
was emitted in the current block. Its inclusion in the player's timed
pending sample is therefore equivalent to zero delivery delay for that
recipient. The proof ranges over arbitrary legal responses, including
invalid submissions and silence. This is a property of the calendar.
[Packet ages at callbacks](../VegasExperiments/BlockPendingAge.lean)

The [step comparison](../VegasExperiments/TimedStepAgreement.lean)
translates that observation equality into equality of the next-step laws
on all legal reference histories. The two bounded games then have an
exact history correspondence with the same actions and observations.
[Equilibrium transport](../VegasExperiments/TimedEquilibrium.lean) uses the
existing GameTheory action-restriction interface to transport sequential
equilibrium and the terminal state law.

[Timed Odds–Evens](../VegasExperiments/OddsEvensTimed.lean) is the concrete
consumer. Its fair assessment preserves NE, SE and the joint law of the
typed result and audited payoff vector for the supplied player delay
function. A calendar that lets packets remain pending across decision
ticks can expose additional timing information. For such a calendar, the
exact step comparison needs another argument or must be replaced by a
direct incentive and belief comparison.
