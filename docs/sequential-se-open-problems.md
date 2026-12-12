# Non-concurrent sequential-equilibrium preservation: scope and next questions

The retained target is compilation of an intended commit–reveal game to the
actual bounded message runtime. The checked non-concurrent results already
allow partial pending observation. Their main open questions concern the prior,
service and evidence assumptions, and operational realizations of those
assumptions. No counterexample below refutes the checked statements.

The [two-player instance](sequential-se-instances.md) exercises positive latency
and imperfect audit coverage on the same forced-exit runtime as monetary preservation.
The [client scenarios](sequential-client-scenarios.md) check concrete failure
responses and useful information in rejected traffic, separating simple
fallback rules from an explicit client with full sequential rationality.
The [uniform semantic compiler](semantic-client-compiler.md) supplies bounded
raw-menu clients through completion and decoding, with ledger realization
under no pending delivery. Its catalogue premises require finite binding, publication and
initial-input value types. The [diagnostic client analysis](ledger-client-correctness.md)
isolates the belief obligation for a manually prescribed policy; it is not an
additional premise of the semantic compiler.
With at most two players and a single submission opportunity per event, the capstone
accepts arbitrary private priors. The [correlated-prior analysis](sequential-correlated-prior-analysis.md)
describes the observed-common-signal theorem for services with repeated opportunities
and the remaining problem of private correlation within each signal component.

## Checked starting points

The permanent-exclusion capstone is
`Vegas.intended_raw_sequentialEquilibrium_preserved` in
[SequentialCompilation](../Vegas/Game/SequentialCompilation.lean).
It compiles the sequential graph, uses the supplied runtime's relative deadline
durations, and quantifies over a supplied scheduler and pending-observation rule.
It constructs an actual raw-runtime assessment with whole-continuation
sequential rationality. Its supported paths exclude nobody, incur no count-audit
charge, and preserve the exact joint law of typed source readout and realized
settled payoff vector. The complete typed terminal store retains the original
initial cells. Applying the fixed source initial-state and public-outcome
readers therefore retains their joint law too; the utility's parameter reader
does not restrict this typed-store conclusion.

The [initial-draw exit theorem](../Vegas/Game/InitialDrawExit.lean) allows the
outside option to be any function of the initial parameter and the player.
At a given legal decision history every continuation retains its initial draw.
The expectation of the outside option under the assessment's belief is therefore
the same for each continuation policy, including at unreached information sets.
The certificate uses ordinary utilities net of the outside option and zero on
default. Its funding comparison can involve different draws on its two sides.
The actual audit settles payoffs in the original units, and their joint law with
the typed configuration is preserved. The [shared-signal theorem](../Vegas/Game/SharedSignalInitialExit.lean)
checks funding within each supported signal component and uses one audit and deposit
across components. The outside option may still vary within each component.
In the [private-value auction](../Vegas/Examples/Auction/BoundedAuctionService.lean),
a default costs six plus the bidder's initial valuation. Net payoffs lie
in $[0,18]$, so one-quarter coverage and a deposit of 72 suffice
for truthful bidding.

The [three-instruction late-opening ledger](../Vegas/Examples/LateOpeningLedger/Model.lean)
has a [certified asynchronous service](../Vegas/Examples/LateOpeningLedger/Receipt.lean)
and a sequential equilibrium for every inclusion probability and every fixed
forfeit. Every [intended sequential equilibrium](../Vegas/Examples/LateOpeningLedger/SafeEquilibrium.lean)
gives Bob the safe answer. In the ledger, sending at the first late turn lets Bob
remember Alice's certified bit on both acceptance and expiry. Sending at the
second late turn gives the same publication lottery with an empty pending-message
observation at his earlier callback.
[Joint native law](../Vegas/Examples/LateOpeningLedger/Expiry.lean).

For any positive omission probability, consider the same reachable expiry and
the same initial draw with label zero. Bob can bind and publish either bit guess.
Guessing one gives Alice exactly the reward more than guessing zero, for every
forfeit and audit deposit. Her single lawful packet incurs zero audit charge.
Thus even an exit payoff indexed by her initial draw cannot equal her forfeit
payoff on all these continuations.
[Native payoff comparison](../Vegas/Examples/LateOpeningLedger/Externality.lean).

After Bob observes an opening at his first callback and later sees it expire,
every raw SE gives him payoff one at that binding information set. Every
terminal state supported by his posterior publishes the matching bit guess.
The site exists for each draw and every $q<1$, even if the equilibrium assigns
the late send probability zero. For any compatible raw history, Bob can bind
and publish the matching answer in two receipts, with zero audit charge even
in the presence of hidden foreign traffic. The argument also needs the
initialized bit to survive terminal decoding under arbitrary alternatives.
[Receiver rationality](../Vegas/Examples/LateOpeningLedger/ReceiverRationality.lean),
[two receipts](../Vegas/Examples/LateOpeningLedger/ReceiverService.lean), and
[receiver information](../Vegas/Examples/LateOpeningLedger/ReceiverInformation.lean).

After a successful late opening at either timing, each label guess earns Bob
exactly its probability under his raw posterior. If the posterior excludes one
of the three labels, some guess earns at least one half. Safe pays at most two
fifths. If a label has posterior mass $m$, Bob's posterior probability
of publishing a correct label guess is at least $(5m-2)/3$. Ruling out one
label therefore gives a correct-guess probability of at least one sixth.
Both successful observation sites are reachable for every positive inclusion
probability. [Label guesses](../Vegas/Examples/LateOpeningLedger/LabelGuess.lean)
and [correct-guess probability](../Vegas/Examples/LateOpeningLedger/PosteriorBound.lean).

Any admissible raw profile reproducing the intended typed terminal law must
complete Alice's publication at the protected service on every supported path.
After a missed protected publication, every admissible continuation has expected
Alice payoff at most $R-(1-q)D$ for reward $R$, nonnegative forfeit $D$, and
nonnegative sender deposit. For each fixed $q<1$, the finite choice
$D=R/(1-q)+1$ makes this bound strictly negative.
A single sender policy reads her own initial candidate and publishes immediately.
It guarantees successful publication and nonnegative payoff against every
admissible receiver policy. Whenever $(1-q)D>R$, **every** raw sequential equilibrium completes Alice's
publication event in the protected first two commands, on every supported
execution of every private draw. A supported first response must attain
the sender's conditional equilibrium value. A response that misses
protection has strictly lower value than immediate opening.
[Forfeit bound](../Vegas/Examples/LateOpeningLedger/Forfeit.lean),
[unilateral comparison](../Vegas/Examples/LateOpeningLedger/Protected.lean), and
[equilibrium protection](../Vegas/Examples/LateOpeningLedger/EquilibriumProtection.lean).

For the converse direction, reproducing the intended typed readout puts an upper
bound of $R/2$ on every admissible unilateral sender deviation, separately for each
of the six initial draws. Alice can implement a deviation on one private draw
while retaining her prescribed policy on the other five. This argument uses
only her existing observations and allows arbitrary receiver packet policies.
[Conditional Nash comparisons](../Interaction/ReactiveConditionalNash.lean) and
[the native sender bound](../Vegas/Examples/LateOpeningLedger/DrawIncentives.lean).

The three labels give Bob identical decision records at each canonical late receipt.
After an unseen, dropped second send his record is also identical for both bits.
Every completely mixed Bayes assessment assigns positive probability to each label
at either successful receipt. A missing label in a limiting posterior must therefore
come from the relative rates of trembles. After Alice's last callback only Bob's
policy can affect the continuation. After her event closes, two executions with equal
networks, receipts, scheduler records, Bob logs and Bob views have the same future law
for these fields. This comparison includes pending envelopes that Bob may never see.
[Receiver information and Bayes support](../Vegas/Examples/LateOpeningLedger/ReceiverSignals.lean)
and [receiver continuations](../Vegas/Examples/LateOpeningLedger/ReceiverContinuation.lean).

At either late receipt, the law of Bob's terminal public answer is identical
across all histories giving him the same decision record. Alice's hidden
pending packets and private state can differ. At a successful receipt,
if any label has posterior probability greater than $2/5$, every supported
terminal answer names a most likely label, even from a history with zero
posterior probability. At an observed expiry, every compatible history yields
the matching bit guess. These conclusions concern the answer he publishes
after binding and opening on the native ledger.
[Receiver privacy](../Vegas/Examples/LateOpeningLedger/ReceiverPrivacy.lean) and
[optimal replies](../Vegas/Examples/LateOpeningLedger/OptimalGuess.lean).

In any raw sequential equilibrium, a player with a clean record assigns zero
probability to a forbidden packet whenever the guaranteed expected charge
strictly exceeds that player's base payoff range and silence is available.
For this ledger, Bob's base payoffs lie in $[-D,1]$. With his deposit above
$1+D$, he stays silent at the interim callback before any event has completed.
Alice can then induce either canonical late lottery by a unilateral deviation.
On an expiry, for some bit and every label, seeing the pending opening raises
the probability of Bob publishing the correct bit guess by at least one half.
[Strict count deterrence](../Vegas/Game/StrictCountDeterrence.lean),
[unilateral lotteries](../Vegas/Examples/LateOpeningLedger/TimingDeviation.lean), and
[expiry timing](../Vegas/Examples/LateOpeningLedger/ReceiptTiming.lean).

Suppose $0<q<1$, the reward and forfeit are nonnegative, Alice's deposit is
nonnegative, Bob's deposit exceeds $1+D$, and $qR-(1-q)D>R/2$.
An equilibrium reproducing the intended typed readout must assign **each label
probability between one fifth and two fifths** at each successful late receipt,
for each bit and timing. If any label were more likely, Bob would publish a
label guess after success. A label-zero Alice would earn $R$ on success and
at least $-D$ on expiry, beating her intended payoff $R/2$.
The proof includes the audit and the ensuing rounds of binding and opening.
[Posterior bounds](../Vegas/Examples/LateOpeningLedger/PreservingPosterior.lean).

For either send time and lottery outcome, every supported public answer maximizes
Bob's posterior reward over all six answers. After success he uses only Safe or
a label guess. After expiry he guesses a bit, including when he saw no pending
opening. These conclusions cover every history compatible with his receipt.
[Native receiver decision](../Vegas/Examples/LateOpeningLedger/ReceiverDecision.lean)

For $R>0$, $0<q<1$ and Bob's deposit above $1+D$, there is a bit for which
one private label strictly prefers the first late send and another strictly
prefers the second. These are comparisons of Alice's settled utilities from
actual unilateral policies against the same native equilibrium receiver.
At the first late decision Alice remembers her initial draw and her protected
silence. Every history in that information set has the same physical state.
Her assessed continuation value there dominates both unilateral timing values,
so neither common send time is optimal for every label of that bit.
[Native timing preferences](../Vegas/Examples/LateOpeningLedger/TimingPreference.lean) and
[sender decisions](../Vegas/Examples/LateOpeningLedger/SenderDecision.lean).

For $D<R/2$ and every $0<q<1$, **no native sequential equilibrium reproduces
the intended readout** under these deposit assumptions. A true-bit, label-zero
sender earns at least $R/2$ if her first late send succeeds and exactly $R-D$
if it expires after Bob saw it. Her expected payoff strictly exceeds $R/2$.
This counterexample already uses a positive forfeit, for instance $R=2$ and
$D=1/2$. [Native small-forfeit separation](../Vegas/Examples/LateOpeningLedger/TimingPreference.lean)

If Alice’s deposit exceeds $R+2D$, every supported transmission after protected
silence at the first late decision has exactly the authentic bit envelope, including
its identifier, certificate and token. After this packet she must stay silent at
every further clean decision. The resulting continuation has the same settled value
for every private representation of the packet. Consequently every label that
strictly prefers the second send waits with probability one at its first late callback.
[Sender packets](../Vegas/Examples/LateOpeningLedger/SenderPacket.lean) and
[the equilibrium waiting decision](../Vegas/Examples/LateOpeningLedger/SenderContinuation.lean).

When $qD>R$, withholding the last packet pays at most $R-D$, while an
authentic send earns at least $-(1-q)D$. Under the strict deposit conditions,
two labels of one bit then **separate with probability one** after protected
silence. One sends at the first late turn. The other waits and sends at the
second. This holds in every raw sequential equilibrium, including at
$R=2$, $D=6$, $q=0.99$. [Late decisions](../Vegas/Examples/LateOpeningLedger/LastSend.lean)
and [equilibrium timing](../Vegas/Examples/LateOpeningLedger/TimingChoice.lean).

**No fixed forfeit works uniformly on the native ledger.** With reward 2, forfeit 6,
and inclusion probability 0.99, every raw sequential equilibrium has a different
typed outcome law from every intended sequential equilibrium whenever Alice’s deposit
exceeds 14 and Bob’s exceeds 7. Both games admit sequential equilibria.
For every fixed $D>R>0$, the same reward and program admit a failing rate $q<1$.
Across the two rewards $2$ and $1/2$, every nonnegative $D$ fails for some rate,
even if the deposits are chosen after the rate. [Native separation and quantifiers](../Vegas/Examples/LateOpeningLedger/Separation.lean).

The two successful receipts each require positive posterior mass on both separating
labels. The [cross-site Bayes identity](../GameTheoryExtensions/Analysis/Protocol/CrossSiteBeliefs.lean)
factors their probabilities through the actual earlier sender histories, even
when those histories have zero equilibrium reach. Every receipt history has a
[first-late ancestor](../Vegas/Examples/LateOpeningLedger/ReceiptAncestry.lean) with
the actual bit and label. Both [matching continuations](../Vegas/Examples/LateOpeningLedger/MatchingReceipt.lean)
have positive conditional probability, while [Bob’s recall](../Vegas/Examples/LateOpeningLedger/ReceiptReach.lean)
rules out the crossed path from a waiting sender to a receipt with a visible pending
packet. The two required positive posteriors contradict consistency of the assessment.

The returned artifact also retains the supplied intended assessment through
[`ClientAssessmentRefinement`](../Vegas/Game/ClientSpecification.lean).
At genuine first source decisions its strategy is the canonical intended law;
its actual replay posterior is the intended posterior, including off-path
sites. Every intended information site has a native realization and raw
counterpart; at each corresponding native site, every legal source history
has an exact replay preimage. Matching legal starts preserve complete normalized
terminal histories jointly with actual settled payoffs and zero charges.
Clean source boundaries retain ordinary source utility, no defaults and no
failed reveals, also for decoded physical clients. These certificates and the
retained one-packet SE concern the same selected assessment as the raw
equilibrium and initialized settled-payoff law.

The monetary specialization
`Vegas.intended_raw_programPayments_preserved` in
[PaymentPreservation](../Vegas/Game/PaymentPreservation.lean)
additionally retains executable cash with the initial reader and full typed
store for every supplied `ClientCompilation`. It uses that artifact's assessment
and the exact physical clients decoded from it, including the output of
`ClientSpec.compile`. It separates valuation, declared exit valuation and exit
transfer, and needs no additional source-equilibrium premise after the artifact
has been supplied.

The direct capstone has the following substantive premises.

* A well-formed source setup, finitely many players, and finite branching of
  physical nature for the actual bounded execution. Finite initial support
  and wire coverage of binding values imply finitely many intended histories.
* Either each player's private initial inputs and commitments are independent of the
  remainder given a signal determined by public initial inputs, or there are at most two
  players and the owner of a ready event cannot pass and get a second chance to submit
  for that event on any legal one-packet history.
* The actual raw-history service supplies opportunity, protected inclusion and
  completion. The opportunity and inclusion bounds sum to strictly less than
  each owned event's supplied relative deadline.
* The finite wire menu covers every value of each binding, publication and
  initial-input type; these types must be finite. The candidate reserve exceeds the owner's binding-event count as stated in these
  capstones.
* Each excluded owner's fixed payoff is no greater than its utility at every
  intended terminal readout.
* Authentic count evidence has uniform observation coverage and delivery
  coverage conditional on the entire observed list; their product times the
  deposit covers the difference between the player's base payoff at any legal
  terminal raw history and its base payoff at any legal terminal one-packet
  history. The base payoff already accounts for exclusion.

There is no complete-pending-observation premise in the native sequential-preservation theorems and no
independent-per-message-delay premise. Those facts distinguish their scope
from the deferred concurrent construction. The evidence-coverage premise requires a capture and delivery law for the chosen backend.

## Preservation criteria independent of the ledger

The pinned GameTheory library expresses Nash and sequential rationality as
families of comparisons between prescribed and deviating outcome laws.
For fixed profiles or assessments and a finite common outcome space,
preservation for every utility is exactly inclusion of each target signed
law difference in the closed convex cone generated by the source
comparisons for the same player. A difference outside the cone gives a
separating utility. Exact backtranslation of deviation laws is one way
to certify inclusion. It is stronger than the cone condition.
The criterion also has a projected version for a linear class of joint
utilities. [Incentive cones](https://github.com/elazarg/GameTheory/blob/c20fa93ca3acdeb05fa75785788ce9a763544bcc/GameTheory/Analysis/IncentiveCone.lean)
· [Sequential comparisons](https://github.com/elazarg/GameTheory/blob/c20fa93ca3acdeb05fa75785788ce9a763544bcc/GameTheory/Analysis/Protocol/Incentives.lean)

Sequential equilibrium additionally requires consistent beliefs for the same
target assessment. Under Bayes beliefs and information closure below a site,
GameTheory identifies a reached conditional comparison with the root
comparison of a spliced deviation, scaled by the site's reach probability.
Root Nash comparisons can therefore cover reached sites under those
hypotheses. Zero-mass sites still need conditional incentive comparisons
under a common consistent belief system. Exact equilibrium implementation
also requires the intended initialized outcome law. A witness against a
fixed assessment rules out that assessment. To rule out outcome
implementation, the witness must exclude every assessment realizing the
law. [Information localization](https://github.com/elazarg/GameTheory/blob/c20fa93ca3acdeb05fa75785788ce9a763544bcc/GameTheory/Analysis/Protocol/InformationLocalization.lean)

[Signal refinement](../GameTheoryExtensions/Analysis/SignalRefinement.lean)
checks one part of this interface. If a player can condition a decision on
an extra signal, collapse the rest of the continuation into one outcome law
per signal and available decision. Changing the prescribed action on just
one signal earns the conditional gain times its probability. Checking pure
conditional alternatives at every supported signal is sufficient even
against randomized signal-dependent decisions. For transfer over all utilities,
each conditional comparison must lie in the cone of the comparisons
against signal-independent decisions. For an unrestricted binary decision
with state-dependent rewards, any change in the posterior can strictly
reverse the prescribed action for some reward. With fixed utility the sign
of the actual gain decides. [Checked timing example](../GameTheoryExtensionsTests/InformationTiming.lean)

A propagation model can be studied first on matched continuations. Exhibit
the lawful signal-dependent alternatives and their outcome laws. At copied
sites, check whether the target gains are bounded
by source gains, with errors vanishing under the same perturbations used
for consistency. At other sites, check optimality directly. A small
unconditional change in outcome probability alone cannot bound the
gain conditional on a rare signal. These comparisons apply across builder,
propagation and audit models.

The pending observation rule can read the clock and the service history,
so delivery that depends on packet age or recipient is inside the checked
runtime. The comparisons hold because hidden states with the same scheduler
recall and view have the same delivery law. Added opportunities to act,
relay actions that change another player's delivery, and observations
outside the scheduler's view need their own comparisons.

### Interfaces between compilation passes

A semantic compiler proof for an executable backend can preserve the
initialized distribution of a specified result, such as typed outputs,
public defaults and transfers. A strategic pass also needs to account for
the behavior an actor can substitute for its compiled client. State the
semantic equality for the same compiled profile whose incentives are being
certified. A proof about a different profile leaves an additional
comparison to discharge.

The [root and unreached comparison family](../GameTheoryExtensions/Analysis/Protocol/SequentialIncentiveTransfer.lean)
generates exactly the same incentive cone as the full conditional family
under decision recall and Bayes beliefs at reached sites. Its inputs are
separate source and target protocols, terminal runners, assessments and
readout functions. They share player identities and a finite readout type.
Histories, menus, clocks and the lengths of executions can differ. Each
protocol's legal play must be well founded; the comparison theorem has no
uniform horizon requirement. The SE transfer theorem uses finite
information fibers to derive the needed Bayes beliefs from consistency.

Each target comparison can use any source comparison of that player.
For example, a target decision added by the implementation may be settled
by a source root incentive. In a finite-history target, the
[one-shot reduction](../GameTheoryExtensions/Analysis/Protocol/SequentialFromNash.lean)
allows pure alternatives at its unreached sites. Exact law matching,
mixtures of source comparisons and cone membership are ways to discharge
these obligations. Target belief consistency needs its own proof about
one assessment, using a common perturbation sequence for all sites.

For a fixed utility, [expected gain coverage](../GameTheoryExtensions/Analysis/UtilityComparison.lean)
can certify the target's root incentives. For each complete legal target
replacement, give a complete legal source replacement of that player whose
gain above the prescribed profile bounds the target gain. Choosing one
replacement for the whole play keeps the comparison subject to the source
player's information. A uniform error in this bound adds to the Nash error.
One way to prove the bound is to show that target deviation payoffs are at
most the matched source values and target prescribed payoffs are at least
the source values. Exact initialized readout preservation is a separate
semantic claim.

A [continuation comparison](../GameTheoryExtensions/Analysis/Protocol/CoupledContinuations.lean)
can prove the deviation bound after the replacements have been fixed.
Couple the two stopped laws and compare an upper bound on the target
continuation value with a lower bound on the corresponding source value.
The coupling may pair different stopping points. A local proof can also
couple successive pieces of the runs with a well-founded progress argument,
allowing a step on one side alone and tracking the error in expectation.

Passes compose by implication between their comparison families. A pass
can change its proof method from law matching to a cone argument and
reuse the same interface at the boundary. Initialized readout equality
composes separately. A shared [stochastic terminal readout](../GameTheoryExtensions/Analysis/IncentiveReadout.lean)
also composes with incentive implication by pulling utilities back through
conditional expectation. If every original utility can be obtained this
way, transfer through the readout can be reversed. This applies to
terminal randomization such as a final settlement draw. Information
observed before a player acts changes the alternatives available to that
player and needs a deviation proof.

The [checked example](../GameTheoryExtensionsTests/SequentialIncentiveTransfer.lean)
uses Nash in a one-move normal-form source to certify SE in a two-stage
implementation with an unreached decision. Their prescribed Boolean
readouts agree. A companion regression holds every root law fixed while
changing the unreached response, which breaks SE for one source-equilibrium
utility. To certify a backend translation, establish the incentive and
semantic obligations across the scope of source programs and assessments
that the translation accepts.

The [exact first-turn Nash proof](../Vegas/Game/AsyncServiceRawNash.lean)
uses gain coverage in both directions. The joint settlement law gives prescribed
expected-payoff equality. Compiling a unilateral source replacement yields
the corresponding target replacement with equal payoff. In the reverse
direction, a target replacement becomes a physical policy whose gain is
bounded by a legal source replacement. The
[finite-menu execution lemma](../Interaction/ReactiveRestrictedContinuation.lean)
connects this last step to actual play and also serves the deferred-client
proof. The deferred case uses a settlement range to bound its error.

### A Nash route for the fixed-exit proof

For finite bounded protocols with decision recall, the
[Nash characterization](../GameTheoryExtensions/Analysis/Protocol/SequentialFromNash.lean)
states an equivalence for a given assessment. Its strategy must be Nash,
its beliefs must be sequentially consistent, and each pure one-shot choice
at a zero-mass information site must have nonpositive gain. This can replace
the reached-site portion of a local-comparison proof if Nash is available
for the same strategy and payoff.

The [fixed-exit checkpoint comparison](../Vegas/Game/FixedExitSequentialFromNash.lean)
gives a unilateral payoff bound by matching the active laws on supported
reference prefixes until own exit or another chosen checkpoint. Public
exclusion fixes base utility immediately, and irrevocable decoded source debt
fixes it under complete play. A supported checkpoint at which the deviator
can still play needs a separate inequality between the actual continuation
values. This permits a proof to stop, for example, at a foreign public
default without assuming that the deviator's value is fixed there. The
same-menu SE adapter uses the special case with own exit as its only stop.
For different runtimes the stopped-law coupling permits different histories
and separate upper and lower bounds.

The [fixed-exit Nash reference](../Vegas/Game/FixedExitNash.lean) applies the
first-turn Nash correspondence to the source exclusion utility. Completion
identifies that utility with the native fixed-exit payoff on every supported
terminal history. The one-packet reference uses the original scheduler,
response menu and per-owner candidate budget. The proof invokes raw Nash
preservation in a larger catalogue, then embeds every one-packet deviation
into that game. The [menu transfer](../Interaction/ReactiveMenuNash.lean)
requires the prescribed physical policy to be admitted at every legal
decision of the smaller menu. Here the canonical packet and counted slot
provide that condition, including at decisions reached after a deviation.
The root transfer applies to every prior covered by finite branching.

The first-turn reference and the candidate have the same prescribed expected
payoff by their initialized readout laws. The
[unilateral prefix proof](../Vegas/Game/FirstTurnReferenceRegularity.lean)
checks agreement on deviation histories, including histories with zero
prescribed reach. Before default or focal debt, an actual earlier timely
first response records a submission for a still-ready foreign event. A
repeat callback therefore has no pending submission for that event. This
argument allows repeated activation directly, independently of the prior
condition used for belief consistency. Assessment fidelity identifies the
candidate strategy at genuine first decisions, and the menu forces silence
at the remaining callbacks.

The [exit proof](../Vegas/Game/FirstTurnReferenceExit.lean) rules out foreign
default before own exit using the opportunity and protected inclusion
guarantees. Such a default would give an earlier first response outside the
canonical support on the same history. Together these facts discharge the
root comparison in the original one-packet game.

The one-packet assessment theorem supplies fidelity, consistency, the exact
initialized readout law, and pure-choice optimality at every site of zero
mass under its strategy. The fixed-exit proof combines those local bounds
with the first-turn Nash comparison for the same assessment.
[One-packet assessment and preservation](../Vegas/Game/OnePacket/Incentives/EquilibriumPreservation.lean).

Pooled optimality covers free sites, and own source debt gives indifference.
For a forced site without own debt, the proof selects the keyed or nonlate
gain comparison for the chosen pure alternative and uses its vanishing
error. The site limit lemma accepts different source and native history
types and payoff functions.
[Site limit lemma](../GameTheoryExtensions/Analysis/Protocol/LocalSimulationLimit.lean).

The initialized readout proof depends on strategy convergence and the ledger
service law.
[Initialized readout proof](../Vegas/Game/OnePacket/Incentives/ComparisonRetention.lean).

## First priority: an explicit audit backend

This is a deployment/refinement obligation, rather than a defect in the
conditional theorem. Inspect the exact definitions
`Vegas.EventGraphRuntime.CountEvidenceCoverage` in
[ReactiveCountAudit](../Vegas/Pending/ReactiveCountAudit.lean).
Count evidence includes a signed envelope and the signed traffic list against
which its serial is judged. That traffic is the model's actual emission record;
it is not automatically a publicly available ledger.

For a fixed family of incentive comparisons with integrable base payoffs,
`GameTheory.Enforcement.uniform_sound_alarm_iff` characterizes a common sound
alarm at a specified deposit. Each gain must be at most that deposit times
the deviating observation mass outside the shared admitted set. An actual
evidence service must implement an observable alarm with sufficient detection.
For early information priced through fees,
`GameTheory.GameForm.deviation_readout_gain_le` bounds the excess gross payoff
of a legal response by Nash error, total variation error times payoff spread,
and the response's extra expected fee. The wager specialization is
`Vegas.Examples.ArrivalIncentives.prediction_advantage_bound`.

For any actual list with a violation by a player, coverage lower-bounds the
probability of observing at least one violation by that player. On each
supported observed list containing one, it lower-bounds the probability of
delivering a witness for the player by the deadline. Per-item bounds also
suffice. Delivery may depend on the entire observation.

The [one-report service](../Vegas/Pending/CountReportSelection.lean) submits
the first forbidden item per sender from the observed list. Its coverage
proof accepts arbitrary partial observations with the capture bound and
conditional timely delivery of each selected witness. With whole-batch
capture and delivery coins, the joint charge-vector law agrees with reporting
the full list. The bounded auction uses that service. The capture law still
takes authenticated count evidence as input.

The [sender archive checker](../Vegas/Pending/CountReportObservation.lean)
constructs count reports from bare observed envelopes. It retains a forbidden
packet of serial `k` when the archive contains each serial below `k` from that
sender. Authentication and unique IDs identify every predecessor the verdict
uses. On every legal prefix, a complete archive for one sender supplies a
report exactly when that sender has a violation. Packets from other senders
are unnecessary. The same binding at serial one has opposite verdicts when
the unseen serial zero is a malformed packet or an earlier copy of the
binding. For a permitted opening of an event-bound field, the verdict on
an authentic subarchive agrees exactly when the archive contains an earlier
matching commitment. Treating an incomplete archive as complete can therefore
both miss violations and accuse a lawful sender. A forbidden submission can
also leave the passive view of blocks and leaked traffic empty.

The [timed archive result](../Vegas/Pending/TimedDelivery.lean) derives the
sender completeness premise from arrival by the inspection clock. It tells
the watcher when it can produce a report using only its delivered archive.
Settlement coverage still needs a bound on archive arrival and report
inclusion within the challenge window.

Early player moves and early audit reports can use the same bounded-inclusion
service. The [player contract](../Vegas/Pending/ReactiveAsyncContract.lean)
protects the owner's sole identifier for its ready event. Its scope stops at
game traffic. If the ledger also protects the watcher's selected reports, the
watcher can submit by a cutoff that leaves one inclusion bound before
settlement. Each selected witness then arrives with conditional probability
one on every supported observation. The capture bound carries through to
collection. [Protected report delivery](../Vegas/Pending/CountReportSelection.lean)

The [zero lower bound](../Interaction/DelayedEvidence.lean) applies when
report delay is unrestricted. In its witness every report is submitted
immediately and included one tick after settlement. Extending bounded
inclusion to reports rules out that service.

In the EVM prototype, the watcher samples blocks and configured pools, and the
contract accepts reports only before its audit window closes. The checked audit judges signed submissions, including unconfirmed
traffic, and distinguishes a second fresh submission from the same packet being
observed again. It checks an opening against the sender's earlier signed
commitment. A contract that checks only accepted commitments needs a separate
correspondence argument for signed but unaccepted commitments. A deployment
also needs to relate its transaction identities and fee replacements to the
fresh serial that the model assigns to each emitted envelope.
Its collection rate depends on its network and inclusion law.
[Watcher](https://github.com/elazarg/vegas/blob/8d306fb21dd0aca30670b6589ca4d1f6e8894c2a/src/main/kotlin/vegas/watcher/Watcher.kt#L54-L109)
· [Contract report](https://github.com/elazarg/vegas/blob/8d306fb21dd0aca30670b6589ca4d1f6e8894c2a/src/main/kotlin/vegas/backend/evm/Solidity.kt#L320-L341)
· [Prototype assumptions](https://github.com/elazarg/vegas/blob/8d306fb21dd0aca30670b6589ca4d1f6e8894c2a/docs/AUDITED-RUNTIME.md#L58-L100)

A positive deployment result would need an authenticated source of witnesses
covering every admissible route, including unconfirmed and rejected traffic,
a contract that verifies the same rule, and a lower bound on report inclusion
conditional on each supported observation containing a witness. The existing
enforcement theorem then uses the product of those bounds. Establishing them
for a specified deployment is a separate obligation from the preservation proof.

## Second priority: weaken the private-prior condition

The checked [prior condition](../Vegas/Game/SequentialPrior.lean) admits every joint
prior, including priors with impossible type pairs, for at most two players with a
single submission opportunity per event. An owner may wait, but cannot then receive
another opportunity to submit for that same pending event. The condition ranges over
off-path decisions too. Raw deviations still use the full bounded message menu.

The repair keeps the responder's hidden cells. Every other initial cell is visible
to the other player, whose observation agrees across the two histories. The repaired
draw therefore equals the original supported draw. A single opportunity also rules
out the late decisions at which the proof has to compare posterior weights.
The [bounded auction](../Vegas/Examples/Auction/BoundedAuctionService.lean) consequently
preserves the truthful joint outcome and surplus law under any valuation prior on
such a service. An [explicit event-tagged roster](../Vegas/Examples/Auction/BoundedAuctionRoster.lean)
satisfies those conditions for every joint valuation prior. The separately instantiated
periodic service uses uniform private values.

For a builder offering retries, an [observed common signal](../Vegas/Game/ObservedComponentEquilibrium.lean)
can account for additional correlation. Every player must determine the same
signal from its own initial observation, and each supported conditional prior
must satisfy the component compiler's hypotheses under the shared service,
evidence rule and deposits. The resulting raw sequential equilibrium preserves
the initialized joint configuration/payoff law, with no defaults or charges on
supported paths. The [correlated-bit game](../Vegas/Examples/CorrelatedInitialBits/Equilibrium.lean)
instantiates this theorem on a periodic ledger with full pending observation.
Each intended information site has a global raw counterpart recovering its intended
posterior, and first-decision action fidelity holds for the assembled clients.
[Global assessment fidelity](../Vegas/Game/ConditionedAssessmentFidelity.lean)
A global raw start sharing the control of a represented clean component
boundary preserves the original intended continuation's full configuration
and settled-payoff law. Its supported continuations have complete readout,
no defaults or failed reveals, and zero audit charges.
[Shared-signal continuation](../Vegas/Game/ObservedComponentEquilibrium.lean)
The complete normalized-history guarantee in `ClientCompilation` still applies
to the component compilations. A global certificate of that guarantee remains
a separate target.

A correlated prior with a connected support graph can leave every shared
statistic constant. For retries with arbitrary residual correlation, the
comparison of off-path incentives across hidden types at late decisions remains
open. With two players, the responder repair can reuse the supported initial
draw. With more players it can also require a new joint draw.
[Prior analysis](sequential-correlated-prior-analysis.md)

## Third priority: a physical clock and service realization

Relative deadlines are already configurable; the source-rank calendar is only
an instance. The checked timing condition is
`reaction(event) + inclusion(event) < duration(event)`. The duration starts when
the event becomes ready, not when the game starts or when a player first sees
the event.

The abstract service admits several commands between clock advances. Its
opportunity, protected-inclusion and completion obligations quantify over every
legal raw history, including silence, malformed responses and horizon-terminal
histories. An externally advancing block clock needs a concrete scheduler
realization satisfying those same obligations. An honest-path timing estimate
or a numerical positive margin does not supply that realization.

The checked [two-player instance](sequential-se-instances.md) has event duration
six, reaction and inclusion bounds three and two, and proves the actual service
contract under arbitrary raw play. It combines multiple source decisions with
imperfect evidence capture. Its periodic full-batch scheduler and empty pending
reception are concrete choices to strengthen independently.

Protected inclusion only protects the owner's sole identifier for an event.
It is not a guarantee to flush the pool or include every malformed duplicate.
Any concrete capacity or fee policy must preserve the actual protected service
under all raw deviations. Keep this obligation distinct from the bounded
candidate alphabet required by the game model.

## Further strengthening, after the operational examples

* Quantitative service failures: exact SE preservation uses all-history service
  guarantees. A probabilistic outage model needs a new explicit conclusion,
  such as an approximate incentive/law bound. Conditioning at rare information
  sets must be controlled; an unconditional outage probability is insufficient.
* Exit utility and quit handlers: the checked result gives the failing owner a
  fixed payoff below every intended terminal utility. Replacing it by a
  history-dependent handler needs a sequential incentive bound at actual
  failure sites and rational continuation play, including consistent beliefs.
  The ability to express a handler does not establish that bound.
* Fees and transfers: the monetary theorem preserves its declared cash model.
  Endogenous fees, opportunity costs, external assets and nonlinear utility
  require an explicit extension of payoffs and funding, followed by a new
  preservation or approximation statement.
* Full source games allowing intended silence: the capstones start from the
  intended game in which publications succeed. A policy-law correspondence
  for a larger source game with rational omissions and retry histories is a
  distinct theorem. Pointwise terminal-state correspondence does not transport
  policies, probabilities or unilateral deviations.

For each strengthening, retain the existing theorem as a regression consumer.
Prefer deriving a missing adapter for the actual execution, observation and
settlement machinery. Add a new abstraction only when both the old theorem and
the new example use it. The concurrent research checkpoint remains the place
to recover other designs; resolving these non-concurrent questions does not
require reopening it.

The [archived correlated-prior analysis](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-correlated-prior-research.md)
contains the detailed splicing, likelihood-ratio and common-best proposals.
The [archived deadline analysis](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-deadline-scope.md)
gives the timing-instance calculation. They are research background with their
own scopes; neither is a checked weakening of the retained capstones.

## Manuscript verification

The strict build checks the retained formal statements and their axiom pins.
A complete manuscript-to-Lean walkthrough of the late-leak statements and
supporting results remains an independent review task: compare each prose
claim, its hypotheses and quantifier order to its exact pin. Passing the source
policy alone does not verify that correspondence. This task does not require
reintroducing concurrent preservation into the active development.
