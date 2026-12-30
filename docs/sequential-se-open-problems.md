# Non-concurrent sequential-equilibrium preservation: scope and next questions

The retained target is compilation of an abstract commit–reveal game to the
actual bounded ledger. The checked non-concurrent results already
allow partial pending observation and every law of the initial draw. Their main open
questions concern the ledger and evidence assumptions, and operational realizations
of those assumptions. No counterexample below refutes the checked statements.

The [two-player instance](sequential-se-instances.md) exercises positive latency
and imperfect audit coverage on the same ledger with disqualification as monetary preservation.
The [client scenarios](ledger-client-correctness.md#client-decisions-after-irregular-traffic) check concrete failure
responses and useful information in rejected traffic, separating simple
fallback rules from an explicit client with full sequential rationality.
The [uniform semantic compiler](semantic-client-compiler.md) supplies bounded
raw-menu clients through completion and decoding, with ledger realization
under no pending delivery. Its catalogue premises require finite binding, publication and
initial-input value types. The [diagnostic client analysis](ledger-client-correctness.md)
isolates the belief obligation for a manually prescribed policy; it is not an
additional premise of the semantic compiler.
The capstone accepts arbitrary private priors. The
[analysis of correlated private information](sequential-correlated-prior-analysis.md)
explains why, and where correlation does matter.

## Checked starting points

The permanent-exclusion capstone is
`Vegas.abstract_raw_sequentialEquilibrium_preserved` in
[Client/SequentialEquilibrium](../Vegas/Game/Client/SequentialEquilibrium.lean).
It compiles the sequential graph, uses the supplied ledger's relative deadline
durations, and quantifies over a supplied builder and pending-leak rule.
It constructs an actual raw-ledger assessment with whole-continuation
sequential rationality. Its supported paths exclude nobody, incur no count-audit
charge, and preserve the exact joint law of terminal configuration and realized
settled payoff vector. The complete typed terminal store retains the original
initial variables. Applying the fixed source initial-state and public-outcome
readers therefore retains their joint law too; the utility's parameter reader
does not restrict this typed-store conclusion.

The [theorem for disqualification utilities that depend on the inputs](../Vegas/Game/Nash/InputDisqualification.lean) allows the
disqualification utility to be any function of the initial parameter and the player.
At a given legal decision history every continuation retains its initial draw.
The expectation of the disqualification utility under the assessment's belief is therefore
the same for each continuation policy, including at unreached information sets.
The certificate uses ordinary utilities net of the disqualification utility and zero on
disqualification. Its funding comparison can involve different draws on its two sides.
The actual audit settles payoffs in the original units, and their joint law with
the typed configuration is preserved.
In the [private-value auction](../VegasExamples/Auction/BoundedAuctionLedger.lean),
a disqualification costs six plus the bidder's initial valuation. Net payoffs lie
in $[0,18]$, so one-quarter coverage and a deposit of 72 suffice
for truthful bidding.

The [three-instruction late-opening ledger](../VegasExamples/LateOpeningLedger/Model.lean)
has a [ledger with a timely builder](../VegasExamples/LateOpeningLedger/Receipt.lean)
and a sequential equilibrium for every inclusion probability and every fixed
forfeit. Every [abstract sequential equilibrium](../VegasExamples/LateOpeningLedger/SafeEquilibrium.lean)
gives Bob the safe answer. In the ledger, sending at the first late turn lets Bob
remember Alice's certified bit on both acceptance and expiry. Sending at the
second late turn gives the same publication lottery with an empty pending-message
observation at his earlier activation.
[Joint ledger law](../VegasExamples/LateOpeningLedger/Expiry.lean).

For any positive omission probability, consider the same reachable expiry and
the same initial draw with label zero. Bob can bind and publish either bit guess.
Guessing one gives Alice exactly the reward more than guessing zero, for every
forfeit and audit deposit. Her single lawful packet incurs zero audit charge.
Thus even a disqualification utility indexed by her initial draw cannot equal her forfeit
payoff on all these continuations.
[Ledger payoff comparison](../VegasExamples/LateOpeningLedger/Externality.lean).

After Bob observes an opening at his first activation and later sees it expire,
every raw SE gives him payoff one at that binding information set. Every
terminal state supported by his posterior publishes the matching bit guess.
The site exists for each draw and every $q<1$, even if the equilibrium assigns
the late send probability zero. For any compatible raw history, Bob can bind
and publish the matching answer in two receipts, with zero audit charge even
in the presence of hidden foreign traffic. The argument also needs the
initialized bit to survive terminal decoding under arbitrary alternatives.
[Receiver rationality](../VegasExamples/LateOpeningLedger/ReceiverRationality.lean),
[two receipts](../VegasExamples/LateOpeningLedger/ReceiverRounds.lean), and
[receiver information](../VegasExamples/LateOpeningLedger/ReceiverInformation.lean).

After a successful late opening at either timing, each label guess earns Bob
exactly its probability under his raw posterior. If the posterior excludes one
of the three labels, some guess earns at least one half. Safe pays at most two
fifths. If a label has posterior mass $m$, Bob's posterior probability
of publishing a correct label guess is at least $(5m-2)/3$. Ruling out one
label therefore gives a correct-guess probability of at least one sixth.
Both successful observation sites are reachable for every positive inclusion
probability. [Label guesses](../VegasExamples/LateOpeningLedger/LabelGuess.lean)
and [correct-guess probability](../VegasExamples/LateOpeningLedger/PosteriorBound.lean).

Any admissible raw profile reproducing the abstract typed terminal law must
complete Alice's publication at the protected turn on every supported path.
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
[Forfeit bound](../VegasExamples/LateOpeningLedger/Forfeit.lean),
[unilateral comparison](../VegasExamples/LateOpeningLedger/Protected.lean), and
[equilibrium protection](../VegasExamples/LateOpeningLedger/EquilibriumProtection.lean).

For the converse direction, reproducing the abstract terminal configuration puts an upper
bound of $R/2$ on every admissible unilateral sender deviation, separately for each
of the six initial draws. Alice can implement a deviation on one private draw
while retaining her prescribed policy on the other five. This argument uses
only her existing observations and allows arbitrary receiver packet policies.
[Conditional Nash comparisons](../Interaction/Equilibrium/ConditionalNash.lean) and
[the ledger sender bound](../VegasExamples/LateOpeningLedger/DrawIncentives.lean).

The three labels give Bob identical decision records at each canonical late receipt.
After an unseen, dropped second send his record is also identical for both bits.
Every completely mixed Bayes assessment assigns positive probability to each label
at either successful receipt. A missing label in a limiting posterior must therefore
come from the relative rates of trembles. After Alice's last activation only Bob's
policy can affect the continuation. After her event closes, two executions with equal
networks, receipts, builder records, Bob logs and Bob views have the same future law
for these fields. This comparison includes pending envelopes that Bob may never see.
[Receiver information and Bayes support](../VegasExamples/LateOpeningLedger/ReceiverSignals.lean)
and [receiver continuations](../VegasExamples/LateOpeningLedger/ReceiverContinuation.lean).

At either late receipt, the law of Bob's terminal public answer is identical
across all histories giving him the same decision record. Alice's hidden
pending packets and private state can differ. At a successful receipt,
if any label has posterior probability greater than $2/5$, every supported
terminal answer names a most likely label, even from a history with zero
posterior probability. At an observed expiry, every compatible history yields
the matching bit guess. These conclusions concern the answer he publishes
after binding and opening on the ledger.
[Receiver privacy](../VegasExamples/LateOpeningLedger/ReceiverPrivacy.lean) and
[optimal replies](../VegasExamples/LateOpeningLedger/OptimalGuess.lean).

In any raw sequential equilibrium, a player with a clean record assigns zero
probability to a forbidden packet whenever the guaranteed expected charge
strictly exceeds that player's base payoff range and silence is available.
For this ledger, Bob's base payoffs lie in $[-D,1]$. With his deposit above
$1+D$, he stays silent at the interim activation before any event has completed.
Alice can then induce either canonical late lottery by a unilateral deviation.
On an expiry, for some bit and every label, seeing the pending opening raises
the probability of Bob publishing the correct bit guess by at least one half.
[Strict count deterrence](../Vegas/Game/OnePacket/Raw/CountDeterrence.lean),
[unilateral lotteries](../VegasExamples/LateOpeningLedger/TimingDeviation.lean), and
[expiry timing](../VegasExamples/LateOpeningLedger/ReceiptTiming.lean).

Suppose $0<q<1$, the reward and forfeit are nonnegative, Alice's deposit is
nonnegative, Bob's deposit exceeds $1+D$, and $qR-(1-q)D>R/2$.
An equilibrium reproducing the abstract terminal configuration must assign **each label
probability between one fifth and two fifths** at each successful late receipt,
for each bit and timing. If any label were more likely, Bob would publish a
label guess after success. A label-zero Alice would earn $R$ on success and
at least $-D$ on expiry, beating her abstract payoff $R/2$.
The proof includes the audit and the ensuing rounds of binding and opening.
[Posterior bounds](../VegasExamples/LateOpeningLedger/PreservingPosterior.lean).

For either send time and lottery outcome, every supported public answer maximizes
Bob's posterior reward over all six answers. After success he uses only Safe or
a label guess. After expiry he guesses a bit, including when he saw no pending
opening. These conclusions cover every history compatible with his receipt.
[Ledger receiver decision](../VegasExamples/LateOpeningLedger/ReceiverDecision.lean)

For $R>0$, $0<q<1$ and Bob's deposit above $1+D$, there is a bit for which
one private label strictly prefers the first late send and another strictly
prefers the second. These are comparisons of Alice's settled utilities from
actual unilateral policies against the same ledger equilibrium receiver.
At the first late decision Alice remembers her initial draw and her protected
silence. Every history in that information set has the same ledger state.
Her assessed continuation value there dominates both unilateral timing values,
so neither common send time is optimal for every label of that bit.
[Ledger timing preferences](../VegasExamples/LateOpeningLedger/TimingPreference.lean) and
[sender decisions](../VegasExamples/LateOpeningLedger/SenderDecision.lean).

For $D<R/2$ and every $0<q<1$, **no ledger sequential equilibrium reproduces
the abstract terminal configuration** under these deposit assumptions. A true-bit, label-zero
sender earns at least $R/2$ if her first late send succeeds and exactly $R-D$
if it expires after Bob saw it. Her expected payoff strictly exceeds $R/2$.
This counterexample already uses a positive forfeit, for instance $R=2$ and
$D=1/2$. [Ledger small-forfeit separation](../VegasExamples/LateOpeningLedger/TimingPreference.lean)

If Alice’s deposit exceeds $R+2D$, every supported transmission after protected
silence at the first late decision has exactly the authentic bit envelope, including
its identifier, certificate and credential. After this packet she must stay silent at
every further clean decision. The resulting continuation has the same settled value
for every private representation of the packet. Consequently every label that
strictly prefers the second send waits with probability one at its first late activation.
[Sender packets](../VegasExamples/LateOpeningLedger/SenderPacket.lean) and
[the equilibrium waiting decision](../VegasExamples/LateOpeningLedger/SenderContinuation.lean).

When $qD>R$, withholding the last packet pays at most $R-D$, while an
authentic send earns at least $-(1-q)D$. Under the strict deposit conditions,
two labels of one bit then **separate with probability one** after protected
silence. One sends at the first late turn. The other waits and sends at the
second. This holds in every raw sequential equilibrium, including at
$R=2$, $D=6$, $q=0.99$. [Late decisions](../VegasExamples/LateOpeningLedger/LastSend.lean)
and [equilibrium timing](../VegasExamples/LateOpeningLedger/TimingChoice.lean).

**No fixed forfeit works uniformly on the ledger.** With reward 2, forfeit 6,
and inclusion probability 0.99, every raw sequential equilibrium has a different
typed outcome law from every abstract sequential equilibrium whenever Alice’s deposit
exceeds 14 and Bob’s exceeds 7. Both games admit sequential equilibria.
For every fixed $D>R>0$, the same reward and program admit a failing rate $q<1$.
Across the two rewards $2$ and $1/2$, every nonnegative $D$ fails for some rate,
even if the deposits are chosen after the rate. [Ledger separation and quantifiers](../VegasExamples/LateOpeningLedger/Separation.lean).

The two successful receipts each require positive posterior mass on both separating
labels. The [cross-site Bayes identity](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Beliefs/CrossSiteBeliefs.lean)
factors their probabilities through the actual earlier sender histories, even
when those histories have zero equilibrium reach. Every receipt history has a
[first-late ancestor](../VegasExamples/LateOpeningLedger/ReceiptAncestry.lean) with
the actual bit and label. Both [matching continuations](../VegasExamples/LateOpeningLedger/MatchingReceipt.lean)
have positive conditional probability, while [Bob’s recall](../VegasExamples/LateOpeningLedger/ReceiptReach.lean)
rules out the crossed path from a waiting sender to a receipt with a visible pending
packet. The two required positive posteriors contradict consistency of the assessment.

The returned artifact also retains the supplied abstract assessment through
[`ClientAssessmentRefinement`](../Vegas/Game/Client/Specification.lean).
At genuine first source decisions its strategy is the canonical abstract law;
its actual replay posterior is the abstract posterior, including off-path
sites. Every abstract information site has a ledger realization and raw
counterpart; at each corresponding ledger site, every legal source history
has an exact replay preimage. Matching legal starts preserve complete normalized
terminal histories jointly with actual settled payoffs and zero charges.
Clean source boundaries retain ordinary source utility, no disqualifications and no
failed reveals, also for decoded ledger clients. These certificates and the
retained one-packet SE concern the same selected assessment as the raw
equilibrium and initialized settled-payoff law.

The monetary specialization
`Vegas.abstract_raw_programPayouts_preserved` in
[Client/Payouts](../Vegas/Game/Client/Payouts.lean)
additionally retains executable cash with the initial reader and full typed
store for every supplied `ClientCompilation`. It uses that artifact's assessment
and the exact ledger clients decoded from it, including the output of
`ClientSpec.compile`. It separates valuation, declared valuation of a disqualified player and disqualification
transfer, and needs no additional source-equilibrium premise after the artifact
has been supplied.

The direct capstone has the following substantive premises.

* A well-formed source setup, finitely many players, and finite branching of
  ledger nature for the actual bounded execution. Finite initial support
  and wire coverage of binding values imply finitely many abstract histories.
* Either each player's private initial inputs and commitments are independent of the
  remainder given a signal determined by public initial inputs, or there are at most two
  players and the owner of a ready event cannot pass and get a second chance to submit
  for that event on any legal one-packet history.
* The actual raw-history builder supplies the reaction bound, protected inclusion and
  completion. The reaction and inclusion bounds sum to strictly less than
  each owned event's supplied relative deadline.
* The finite wire menu covers every value of each binding, publication and
  initial-input type; these types must be finite. The candidate reserve exceeds the owner's binding-event count as stated in these
  capstones.
* Each disqualified owner's fixed payoff is no greater than its utility at every
  abstract terminal configuration.
* Authentic count evidence has uniform observation coverage and delivery
  coverage conditional on the entire observed list; their product times the
  deposit covers the difference between the player's base payoff at any legal
  terminal raw history and its base payoff at any legal terminal one-packet
  history. The base payoff already accounts for exclusion.

There is no complete-pending-observation premise in the ledger sequential-preservation theorems and no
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
utilities. [Incentive cones](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/IncentiveCone.lean)
· [Sequential comparisons](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Incentives.lean)

Sequential equilibrium additionally requires consistent beliefs for the same
target assessment. Under Bayes beliefs and information closure below a site,
GameTheory identifies a reached conditional comparison with the root
comparison of a spliced deviation, scaled by the site's reach probability.
Root Nash comparisons can therefore cover reached sites under those
hypotheses. Zero-mass sites still need conditional incentive comparisons
under a common consistent belief system. Exact equilibrium implementation
also requires the abstract initialized outcome law. A witness against a
fixed assessment rules out that assessment. To rule out outcome
implementation, the witness must exclude every assessment realizing the
law. [Information localization](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/InformationLocalization.lean)

[Signal refinement](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/SignalRefinement.lean)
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
of the actual gain decides. [Checked timing example](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Tests/InformationTiming.lean)

A propagation model can be studied first on matched continuations. Exhibit
the lawful signal-dependent alternatives and their outcome laws. At copied
sites, check whether the target gains are bounded
by source gains, with errors vanishing under the same perturbations used
for consistency. At other sites, check optimality directly. A small
unconditional change in outcome probability alone cannot bound the
gain conditional on a rare signal. These comparisons apply across builder,
propagation and audit models.

The pending leak rule can read the clock and the ledger history,
so delivery that depends on packet age or recipient is inside the checked
ledger. The comparisons hold because hidden states with the same builder
recall and view have the same delivery law. Added opportunities to act,
relay actions that change another player's delivery, and observations
outside the builder's view need their own comparisons.

### Interfaces between compilation passes

A semantic compiler proof for an executable backend can preserve the
initialized distribution of a specified result, such as typed outputs,
disqualifications and transfers. A strategic pass also needs to account for
the behavior an actor can substitute for its compiled client. State the
semantic equality for the same compiled profile whose incentives are being
certified. A proof about a different profile leaves an additional
comparison to discharge.

The [root and unreached comparison family](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/SequentialIncentiveTransfer.lean)
generates exactly the same incentive cone as the full conditional family
under decision recall and Bayes beliefs at reached sites. Its inputs are
separate source and target protocols, terminal runners, assessments and
result functions. They share player identities and a finite type of results.
Histories, menus, clocks and the lengths of executions can differ. Each
protocol's legal play must be well founded. The comparison theorem works
without a uniform horizon. [Pairwise Bayes equalities](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/BeliefTransport.lean)
pass to the limit before summation, so the SE transfer theorem also covers
information sets with infinitely many histories.

Each target comparison can use any source comparison of that player.
For example, a target decision added by the implementation may be settled
by a source root incentive. In a finite-history target, the
[one-shot reduction](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Decisions/SequentialFromNash.lean)
allows pure alternatives at its unreached sites. Exact law matching,
mixtures of source comparisons and cone membership are ways to discharge
these obligations. Target belief consistency needs its own proof about
one assessment, using a common perturbation sequence for all sites.

For a fixed utility, [expected gain coverage](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Core/UtilityComparison.lean)
can certify the target's root incentives. For each complete legal target
replacement, give a complete legal source replacement of that player whose
gain above the prescribed profile bounds the target gain. Choosing one
replacement for the whole play keeps the comparison subject to the source
player's information. A uniform error in this bound adds to the Nash error.
One way to prove the bound is to show that target deviation payoffs are at
most the matched source values and target prescribed payoffs are at least
the source values. Exact initialized terminal configuration preservation is a separate
semantic claim.

A [continuation comparison](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Decisions/CoupledContinuations.lean)
can prove the deviation bound after the replacements have been fixed.
Couple the two stopped laws and compare an upper bound on the target
continuation value with a lower bound on the corresponding source value.
The coupling may pair different stopping points. A local proof can also
couple successive pieces of the runs with a well-founded progress argument,
allowing a step on one side alone and tracking the error in expectation.

Passes compose by implication between their comparison families. A pass
can change its proof method from law matching to a cone argument and
reuse the same interface at the boundary. Initialized terminal configuration equality
composes separately. A shared
[stochastic terminal configuration](archives.md#results-that-nothing-used), in an archived module,
also composes with incentive implication by pulling utilities back through
conditional expectation. If every original utility can be obtained this
way, transfer through the terminal configuration can be reversed. This applies to
terminal randomization such as a final settlement draw. Information
observed before a player acts changes the alternatives available to that
player and needs a deviation proof.

The [checked example](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/SequentialIncentiveTransferTest.lean)
uses Nash in a one-move normal-form source to certify SE in a two-stage
implementation with an unreached decision. Their prescribed Boolean
terminal configurations agree. A companion regression holds every root law fixed while
changing the unreached response, which breaks SE for one source-equilibrium
utility. To certify a backend translation, establish the incentive and
semantic obligations across the scope of source programs and assessments
that the translation accepts.

The [exact first-turn Nash proof](../Vegas/Game/Nash/Unrestricted.lean)
uses gain coverage in both directions. Prescribed clients have the expected
payoffs of the source profile. Compiling a unilateral source replacement yields
the corresponding target replacement with equal payoff. In the reverse
direction, the gain of any ledger policy is bounded by that of a legal source
replacement. The
[finite-menu execution lemma](../Interaction/Equilibrium/RestrictedContinuation.lean)
carries the result to every response menu that admits the clients. Deferred
clients reach nearly the same states, whoever deviates, and a settlement range
turns that distance into a bound on payoffs.

### Delivered games

A choice that takes effect at once in a program is delivered by the ledger: a player
sends a packet, and a builder includes it. The theorem about
[delivered games](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery.lean) states when
sequential equilibria survive this change, for any two games. The
[one-packet instance](../Vegas/Game/OnePacket/Delivery.lean) shows that the one-packet
game of a program is such a game, and the
[preservation theorem](../Vegas/Game/OnePacket/Delivery/Preservation.lean) follows. The
[road map](tower-roadmap.md) describes the argument and what is open.
The [contingent order game](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/ContingentOrder.lean)
uses the same theorem to solve a buyer's two-deadline order problem.

For finite bounded protocols with decision recall, there is also a
[Nash characterization](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Decisions/SequentialFromNash.lean)
of sequential equilibrium for a given assessment. Its strategy must be Nash,
its beliefs must be sequentially consistent, and each pure one-shot choice
at a zero-mass information site must have nonpositive gain. This can replace
the reached-site portion of a local-comparison proof if Nash is available
for the same strategy and payoff.

## First priority: an explicit audit backend

This is a deployment/refinement obligation, rather than a defect in the
conditional theorem. Inspect the exact definitions
`Vegas.Ledger.CountEvidenceCoverage` in
[Audit/Count](../Vegas/Ledger/Audit/Count.lean).
Count evidence includes a signed envelope and the signed traffic list against
which its serial is judged. That traffic is the model's actual emission record;
it is not automatically a publicly available ledger.

For a fixed family of incentive comparisons with integrable base payoffs,
`GameTheory.Enforcement.uniform_sound_alarm_iff` characterizes a common sound
alarm at a specified deposit. Each gain must be at most that deposit times
the deviating observation mass outside the shared admitted set. An actual
evidence collector must implement an observable alarm with sufficient detection.
For early information priced through fees,
`GameTheory.GameForm.deviation_result_gain_le` bounds the excess gross payoff
of a legal response by Nash error, total variation error times payoff spread,
and the response's extra expected fee. The wager specialization is
`Vegas.Examples.ArrivalIncentives.prediction_advantage_bound`.

For any actual list with a violation by a player, coverage lower-bounds the
probability of observing at least one violation by that player. On each
supported observed list containing one, it lower-bounds the probability of
delivering a witness for the player by the deadline. Per-item bounds also
suffice. Delivery may depend on the entire observation.

The [collector with one report](../Vegas/Ledger/Audit/ReportSelection.lean) submits
the first forbidden item per sender from the observed list. Its coverage
proof accepts arbitrary partial observations with the capture bound and
conditional timely delivery of each selected witness. With whole-batch
capture and delivery coins, the joint charge-vector law agrees with reporting
the full list. The bounded auction uses that collector. The capture law still
takes authenticated count evidence as input.

The [sender archive checker](../Vegas/Ledger/Audit/ReportObservation.lean)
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

The [timed archive result](../Vegas/Ledger/Audit/TimedDelivery.lean) derives the
sender completeness premise from arrival by the inspection clock. It tells
the watcher when it can produce a report using only its delivered archive.
Settlement coverage still needs a bound on archive arrival and report
inclusion within the challenge window.

Early player moves and early audit reports can use the same bounded-inclusion
builder. The [player contract](../Vegas/Ledger/Builder/Timely.lean)
protects the owner's sole identifier for its ready event. Its scope stops at
game traffic. If the ledger also protects the watcher's selected reports, the
watcher can submit by a cutoff that leaves one inclusion bound before
settlement. Each selected witness then arrives with conditional probability
one on every supported observation. The capture bound carries through to
collection. [Protected report delivery](../Vegas/Ledger/Audit/ReportSelection.lean)

The [zero lower bound](../Interaction/Audit/DelayedEvidence.lean) applies when
report delay is unrestricted. In its witness every report is submitted
immediately and included one tick after settlement. Extending bounded
inclusion to reports rules out that builder.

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

## Second priority: a ledger clock and a builder that realizes it

Relative deadlines are already configurable; the source-rank calendar is only
an instance. The checked timing condition is
`reaction(event) + inclusion(event) < duration(event)`. The duration starts when
the event becomes ready, not when the game starts or when a player first sees
the event.

The abstract builder admits several commands between clock advances. Its
reaction, protected-inclusion and completion obligations quantify over every
legal raw history, including silence, malformed responses and horizon-terminal
histories. An externally advancing block clock needs a concrete builder
realization satisfying those same obligations. An honest-path timing estimate
or a numerical positive margin does not supply that realization.

The checked [two-player instance](sequential-se-instances.md) has event duration
six, reaction and inclusion bounds three and two, and proves that its builder is
timely under arbitrary raw play. It combines multiple source decisions with
imperfect evidence capture. Its periodic full-batch builder and empty pending
reception are concrete choices to strengthen independently.

Protected inclusion only protects the owner's sole identifier for an event.
It is not a guarantee to flush the pool or include every malformed duplicate.
Any concrete capacity or fee policy must preserve the actual protected turn
under all raw deviations. Keep this obligation distinct from the bounded
candidate alphabet required by the game model.

## Further strengthening, after the operational examples

* Quantitative failures of the builder: exact SE preservation uses an all-history contract
  guarantees. A probabilistic outage model needs a new explicit conclusion,
  such as an approximate incentive/law bound. Conditioning at rare information
  sets must be controlled; an unconditional outage probability is insufficient.
* Disqualification utility and quit handlers: the checked result gives the failing owner a
  fixed payoff below every abstract terminal utility. Replacing it by a
  history-dependent handler needs a sequential incentive bound at actual
  failure sites and rational continuation play, including consistent beliefs.
  The ability to express a handler does not establish that bound.
* Fees and transfers: the monetary theorem preserves its declared cash model.
  Endogenous fees, opportunity costs, external assets and nonlinear utility
  require an explicit extension of payoffs and funding, followed by a new
  preservation or approximation statement.
* Equilibria in which players withhold on purpose:
  `Vegas.offered_raw_sequentialEquilibrium_preserved` covers the game with omissions, if a player's
  payoff after an omission is fixed, private inputs are independent given the public ones, and those
  of a player that has failed do not matter to the others. Without these conditions, and for the game
  with disqualification, in which players may also bind values that cannot be opened, there is no such
  theorem.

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
