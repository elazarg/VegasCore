# Checked two-player instances

## Odds–Evens

The source has two Boolean commitments followed by two reveals. [The setup](../VegasExamples/OddsEvens/Setup.lean)
computes the paper's five settlement cases: matching bits pay (126,74), differing
bits pay (74,126), one failed reveal pays (0,200) or (200,0), and two failures pay
(0,0). Utilities are the declared payouts; initial stake deductions, execution
fees and actual asset transfer are separate refinements.

[The fair source assessment](../VegasExamples/OddsEvens/FairProfile.lean) chooses
independent uniform bits and attempts both reveals. Its actual source
information sets, consistent Bayes beliefs and sequential rationality are
checked in [the value proof](../VegasExamples/OddsEvens/FairValue.lean). Every
unilateral abstract policy has expected payout 100 against the fair opponent.
[The law proof](../VegasExamples/OddsEvens/FairDistribution.lean) identifies the complete
typed terminal/payoff distribution and derives expected payout 100 for each
player. [The full-source extension](../VegasExamples/OddsEvens/FullSource.lean) supplies
a sequential equilibrium of the ordinary source menus, where failed commitments
and withheld reveals are legal, with the same joint law. It uses the existing
zero payout for an owner whose reveal fails, without an added forfeit. It
establishes existence of this extension, not preservation of every full-source SE.

## The builder

[The ledger](../VegasExamples/OddsEvens/Ledger.lean) runs the ordinary
ledger with disqualification. Public omission or failed publication permanently
disqualifies its owner. Each event has duration six, with reaction and inclusion
bounds three and two.

Each cycle processes at most 64 pending envelopes, offers activations to Even
then Odd on odd cycles, checks the four expirations, and advances the clock.
There are 32 cycles. Players receive no pending packets in this concrete
instance. This is a bounded periodic ledger instance, not a necessity claim
about blockchain scheduling or capacity.

The shared [clock](../Vegas/Ledger/Periodic/Clock.lean),
[reaction bound](../Vegas/Ledger/Periodic/ReactionBound.lean),
[receipt](../Vegas/Ledger/Periodic/Receipts.lean),
[capacity](../Vegas/Ledger/Periodic/Capacity.lean) and
[completion](../Vegas/Ledger/Periodic/Completion.lean) proofs concern
actual raw histories, including deviations and histories after a disqualification.
Rejected packets still receive ledger receipts. The pending bound
comes from counting every possible activation transmission within the finite
horizon; it is not inferred from honest play. The same certificate applies to
any two-player graph with at most four owned events; it does not require source
order.

## Imperfect evidence and funding

[The evidence collector](../Interaction/Audit/ThinnedEvidence.lean) retains or
loses the entire observed evidence list, and separately retains or loses its
reports. The two rates are parameters in [0,1]. Reports have a one-unit delivery
window. Items within a stage have correlated fates; coverage does not assume
independent sampling of individual messages.

For each actual evidence item, final catch probability is the product of the
capture and delivery rates. [The count adapter](../Vegas/Ledger/Audit/ThinnedCollection.lean)
derives the existing evidence-coverage premise from these kernels. Rates of
one half give catch probability one quarter. The utility spread is at most
200, so deposit 800 meets the funding inequality. This deposit is separate
from the game pot and incurs no charge on the implementing equilibrium's paths.

At quarter coverage, 800 is the least deposit passing the uniform comparison
for either Odds–Evens player. The corresponding minimum for the venue game is
80. Silence by both players gives a compliant history with payoff zero. Each
player also has a raw history in which only its opening succeeds and it earns
the entire survivor payout, 200 or 20 respectively. The fair Odds–Evens raw
equilibrium itself exists at deposit zero. [Exact funding minima](../VegasExamples/TwoBindingFunding.lean)
and [fair zero-deposit equilibrium](../VegasExamples/OddsEvens/ZeroDeposit.lean).

Capture remains a model of an evidence collector; it is not derived from a real
network or identified with the ledger. Malformed authenticated traffic may
require evidence outside ledger inclusion. The operational availability
question in the [open-problems guide](sequential-se-open-problems.md) remains.

## End-to-end scope

[The raw equilibrium](../VegasExamples/OddsEvens/RawEquilibrium.lean)
combines the source assessment, actual builder and imperfect audit funding.
Every abstract source SE has a raw-ledger SE preserving its terminal configuration/payoff
joint law, with nobody disqualified or charged on the supported paths. The ledger
and evidence collector are fixed before the source equilibrium is chosen.
Specializing to the explicit fair assessment gives its exact joint law and
expected payout 100 per player.

[Monetary preservation](../Vegas/Game/Client/Payouts.lean) uses the
same ledger with disqualification and distinguishes executable cash from valuation.
Concurrent SE preservation is separate research; its ledger and information
hypotheses require their own argument.

## Bounded private-values auction

The [auction](../VegasExamples/Auction/BoundedPrivateValueAuction.lean) stores values
from zero through six in owner-private initial variables and computes second-price
cash receipts, with ties favoring Alice and a six-unit failure charge.
Its [truthful abstract assessment](../VegasExamples/Auction/BoundedPrivateValueAuctionSequential.lean)
is a sequential equilibrium for every joint prior over those values.
On any timely builder satisfying the auction's finite branching
and funded audit conditions, the raw equilibrium preserves the joint law of the
truthful terminal configuration and bidder surpluses under that same prior.

One [explicit public builder](../VegasExamples/Auction/BoundedAuctionRoster.lean) works
for every joint prior. Its 22-command calendar offers the owner of each ready
event a single turn. A block whose tagged event is obsolete offers no turn.
Protected inclusion costs zero clock ticks, all pending envelopes are visible,
and deposits of 48 fund the audit. The compiled truthful assessment preserves
the joint law of terminal configurations and bidder surpluses.

The [periodic ledger instance](../VegasExamples/Auction/BoundedAuctionLedger.lean)
specializes to independent uniform values and exposes every fresh foreign
pending message. It uses the shared periodic ledger, disqualification utility minus six,
and deposits of 48. After half-rate batch capture the
[reporter](../Vegas/Ledger/Audit/ReportSelection.lean) selects the first
forbidden witness per bidder and delivers that batch with probability one half.
Each selected witness is collected with probability one quarter given the
actual traffic. The raw
catalogue contains all seven bid values and two candidate slots per bidder.
One compiled assessment retains the source correspondence and full
configuration/settlement law, with no supported disqualifications, failed reveals or
audit charges. Its actual executable cash law is preserved too; each bidder's
expected utility is 8/7. Adding 100 to all terminal utilities, including each
bidder's disqualification utility, preserves the deposit of 48. The guaranteed expected
charge is 12. Measuring the spread against an interval required to contain
zero and the shifted disqualification utility of 94 would incorrectly rule out this
certificate. [Shifted auction](../VegasExamples/Auction/BoundedAuctionLedger.lean)

Useful refinements are an operational evidence-capture producer, a more
selective builder satisfying the same all-history contract, and selective
pending-observation kernels between the empty and full-observation instances.
The general ledger sequential-preservation theorem permits arbitrary finitely
branching observation.

## The price of withholding and disclosure

In [the withholding program](../VegasExamples/WithholdingForfeit.lean), the sole payout
instruction pays one for a failed publication and zero for success. The standard
per-failed-reveal forfeit makes opening optimal against every randomized source
policy exactly when the forfeit is at least one.

[The venue game](../VegasExamples/Coordination/Ledger.lean) uses the same two
Boolean bindings as Odds–Evens with the public payouts of [Coordination.vg](https://github.com/elazarg/vegas/blob/fc688a6/examples/Coordination.vg).
Alice chooses opera with probability 5/6 and Bob with probability 1/6.
This fully mixed abstract assessment is sequential. Either lone survivor
receives 20. Quarter coverage and deposits of 80 fund the periodic ledger.

In [the two-stage disclosure game](../VegasExamples/Coordination/Disclosure.lean)
the receiver sees silence or a certificate for the bound venue. Ignoring
certificates supports the silent mixed Nash profile at zero charge. A receiver
who sees certified opera earns four by matching and one by playing the other
venue. The sender then earns sixteen before the charge, compared with 7/2 on
the silent path. The sharp expected disclosure charge in this game is 25/2.
[The handler scenario](../VegasTests/TrafficScenarios.lean) checks the rejected
credentialless opening, the visible certificate, and both successful continuations.
The compiled mixed clients are Nash against arbitrary ledger packet policies
at zero deposit. On the initialized periodic ledger Alice
can attach an authentic certificate to her first binding at round 136. This
charges exactly one quarter of her deposit on every continuation, even with
further violations. At round 143 the ledger records her certificate and
successful binding and enables Bob's binding. This holds even if Bob has
already submitted an unsolicited packet. At every legal Bob information
history with this certificate and accepted handle, Alice is bound to the
disclosed venue. Every successful later opening by Alice publishes that venue.
In every raw Nash profile preserving the abstract typed law, the probability that this deviation pays at least 16 before audit is at
most $(7/2+d/4)/16$ for Alice's deposit $d$. At zero deposit this is $7/32$.
A continuation that guarantees at least 16 therefore requires $d\ge50$.
A fixed-venue client can secure its chosen publication and avoid disqualification against
every ledger opponent. After certified opera, let $p$ and $r$ be Alice's
probabilities of opening when Bob uses the matching and mismatching clients,
respectively, against the same Alice continuation. Bob's expected gross
payoffs are exactly $20-16p$ and $20-19r$. Matching is strictly preferable
exactly when $16p<19r$. In the ledger raw game every sequential equilibrium that
preserves the selected typed law requires Alice's deposit to be at least 50,
for every nonnegative Bob deposit. After Alice forces the certified binding,
Bob's assessed continuation matches opera on every supported play.
[Deposit lower bound](../VegasExamples/Coordination/DepositBound.lean) ·
[Mathematical argument](venue-disclosure-argument.md) ·
[Receiver payoff comparison](../VegasExamples/Coordination/MatchingClient.lean).
[Initialized certificate](../VegasExamples/Coordination/CertifiedBinding.lean),
[receipt and binding knowledge](../VegasExamples/Coordination/BindingReceipt.lean), and [ledger incentive bound](../VegasExamples/Coordination/DisclosureIncentive.lean).

[Unaudited Odds–Evens](../VegasExamples/OddsEvens/Unaudited.lean) has a one-packet
sequential equilibrium realizing the exact fair joint law. The [first-turn ledger
clients](../VegasExamples/OddsEvens/UnauditedNash.lean) realize that same law at
zero deposit and are Nash against every ledger packet policy. The proof uses
[unaudited Nash preservation with disqualification utility zero](../Vegas/Game/Nash/Unaudited.lean).
A private fair binding followed by an attempt secures 100 against every source
opponent, including one who withholds after seeing the other opening. The same
ledger client secures 100 against arbitrary packet policies and fits the
original two-slot raw menu. Total settlement is at most 200. Thus **every**
zero-deposit raw Nash or sequential equilibrium gives each player 100 in
expectation and distributes all 200 on every supported terminal history.
Joint silence is feasible and pays zero to both, so joint disqualification is excluded
by incentives. [Source security](../VegasExamples/OddsEvens/Security.lean),
[raw equilibrium value](../VegasExamples/OddsEvens/LedgerValue.lean), and
[reachable settlements](../VegasExamples/OddsEvens/SilentPlay.lean).

Some zero-deposit raw sequential equilibrium has exactly the initialized
ledger history law of the fair first-turn clients. Both openings succeed and
each of the four ordered bit pairs has probability one quarter. The result
retains the complete typed source configuration jointly with both payouts.
The probabilities of $(126,74)$ and $(74,126)$ are each one half.
[Fair raw sequential equilibrium](../VegasExamples/OddsEvens/ZeroDeposit.lean).

The selection argument applies to any finite-history two-player game with
decision recall in which two given strategies each secure their player's share
of a common surplus ceiling. Perturb the terminal payoffs by a small multiple
of the change in each history's probability when one player switches to its
security strategy. At equilibrium the two security comparisons and the surplus
ceiling force the sum of squared probability differences to vanish. Factoring
history probabilities by player gives the joint law of the two specified
strategies. As the perturbation vanishes, a limit assessment retains that law
and is sequentially rational for the original payoffs.
[Security strategy selection](../GameTheoryExtensions/Analysis/Protocol/Security/ProfileSelection.lean)
and [equilibrium with profile-dependent rewards](../GameTheoryExtensions/Analysis/Protocol/Transfer/ProfileDependentEquilibrium.lean).

The successful
payoffs 74 and 126 already force an expected charge of at least 52 in the
uniform funding certificate.

## Strategic Monty Hall

In [the three-door game](../VegasExamples/MontyHall.lean), the host may choose
any hidden placement law. A fresh uniform pick followed by switching wins with
probability 2/3 for every legal choice of goat door. Uniform placement gives
the matching upper bound against every independent first pick and every
randomized switch rule conditioned on the pick and opened door. This gives
the value of a completed round. The emitted frontend game's 40-unit guest
and host payouts are checked for every placement, pick and final action. The
value proof abstracts the hosted round and does not cover disqualification or withholding.
[Frontend payout tests](https://github.com/elazarg/vegas/blob/fc688a6/src/test/kotlin/vegas/backend/vegascore/SourceProgramTest.kt)

## Evaluation scope

Of the 41 top-level frontend example programs, 40 elaborate to the straight-line
core. The strategic [MontyHall.vg](https://github.com/elazarg/vegas/blob/fc688a6/examples/MontyHall.vg) elaborates. [MontyHallChance.vg](https://github.com/elazarg/vegas/blob/fc688a6/examples/MontyHallChance.vg) declares
a random role, which that backend rejects. The frontend suite runs Lean on
the emitted programs. [Frontend corpus checks](https://github.com/elazarg/vegas/blob/fc688a6/src/test/kotlin/vegas/backend/vegascore/SourceProgramTest.kt)

For a simultaneous game with one binding and one reveal per player, total
program order takes exactly twice as many dependency rounds as there are
players. Pairwise independent bindings followed by pairwise independent reveals
fit two rounds. In Odds–Evens a binding-to-reveal edge also rules out one
round, so the exact depths are four and two. The count measures precedence;
builder deadlines, inclusion delays and block times require parameters of the builder.
[General round bounds](../Vegas/EventGraph/Relaxation/Rounds.lean) and
[concrete depths](../VegasExamples/OddsEvens/Rounds.lean)

To measure the proof development, run `scripts/proof-inventory.py` and follow
the transitive imports of `Paper` in the generated module inventory. In the `Vegas.*` modules
this reaches 919 modules and 5,736 lexically recognized proof bodies. Of these,
477 modules are in `Vegas.Game` and 64 are worked examples. The supporting
`Interaction.*` and `GameTheoryExtensions.*` layers contribute 102 and 77
modules. These counts include reusable results in imported modules. They
measure module-level proof scope, not the minimal kernel dependencies of
individual theorems.
