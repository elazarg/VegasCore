# A common presentation of compilation and incentives

## Compiler theorems

Give each theorem a source profile or assessment, a target policy or assessment,
a readout on each side, and the deviations quantified over. Write the conclusion
about play as equality of the resulting distributions. State the incentive
conclusion in the same paragraph. The table below could replace repeated
descriptions of the players and the two games.

| Input and target | Readout or comparison | Strategic force |
| --- | --- | --- |
| Full source profile and its explicit first-turn clients on the information graph | The joint typed store and public defaults agree at settlement. One source deviator matches a given physical deviator at every event boundary. | Under the Nash hypotheses, compiling a unilateral source replacement supplies the other direction. At the explicit clients, approximate Nash holds exactly when it does at source. |
| Intended approximate Nash profile extended to the full interface, with independent bindings and reveals permitted | Source-prefix play preserves the intended configuration and forfeited payoff law. The deviation inequality uses the utility range. | The graph result assumes disclosure at active reveals. The native result uses effective openings and covers arbitrary physical policies. Each preserves the supplied Nash error. |
| Intended sequential assessment and a timely sequential service | One common one-packet assessment supplies replay beliefs and the joint outcome law. The funded lift extends it to the bounded raw menu and realizes settled payoffs with physical clients. | For every source equilibrium there exists a target equilibrium. At the specified clean boundaries its continuation also implements the intended law. The target clients are selected from this assessment. |

The pinned entry points are `Vegas.Paper.sourceService_deviation_preserves_state_and_defaults`,
`Vegas.Paper.unilateral_readout_range_eq`, `Vegas.Paper.unaudited_physicalClients_iff`,
`Vegas.Paper.intended_concurrent_forfeit`, `Vegas.Paper.intended_concurrent_ledger`,
`Vegas.Paper.intended_onePacket_preservation`, `Vegas.Paper.funded_onePacket_lift`, and
`Vegas.Paper.clients_continuation`. [Exact statements](../Paper.lean)

For ordinary Nash, present the no-audit first-turn result first. Add authentic
settlement as a corollary, and deferring clients as the quantitative variant
with slack twice the deferral probability times the settlement width. For
sequential equilibrium, introduce the two prior/opportunity hypotheses at the
step where the repair and late-choice comparisons use them. Introduce coverage
and the deposit inequality at the lift. The shared-signal theorem then applies
the same construction within each supported component with a common service and
deposit. This order lets the reader see where each cost or observation assumption
enters the proof.

Keep cash, utility, and the readout explicit. Payout instructions compute money.
A failed-reveal forfeit changes the utility used in the source extension and
concurrent Nash comparisons. A fixed exit utility bounds the value after
exclusion in the sequential argument. A count charge settles forbidden traffic.
For a draw-dependent exit, state the funding condition in net utility and the
conclusion in original units.

## Case studies

Use one statement format for the examples. Specify the intended assessment,
the physical service and its information flow, the monetary rule, and the
observable law. Then state which implication the example establishes. All
the theorem identifiers below are in the `Vegas.Paper` namespace of
[Paper.lean](../Paper.lean).

## Common statement

Let `G` be a typed source setup, `a` an intended sequential assessment,
and `L_S(a)` its law on the observable used in the claim. Let `C` be a
specified ledger service, including its public scheduler, observation
rule, deadlines and response menu. Write `L_C(b)` for the law obtained by
running a native assessment `b` and applying the indicated readout and
settlement kernels. The positive statement has the form

```text
For each selected intended SE a and each service admitting the stated
certificate, there exists a native SE b with L_C(b) = L_S(a).
```

Spell out the certificate for each instantiation. The general raw compiler
uses service, timing, information, and traffic-funding conditions and
also provides clean play and physical clients for the supplied strategy.
The count certificate targets excess observed traffic. Its sufficient
funding inequality bounds the base-payoff gain by observation coverage
times delivery coverage times deposit. Use the scheme for raw
non-concurrent preservation and keep the concurrent results at the Nash
scope supported by their pins. See
`Vegas.Paper.intended_raw_sequentialEquilibrium_preserved`, `Vegas.Paper.compile_correct`,
`Vegas.Paper.ledgerClients_ignore_leaked_fields_and_match_strategy`, and
`Vegas.Paper.intended_raw_programPayments_preserved`.

State necessary funding and separation with the same notation.

```text
Necessary funding
For all nonnegative deposits d, if some native SE b satisfies
L_C(b) = L_S(a), then d_i is at least the stated bound.

Separation
For the stated service and funding parameters, every native SE b satisfies
L_C(b) ≠ L_S(a). State separately whether native SE exists.
```

Specify the observable in each statement. Typed terminal configurations
can carry the initial draw and public defaults. Payoff readout includes
settlement, while executable program payments are a separate observable.
An expected utility, a marginal on visible moves, and the joint law of
configuration and settled payoffs each make different claims.

## Two bindings on a periodic ledger

Use one source diagram in which each of two players binds one Boolean
and later publishes it. The source-ordered compiler imposes four rounds.
The Odds–Evens concurrent instance compresses this to two rounds, and the
periodic sequentialized instance has reaction bound three, inclusion
bound two and deadline six. The latter uses empty pending observations.
The funded examples share the evidence observation and delivery rates
of one half, so individual evidence collection has probability one
quarter. With zero exit and ordinary payoffs contained in `[0,U]`,
a stake covering `4U` satisfies the interval funding proof. The
instantiations use stakes 800 for Odds–Evens and 80 for the venue games.
See `Vegas.Paper.oddsEvens_asyncContract`, `Vegas.Paper.oddsEvens_asyncTimely`,
`Vegas.Paper.oddsEvens_dependency_rounds`, `Vegas.Paper.collection_probability`, and
`Vegas.Paper.coordination_source_and_funded_service`.

**Odds–Evens.** On two successful publications, equal bits pay Even 126
and Odd 74, and unequal bits reverse those payments. A sole successful
publisher receives 200. The source benchmark is the fair typed outcome
and payoff law, with each player earning 100 in expectation. The funded audited
raw example has a sequential equilibrium, clean audit and the fair joint
law. Give the zero-deposit raw sequential existence result alongside
the sufficient deposit from the audit certificate. Any certificate in that family
requires observation coverage times delivery coverage times deposit to
be at least 52, even though the zero-deposit equilibrium exists.
Identify the one-packet and physical unaudited results as Nash statements. The concurrent instance
gives a separate concrete Nash and full configuration/payoff result under
its own observation rule and scheduler. See `Vegas.Paper.uniformAssessment_equilibrium`,
`Vegas.Paper.uniformJointDistribution_expected_payoff`, `Vegas.Paper.fair_equilibrium_exists`,
`Vegas.Paper.fair_zero_deposit_raw_equilibrium`, `Vegas.Paper.fair_payoffs_force_funding`,
`Vegas.Paper.unaudited_raw_nash_value`,
`Vegas.Paper.fair_unaudited_onePacket_equilibrium`, `Vegas.Paper.fair_unaudited_physical_nash`,
and `Vegas.Paper.oddsEvens_concurrent_ledger`.

**Coordination.** Evaluate a different utility on the same typed publication
results and retain the source and service. A matched opera gives Alice
16 and Bob 4, a matched other venue reverses these utilities, and a
mismatch gives each 1. A sole successful publisher receives utility 20.
Alice picks opera with probability `5/6` and Bob with probability `1/6`. Use the funded compilation at 80 and the typed-outcome
necessity result `d_A ≥ 50`, for every nonnegative deposit vector
admitting implementation. In the diagnostic disclosure game, ignored
certificates support ordinary Nash. Sequential optimality after certified
opera induces Bob to match. The disclosure charge threshold there is
`25/2`, attained by the silent profile with certificate-following
replies. Under this profile both players earn `7/2`. This charge is a different quantity from the native traffic
deposit. See `Vegas.Paper.coordination_source_and_funded_service`,
`Vegas.Paper.coordination_sender_deposit_floor`, and
`Vegas.Paper.coordination_disclosure_incentives`.

**Rare opera.** Retain Alice's mixture and Bob's coordination payoffs,
let Bob choose opera with probability `t ∈ (0,1)`, and give Alice
utility `20` if Bob publishes opera and `20t` if Bob publishes the
other venue, conditional on successful publication by both. The selected
assessment has full support and Alice's expected payoff is `20t(2−t)`.
At the same certified deposit of 80, any implementation of its typed
law requires `d_A ≥ 80(1−t)^2`. Present this as a family approaching
the certified deposit. By the universal budget theorem, the guarantee
for every certified input and selected assessment holds exactly when
`budget(d) ≥ d` for all `d ≥ 0`. The family quantifier
matters. At every admissible fixed `t` the displayed lower bound is
strictly below 80. See `Vegas.Paper.rareOpera_funding_witness` and
`Vegas.Paper.uniformCompilerBudget_iff`.

**Shared initial bit.** Give both players the same fair bit privately at
initialization. An intended sequential equilibrium exists and the
periodic ledger preserves every selected intended equilibrium with its
exact joint law. The first owner can receive a second turn after silence,
and the ledger is outside the two prior alternatives of the fixed-exit
theorem. The shared-signal result instead conditions on the bit each
player can recover from its own initial observation and recombines the
conditional assessments. See `Vegas.Paper.correlatedBits_intended_equilibrium_exists`,
`Vegas.Paper.correlatedBits_sequentialEquilibrium_preserved`,
`Vegas.Paper.correlatedBits_repeated_turn`, `Vegas.Paper.correlatedBits_outside_prior_condition`,
`Vegas.Paper.sharedSignal_sequentialEquilibrium_preserved`,
`Vegas.Paper.sharedSignal_belief_covered`, and `Vegas.Paper.sharedSignal_continuation`.

## Private-value second-price auction

Let the valuation vector `v` have any joint prior on the bounded type
space, including priors with missing type pairs. The truthful intended
assessment is sequential. Its joint configuration and surplus law is
the pushforward of the prior by
`v ↦ (finalConfig(v, v_A, v_B), surplus(v, v_A, v_B))`.

State two realizations of that same law. A timely single-opportunity
service with finite nature supports a compiled assessment for each prior.
There is also a fixed public roster builder, chosen before the prior,
that realizes the same law for all priors, with a certificate and
assessment for each. For the concrete uniform-prior service, the
physical clients preserve the joint configuration and settled payoff
law and the executable cash law, and their support has no defaults,
failed reveals or audit charges. The valuation-dependent exit version
gives the explicitly audited joint law in the original units at deposit
72. These claims concern sequential truthfulness in the intended and
specified native models. Dominance is a separate question in the
unrestricted value-binding game. Against the same Bob policy, Alice
with value 5 gets 1 from bid 5 and 5 from bid 6. See
`Vegas.Paper.privateValueAuction_intended_equilibrium`,
`Vegas.Paper.privateValueAuction_single_opportunity`,
`Vegas.Paper.privateValueAuction_fixed_builder`,
`Vegas.Paper.privateValueAuction_native_equilibrium`,
`Vegas.Paper.privateValueAuction_valuationExit_equilibrium`,
`Vegas.Paper.commitRevealAuction_truthful_not_dominant`, and
`Vegas.Paper.translated_truthful_not_dominant`.

## Late opening

Use typed readout as the common observable. The source law in every
selected intended sequential assessment publishes Alice's bit and gives
Bob's safe answer. The native service has a protected first-turn
submission and meets the timing contract, but its decision sites include
late actions visible under actual recall. State native equilibrium
existence for each late inclusion probability, reward, forfeit and
deposit, followed by separation at reward 2, forfeit 6, late inclusion
probability `99/100`, and `d_A > 14, d_B > 7`. The reachable late information
causes separation even with timely first-turn service.

The parametric statement fixes reward `R > 0` and forfeit `F > R`
first. It chooses a late inclusion probability `q ∈ (0,1)` before
any deposits or assessments. For every `d_A > R + 2F` and
`d_B > 1 + F`, every native sequential equilibrium misses the source
readout law. The uniform impossibility fixes any `F ≥ 0` and chooses
reward from `{2, 1/2}` and an interior inclusion rate before the same
funding and equilibrium quantifiers. These results use a perfect
count audit for traffic and an opening forfeit in the base payoff.
Keep the opening forfeit separate from the traffic deposit and keep
timeliness separate from the additional hypotheses of the positive
compiler theorem. See `Vegas.Paper.lateLedger_service_contract`,
`Vegas.Paper.lateLedger_equilibrium_exists`, `Vegas.Paper.lateLedger_intended_safe`,
`Vegas.Paper.lateLedger_triple_forfeit_excludes_intended`,
`Vegas.Paper.lateLedger_late_service_defeats_forfeit`, and
`Vegas.Paper.lateLedger_no_uniform_forfeit`.


## Diagnostic separation and observable evidence

In the finite late-turn model, both the intended and target games have
sequential equilibria when deferral pays. Every intended equilibrium
has the intended outcome law and every target equilibrium departs from
it. For fixed `R > 0`, `F > R` and nonnegative drop charge, the
separation holds at sufficiently high inclusion rates below one.
Conversely, fixing the interior inclusion rate first allows a finite
forfeit to restore the intended law at zero drop charge. At the sample
parameters the total-variation gap is at least `267/2000` for the
full outcome law and `3/2000` for the public result law. This finite
diagnostic uses its own equilibrium and outcome types. Its total-variation
constants apply to that model. See `Vegas.Paper.lateLeak_intended_outcome_not_preserved`,
`Vegas.Paper.lateLeak_not_preserved_for_every_margin`,
`Vegas.Paper.lateLeak_exists_preserving_forfeit_without_dropCharge`,
`Vegas.Paper.lateLeak_sample_totalVariation_lower_bound`, and
`Vegas.Paper.lateLeak_sample_result_totalVariation_lower_bound`.

The one-reveal refusal example gives opening optimality against every
randomized refusal policy precisely at forfeits at least one.
The actionable-signal example gives a Nash error of at least 26 for
profiles that realize the fair wager law whenever the rival can force
opposite bits. In the approximate statement a prediction advantage
`a`, Nash error `ε`, total-variation distance `δ` and added
expected fee bounded by `c` obey `52a ≤ ε + 52δ + c`.
See `Vegas.Paper.opening_optimal_iff`, `Vegas.Paper.actionable_signal_no_fair_implementation`,
and `Vegas.Paper.prediction_advantage_bound`.

For a prescribed law whose observation stays in an uncharged set,
a finite sound sanction deters one profitable deviation exactly when
that deviation's observable law puts positive mass outside the set.
With a common deposit, the criterion for a family is that each gain
be at most its own outside mass times the deposit. In a separate
shared-payoff game, a sender who can ensure arrival at an informed
recipient's decision guaranteeing more than the intended expected
payoff rules out sequential implementation of the intended law.
See `Vegas.Paper.sound_sanction_iff`, `Vegas.Paper.uniform_sound_alarm_iff`, and
`Vegas.Paper.disclosure_no_sequential_implementation`.
