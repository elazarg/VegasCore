# Correlated private information

The sequential compiler accepts every law of the initial draw. Private inputs of
different players may be correlated in any way, for any number of players and any
number of opportunities to send
(`Vegas.intended_raw_sequentialEquilibrium_preserved`). This page explains why
correlation is harmless there, where it is not harmless, and what the theorems on
shared signals say.

## Why the compiler needs no condition

Beliefs at first turns are the intended beliefs. Histories in which another player
bound something its client would not are compared with one fixed regular history of
the same information set, whose prior weight does not vanish along the sequence of
trembles (`Vegas.exists_irregularReachBound`).

Late decisions are the delicate case. The compiled client uses one lottery at all
late decisions with the same key: the same packets sent and seen, and the same
value to deliver. The key leaves out the player's other private information, so
players with different private information share this lottery, although they may
predict the others differently.

They still agree on what the lottery is about. Its options differ only in the
probability that the message is included in time. For a fixed option, the expected
payoff is

$$ e + (1-f)(v-e), $$

where $e$ is the payoff after a default, $f$ the probability of failure, and $v$
the expected payoff from the program's continuation. Private information changes
$v$, but $v\ge e$, so it does not change which option is best. The probability $f$
depends only on the packets, and its law is the same at all decisions with one key.

That last claim is where a condition on the prior used to enter. The proof takes two
intended histories, one from each decision, and exchanges *every* hidden value
between them, the player's own and the others'. The first history becomes the second,
so its prior weight does not have to be compared with anything. The packets do not
show hidden values, so they stay as they are. Hence every function of the packets has
one sum over the ledger histories that replay either intended history
(`Vegas.fiber_sum_eq_between`), and the prior weights cancel when the sums are
normalized (`Vegas.baseExpectationAgrees_of_late`).

This uses that commitments hide their values, and that the player prefers finishing
to a default.

## Where correlation matters

The theorem starts from an equilibrium in which every player follows the rules. If
a player withholds on purpose in the equilibrium, correlated private information can
make a law of results disappear once late messages are possible
(`Vegas.LateDrop.exists_result_lost`). There $v\ge e$ fails for some type, so the
types disagree about the best option.
[Adding ledger operations one at a time](gradual-compilation.md) discusses the
example.

In general, players with different beliefs cannot share a decision for free. For any
two conditional laws $p$ and $q$, choose an event $E$ attaining their total variation
distance. Compare the option paying $1_E$ with a constant paying $(p(E)+q(E))/2$. The
advantage under either belief is $TV(p,q)/2$, with opposite choices favored when the
laws differ. A fair lottery minimizes the worst regret, at exactly $TV(p,q)/4$
([exists_binary_reward_pooled_regret](../GameTheoryExtensions/Analysis/SignalRefinement.lean)).
The [pooled decision criterion](../GameTheoryExtensions/Analysis/Protocol/PooledDecision.lean)
covers any finite family of sites and shared options. A lottery over pairs of sites
and legal pure alternatives refutes pooling if every shared option loses too much on
average. This also tests sites with zero probability under initialized play.

A runtime counterexample would still have to realize such options by legal decisions,
meet the other source and runtime hypotheses, and rule out every
[preserving implementation](strategic-implementation.md) of the required kind.

## Shared initial signals

These theorems compile a game one component at a time. Let `Z` be a statistic of the
initial draw that every player can compute from its own initial observation, on
supported draws ([Common initial signal](../Vegas/Game/CommonInitialSignal.lean)).
For every supported value of `Z`, supply the component compiler specification on
the same sequential graph, raw menu, builder, leak rule and horizon, with the
same audit service and deposits.

[SharesInitialSignal.preservesImplementation](../Vegas/Game/SharedSignalImplementation.lean)
yields one assessment of the original bounded raw ledger game for each supplied
intended sequential equilibrium. It is sequentially rational against whole-policy
deviations, has consistent beliefs at every decision, and preserves the intended
joint law of full terminal source configuration and settled payoffs under the
**original** prior. Every supported terminal history has an empty public default set
and zero count-audit charges. The physical clients decoded from this assessment
preserve the joint law from every represented clean source boundary, including
off-path boundaries.
[Continuation from a global boundary](../Vegas/Game/ObservedComponentEquilibrium.lean)

The assessment [retains source strategies and beliefs](../Vegas/Game/ConditionedAssessmentFidelity.lean).
Every intended information site has a global raw counterpart whose posterior
replays to the supplied intended posterior. The
[specification adapter](../Vegas/Game/ConditionedClientSpecification.lean)
restricts a global service and its other certification hypotheses to the
conditional initial laws.

Since the compiler has no condition on the prior, a shared signal is no longer
needed to handle correlated private information.

### How the assessments fit together

1. Restrict the supplied source assessment and its single fully mixed approximating
   sequence to each observed component. Each conditional decision-history fiber
   embeds bijectively in the corresponding original fiber, including at zero-reach
   views. At every initialized history, original reach equals conditional reach
   multiplied by the component's marginal probability. This positive factor cancels
   in Bayes' rule. Every conditional continuation deviation has an original
   counterpart with the same continuation law.
   [Source Bayes transport](../Vegas/Game/ConditionedSourceBayes.lean) ·
   [Source equilibrium restriction](../Vegas/Game/ConditionedSourceRationality.lean)
2. Compile each restricted assessment, then select the component's strategy
   and history beliefs at each raw decision according to the player's actual
   view. All histories at that site belong to the same component. Selecting
   the component approximants at the same sequence index gives one global
   fully mixed Bayes sequence. The raw reach weights scale by the same marginal
   probability as in the source proof. Every unilateral deviation continues
   within that player's observed component under the common settlement rule.
   [Raw history fibers](../Vegas/Game/ConditionedLedgerFiber.lean) ·
   [Raw consistency](../Vegas/Game/ConditionedLedgerConsistency.lean) ·
   [Raw sequential rationality](../Vegas/Game/ConditionedLedgerRationality.lean)
3. Mix the conditional execution laws with their original probabilities. The
   physical state records the original private inputs and public outcome. A
   globally supported terminal state occurs in a supported component, where
   the compiler proves no defaults and zero charges.
   [Joint law](../Vegas/Game/ConditionedClientCompiler.lean) ·
   [Supported paths](../Vegas/Game/ConditionedLedgerPath.lean)

The unsampled root has reach one in both protocols and offers no player decision.
The reach identity and posterior comparison apply after initialization.

### A common private bit

Two players each observe a private copy of the same fair bit, then commit and
reveal fresh choices for Odds–Evens. Their two initial cells are dependent and
there is no public initial input. Conditioning on the common bit gives two
deterministic priors. Each player recovers the bit from its private ledger store
after arbitrary legal traffic. The periodic service uses full pending observation
and the same funded audit for both components.
[Source prior](../Vegas/Examples/CorrelatedInitialBits/Model.lean) ·
[Ledger reader](../Vegas/Examples/CorrelatedInitialBits/Ledger.lean) ·
[Periodic service](../Vegas/Examples/CorrelatedInitialBits/Service.lean)

The example proves existence of an intended sequential equilibrium and realizes
every supplied intended sequential equilibrium on that periodic service with its
exact joint configuration and settled-payoff law.
[Correlated-bit equilibrium](../Vegas/Examples/CorrelatedInitialBits/Equilibrium.lean)
On a legal one-packet history the first owner passes and receives another turn
for the same binding.
[Repeated opportunity](../Vegas/Examples/CorrelatedInitialBits/Retry.lean)
