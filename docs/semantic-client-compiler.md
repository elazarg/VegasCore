# Uniform semantic compilation of equilibrium clients

The [semantic compiler](../Vegas/Game/Client/Compiler.lean) accepts a
source setup, a certified ledger specification, and a supplied abstract
equilibrium. It returns an assessment of the **bounded raw response-menu game**
and ledger clients realizing that assessment. What a client is, and what the
compiler has to choose for it, is explained in [clients with a filling](client-language.md). The SE certificate quantifies
over behavioral deviations within that finite menu. Arbitrary ledger
`app.Policy` deviations that leave the menu are outside this result.

The [implementation theorem](../Vegas/Game/Client/Implementation.lean)
`ClientSpec.preserves` supplies a faithful witness in `LedgerSpec.game` for every
abstract SE. To ask whether one can also implement it with a particular
representation of client rows, use `ClientSpec.implements_with_iff`. The
[implementation guide](strategic-implementation.md) distinguishes the
restrictions on a witness from the hypotheses for compiling one.

The compiler composes source-to-graph compilation, ledger equilibrium completion, raw-menu audit extension and ledger response
decoding. The [ledger realization](../Interaction/Equilibrium/LedgerOnlyAssessment.lean)
supplies the information and continuation bridge for ledger-reading clients.

An [executable finite-table compiler](finite-client-compilation.md) accepts indexed histories, exact coefficients of the program and the ledger, and the fidelity maps. It selects algebraic raw rows with an external solver. The Lean activation reads their cumulative probabilities using fair bits.

## Reading Theorem 5.3 in Lean

Start with the designer's chosen abstract sequential equilibrium. In the
one-packet game, each player can send one permitted packet for an event or
remain silent. Under the source, builder and disqualification assumptions, the selected
equilibrium extends to this game with its typed outcome and payoff law. The
assessment consists of clients of the selected strategies. They and the
clients of the Nash theorem give the same distribution on complete
play from initialization.

The audit enters in the second step. Whenever its detection probability
times the deposit covers the possible gain from forbidden traffic, every
one-packet sequential equilibrium extends to the bounded raw game. The
extension has zero audit charges on its supported histories. After normalizing
alternative packet representations, those histories have the same law as under the
clients of the Nash theorem for the selected equilibrium. At unreached decisions Lean
supplies a sequentially rational continuation and consistent beliefs.

The exact statements are `Vegas.Paper.abstract_onePacket_preservation`,
`Vegas.Paper.funded_onePacket_lift`, and `Vegas.Paper.firstTurn_history_laws`.
[Guarded theorem statements](../Paper.lean).

## Input and output

Complete reactive execution uses `Interaction.ReactiveApplication.ResponseMenu.run`
from initialization and `Interaction.ReactiveApplication.ResponseMenu.runFrom`
from any legal history. The response menu's game form uses that complete
execution law. `Vegas.LedgerSetup.run` and `Vegas.LedgerSetup.gameForm`
also supply the ledger's initial law, builder and round horizon. Callers
provide no evaluator fuel. The execution layer derives its step budget and
proves agreement with the well-founded terminal law for every profile and
legal history. The builder-round horizon remains part of the ledger model;
completion of the game with disqualification still requires a timely builder.

`Vegas.ClientSpec` packages the source and ledger premises:

* source well-formedness;
* finitely many players;
* finite support for the ledger initial law, builder decisions, application
  environment steps and pending-observation kernels;
* a finite response catalogue and candidate capacity;
* the reaction and inclusion bounds on every history, completion and deadline margins;
* a floor for the payoff of a disqualified player and evidence coverage that funds each player's terminal
  raw payoff gain over any terminal one-packet payoff.

`FiniteNature` is the finite-support premise on nature kernels. Finite menus
and the fixed horizon then imply finitely many legal histories of the bounded
game. This does not assert finiteness of the unrestricted ledger history
space.

The catalogue coverage premises are stronger than coverage of the equilibrium
strategy's support. `outputValues : bounds.CoversOutputValues` requires **every
value** of each binding or publication payload type to belong to a `Finset`.
Those value types must therefore be finite. The initial-input premise
`Vegas.Ledger.MessageBounds.CoversInputValues` similarly covers
every value of each initial binding input type. A finitely supported strategy
over an unbounded integer bid type does not satisfy these premises. Terminal
payout values are distinct from binding and publication payload types. A
finite guard on an integer bid does not make its value carrier finite either.

The ledger operates on the source's compiled sequential graph. Its
specification is fixed before selecting the source equilibrium.
`Setup.AbstractSequentialEquilibrium` names the abstract-game hypothesis in
[the source preservation layer](../Vegas/Game/Program/AbstractPreservation.lean).

`Vegas.ClientSpec.compile` returns a `ClientCompilation` with:

* a bounded raw-menu assessment with consistent beliefs;
* sequential equilibrium of the same retained one-packet assessment;
* one common abstract-assessment refinement, covering every abstract decision
  history and retaining its source decision laws and actual replay posteriors;
* whole-continuation sequential rationality against that menu's behavioral
  policies, including off-path decisions;
* no disqualifications or audit charges on its supported paths;
* the exact joint full source configuration, record of disqualifications and settled-payoff law;
* actual settled continuation laws at every represented legal history, with
  source correctness and clean play from represented regular boundaries.

`ClientCompilation.equilibrium` is the full terminal-play sequential-equilibrium
predicate, including the same belief-consistency requirement. The complete
continuation laws take a legal starting history without an additional fuel
bound or sufficiency proof.

## Assessment correspondence

`ClientCompilation.refinement` records one ledger one-packet assessment and
its exact extension to the selected raw assessment. Its
[`OnePacketAssessmentFidelity`](../Vegas/Game/OnePacket/AssessmentFidelity.lean)
certificate says that the ledger strategies are clients of the supplied abstract
strategies. It compares the beliefs at the turns for a source decision
(`Vegas.ProgramTurn`): the player is asked to act, has not yet submitted for the open
event, and its projected view is the source view.

At every turn for a source decision the actual partial replay law of the ledger
posterior equals the supplied abstract posterior on complete source histories. This
includes later activations. Replay failure has
zero posterior mass. Every abstract information site has a ledger realization.
At each such corresponding ledger site, every legal history in its abstract
source information set has a ledger history that replays to it exactly,
including histories of zero probability under the preserved equilibrium.
Every retained ledger site also has a corresponding raw site.

From any legal clean builder boundary decoding to a regular source state,
the ledger continuation has the abstract full configuration law. The
[settled continuation contract](../Vegas/Game/Client/Continuation.lean)
retains the complete normalized terminal history jointly with the actual
settled payoff vector, with zero audit charges, from every matching legal
one-packet/raw history pair. At clean regular source boundaries it retains the
joint full source configuration and ordinary utility vector, with no disqualifications
or failed reveals. The artifact stores this as `ClientCompilation.continuation`,
in addition to the initialized guarantees in `ClientCompilation.outcomeDistribution_eq`
and `ClientCompilation.noCharges`.

The [audit and raw-alias transport](../Vegas/Game/OnePacket/Raw/AssessmentExtension.lean)
retains local strategies and complete normalized-history posteriors at
corresponding sites, and complete continuation histories when the normalized
raw starting history equals its embedded one-packet history. This full history
correspondence is stronger than equality of the decoded source view.
[Ledger fidelity](../Vegas/Game/Client/AssessmentFidelity.lean) states this for
the raw ledger: the compiled strategies are clients
(`Vegas.ClientCompilation.strategy_eq_client`) and keep the decisions and beliefs
(`Vegas.ClientCompilation.keeps_decisions_and_beliefs`).
Every decision of the program has a first turn on the raw ledger. At every turn for
the decision the client's belief is the program's belief, and the client draws
whether to speak now. If so, what it says (`Vegas.spoken`) has the law of the
program's strategy. At a first turn it surely speaks. The same file carries the
clean-boundary joint settled-payoff law through the client decoder, with no
disqualifications, failed reveals or audit charges on supported continuations. No pending-delivery restriction is needed for ordinary clients.

All these properties are proved for the same common limit as the equilibrium
and stored before `ClientSpec.compile` applies `Classical.choice`. Completion
of additional operational sites supplies the remaining ledger behavior.
`ClientCompilation.ledgerEquilibrium` retains the full sequential-equilibrium
certificate of that same one-packet assessment. The auxiliary fully mixed
reference used to prove exact replay coverage witnesses legal history
existence; it does not select a different implementation.

The artifact exposes ledger `clients` and projected
`ClientCompilation.ledgerClients` over the Interaction activation API. The latter
satisfy the exact `IgnoresLeakedFields` projection described below. Each activation law
is supported within a finite response menu. Ledger policy realization does not enlarge the
assessment's deviation domain: its menu is
`Vegas.Ledger.MessageBounds.rawMenu`, built from the configured bounded
submissions and known packets. Backtranslation of arbitrary out-of-menu
Interaction deviations is a separate target.

## Compiler correctness

`Vegas.ClientSpec.compile_correct` is the ordinary-client capstone.
`Vegas.ClientSpec.compile_ledger_correct` additionally combines the
ledger information restriction, bounded-menu SE, strategy agreement at every
legal bounded-menu decision and the initialized outcome law under no pending
delivery.

`ClientCompilation.clients_strategy` proves that restricting decoded
ledger clients recovers the selected behavioral strategy exactly.
`ClientCompilation.clients_stateDistribution` identifies the ledger execution
state law with the assessment's state law. Its `ClientCompilation.clients_outcomeDistribution` composes
that identity with source preservation, retaining the full source configuration and the record of disqualifications jointly with the settled payoff vector.

`ClientCompilation.clients_sequentiallyRational` states the incentive
guarantee directly for ledger policies: at every information set, the
assessment's belief average of the actual ledger continuation payoff cannot
increase under any `app.Policy` satisfying the menu's `Admissible` predicate.
Admissibility requires menu coverage at every legal decision history, including
off-path histories; it imposes no condition on inconsistent activation inputs.
This is the ledger form of the same bounded-menu guarantee, with no extra
premise on the builder, the observations or the prior.

`ClientCompilation.clients_noneDisqualified` and
`ClientCompilation.clients_noCharges` transfer clean-path guarantees
to supported ordinary ledger runs. They require no empty-observation
premise: arbitrary finitely branching pending-observation kernels satisfying the specification
remain allowed.

For valuation plus the setup's executable receipts, the
[monetary capstone](../Vegas/Game/Client/Payouts.lean) applies to **every
supplied `ClientCompilation`**. Its cash law uses the same assessment and the
same audit, not a separately selected completion. The companion
`ClientCompilation.clients_programPayouts_preserved` identifies actual ledger
client receipts jointly with the fixed initial-state, terminal-state and public
readers. In particular, it applies to the exact clients returned by
`spec.compile abstract equilibrium`. Once the artifact is supplied, the cash
proof needs no additional source-equilibrium premise.

For interfaces delivering no pending observations:

* `ClientCompilation.ledgerClients_agree` proves activation-law identity
  at every initialized legal raw history, including arbitrary earlier
  responses. This identity does not extend the SE deviation domain.
* `ClientCompilation.ledgerClients_strategy_at_history` identifies the
  represented strategy at every legal bounded-menu decision, including
  zero-probability decision histories.
* `ClientCompilation.ledgerClients_continuation` identifies complete
  ledger continuation laws from legal bounded-menu histories.
* `ClientCompilation.ledgerClients_sequentiallyRational` compares the
  actual ledger clients against every admissible ledger continuation policy,
  using the same beliefs at on-path and off-path information sets.
* `ClientCompilation.ledgerClients_finish_eq_clients` identifies the
  initialized ledger and ordinary ledger runs. The ledger outcome and
  clean-path lemmas follow from the ordinary-client results.

The generic continuation theorem applies to every bounded-menu behavioral
profile, including unilateral alternatives. It uses the protocol runner,
finite-menu restriction, policy decoder and recorded-response origin theorem.
The compiler instantiates it with a common consistent equilibrium completion;
no game-specific client policy is an input.

## Observable laws and coverage

[Observable closure](../Vegas/Game/Client/Observables.lean) exports
`ClientCompilation.clients_postprocessDistribution` and its ledger counterpart.
Any common stochastic observation of the certified full-configuration/payoff pair
has exactly the abstract law. Deterministic readers are the pure-kernel case;
the observation kernel itself needs no finite-support premise.

`Vegas.ClientSpec.abstract_outcomeDistributions_subset` states the coverage
conclusion as set inclusion: every abstract SE joint law belongs to the clean
bounded-ledger SE laws. Additional ledger equilibria and their outcome laws
are not characterized by this inclusion.

[Funding monotonicity](../Vegas/Game/Client/Funding.lean) is packaged as
`Vegas.ClientSpec.withDeposit`: every pointwise larger deposit produces
another certified specification for the same source, ledger and evidence
collector. It normalizes the declared observation-rate lower bound to be
nonnegative, without adding a hypothesis or changing the actual observations.
Recompilation preserves the abstract law; its off-path completion can change.

[Utility linearity](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/UtilityLinearity.lean)
applies to one fixed assessment and continuation runner: nonnegative playerwise
linear combinations of utilities preserve sequential rationality when that
assessment is rational for each component. The equilibrium theorem retains its
consistency witness. Finite bounded-menu histories supply integrability. This
does not mix different equilibria or assert that compiling different utilities
selects a common completion.

## Necessary funding for the compiler

Fix the game's certified ledger, observable packets, and evidence collector.
Let a compiler choose any nonnegative deposits and any ledger sequential
assessment for each input and selected source equilibrium. Require only the
exact distribution of the source's complete typed outcome. An obstruction
under this requirement also applies when the compiler promises the stronger
joint outcome and settlement guarantee. [Compiler contract and projection](../Vegas/Game/Client/Deposit.lean).

For an individual input, let a player replace its entire ledger policy by
any admissible alternative. Write $G$ for the deviating gross expected payoff
minus the selected source expected payoff, $d$ for that player's deposit, and
$p_1,p_0$ for its audit probabilities under deviation and incumbent play.
Then $G \le (p_1-p_0)d+\varepsilon$ for an $\varepsilon$-Nash implementation.
In particular, a strictly profitable disclosure with no increase in expected
audit probability rules out exact implementation by that profile. The result
allows source utility to depend on the initial draw and uses both audit
probabilities even when equilibrium traffic is charged. For the compiled
clients the incumbent probability is zero, so the deviator’s own expected
audit charge covers its entire gross gain.
[Ledger deviation comparison](../Vegas/Game/Client/DeviationFunding.lean).

For a uniform guarantee, let $B(D)$ cap a player's actual deposit whenever its
input specification certifies a sufficient deposit $D$. Clients, assessments,
and actual deposits may depend on the entire input and the chosen source
equilibrium. Such a budget works **if and only if** $B(D) \ge D$ at every
$D\ge0$. In particular, the optimal uniform fraction is **1**, attained by
the existing compiler. A single discount at a positive price level already
breaks the guarantee. [Exact budget characterization](../VegasExamples/Coordination/CompilerBudget.lean).

For the lower bound, fix $0<t<1$. Alice receives 20 if Bob publishes opera,
and $20t$ if he publishes the other venue, provided she publishes successfully.
Bob retains his original venue preferences. The selected source equilibrium
is fully mixed. Alice's mixture makes Bob indifferent, and Bob chooses opera
with probability $t$, giving Alice $20t(2-t)$ in expectation.
[Games with disqualification and funding certificates](../VegasExamples/Coordination/RareOpera.lean).

After a certified opera disclosure, Alice strictly prefers opening to disqualification
even at the lowest surviving payoff $20t$. Bob observes the certificate and
strictly prefers matching. The deviation therefore earns Alice 20 before the
quarter audit. Root optimality gives $20-d_A/4\le20t(2-t)$, hence
$d_A\ge80(1-t)^2$. The certified deposit is 80 for every $t$. Rescaling the
payoffs by $D/80$ gives the same ratio at any prescribed $D>0$. Taking $t$
arbitrarily small forces $B(D)\ge D$ at that particular price, without a
continuity assumption on $B$. The positive gap used to prove opening holds
for each member of the family.
[Ledger lower bound](../VegasExamples/Coordination/RareOperaDeposit.lean) ·
[Scaling of compiler inputs](../Vegas/Game/Client/Deposit.lean).

## Ledger observation scope

`Interaction.MessageNetwork.LeakRule.DeliversNothing` states that every
player and pending pool receives the empty selected-identifier set with
probability one. The same predicate applies directly to `leaks` and to
`app.observePending`.

`IgnoresLeakedFields` states invariance under clearing the leaked-message field from the
current view and each recorded pre-response view. It retains application views,
receipts, own actions and emitted envelopes. Thus its invariance compares
inputs with those retained fields fixed; it is not independence from every
effect of a private pending delivery.

For example, a fixed forwarding request can name a guessed message identifier.
If that pending message was privately delivered, packet materialization can
attach its authentic certificate. The sender's own emitted envelope then
retains that certificate even after the leaked fields are erased. A later
projected activation can read it from own-output recall. This behavior is checked
in [the pending-observation regression](../VegasTests/PendingObservationPrivacy.lean).

Under `DeliversNothing`, the leaked fields of every actual current and recalled
view are empty. The projection is then the identity at every initialized legal
history, which yields the stated ledger-client ledger realization and
continuation laws. The periodic ledger satisfies this premise. A realization
claim for informative pending delivery requires a separate argument about the
information retained in actions, emitted packets and application observations.

## Semantic construction and executable synthesis

The semantic compiler selects an assessment by classical choice. Its strategies
can assign arbitrary real probabilities, even to two actions. For a fixed
randomness interface, any countable language of clients misses some fully
supported binary law. Lean proves this in
[the rational client module](../Vegas/Game/Client/Rational.lean).

A supplied bounded-menu strategy can instead give an executable function from
the current view and own recall to a finite row of exact rational weights and
legal ledger actions. `RationalMenuPolicy.compile` produces a response sampler.
`compileLedger` first removes pending observations from the current and
remembered views. To invoke either activation, sample a fresh uniform integer
from zero through `bound - 1` and pass it to `sample`. The
[exact sampler](../Vegas/Foundation/RationalSampling.lean) clears denominators
using their least common multiple. Zero-weight entries receive no tickets and
several entries may emit the same action.

`ClientCompilation.clients_eq_of_rational_rows` connects executable rows to
a selected assessment. Its premise identifies the behavioral profile represented
by the rows with the assessment's strategy, including at unreached decisions.
Its conclusions give the exact ordinary and ledger-only policy laws.

A fixed two-player game with disqualification shows why these rows cannot be synthesized for
every selected equilibrium. Give both players zero utility on the existing
two-binding periodic ledger. Each may mix freely at its commitment and open
its bit. Every fully supported Boolean law then occurs as the distribution of
the second published bit at a source sequential equilibrium. Any countable
language of ledger clients, with a fixed interpretation on this one ledger,
misses at least one such selection. [Source and ledger terminal configurations](../VegasExamples/ClientRepresentability.lean).

There is also an explicit, computable example. Each commitment chooses true
with probability $\sqrt{2}-1$. To compare a rational threshold $q$ in the unit
interval with this bias, test $(q+1)^2<2$. Comparing successive fair bits to
the threshold yields the exact source lottery. After $n$ bits the probability
of needing another bit is $2^{-n}$. [Executable fair-bit reader and proof](../Vegas/Foundation/BinarySampling.lean).

On this ledger, nature and the builder make deterministic transitions.
At a finite horizon, composing finite rational activation laws gives rational
probability to every final bit, even when the ticket bound depends on the
entire private recall. Thus **every** certified completion of this explicit
source assessment fails the rational-row representation premise. The conflict
is already present in the initial public observation. [Rational execution](../Interaction/Game/RationalExecution.lean) · [Exact obstruction](../VegasExamples/ClientRepresentability.lean).

Even a deterministic one-ticket source on a rational funded ledger can force
irrational off-path transmission probabilities. Adaptive fair bits realize
the particular four-ticket example's forced send probability. The full audit
interface can impose any interior real probability at the same ledger input.
Every countable client language therefore misses some funded ledger with
that deterministic source. [Exact statements and effective-input scope](rational-client-completion.md).

[The compiler regression](../VegasTests/ClientCompiler.lean) supplies
Odds–Evens ledger, audit and source certificates to the generic compiler for
every supplied abstract equilibrium. It also checks ordinary-client clean
runs and the fair assessment's exact joint outcome law. The
[scenario fixtures](ledger-client-correctness.md#client-decisions-after-irregular-traffic) are operational diagnostics;
their manually prescribed candidate is distinct from the certified strategy.
