# Uniform semantic compilation of equilibrium clients

The [semantic compiler](../Vegas/Game/ClientCompiler.lean) accepts a
source setup, a certified runtime specification, and a supplied intended
equilibrium. It returns an assessment of the **bounded raw response-menu game**
and physical clients realizing that assessment. The SE certificate quantifies
over behavioral deviations within that finite menu. Arbitrary physical
`app.Policy` deviations that leave the menu are outside this result.

The [implementation theorem](../Vegas/Game/ClientImplementation.lean)
`ClientSpec.preserves` supplies a faithful witness in `LedgerSpec.game` for every
intended SE. To ask whether one can also implement it with a particular
representation of client rows, use `ClientSpec.implements_with_iff`. The
[implementation guide](strategic-implementation.md) distinguishes the
restrictions on a witness from the hypotheses for compiling one.

The compiler composes source-to-graph compilation, native equilibrium completion, raw-menu audit extension and physical response
decoding. The [ledger realization](../Interaction/ReactiveLedgerAssessment.lean)
supplies the information and continuation bridge for ledger-reading clients.

An [executable finite-table compiler](finite-client-compilation.md) accepts indexed histories, exact source-law and service coefficients, and the fidelity maps. It selects algebraic raw rows with an external solver. The Lean callback reads their cumulative probabilities using fair bits.

## Reading Theorem 5.3 in Lean

Start with the designer's chosen intended sequential equilibrium. In the
one-packet game, each player can send one permitted packet for an event or
remain silent. Under the source, service and exit assumptions, the selected
equilibrium extends to this game with its typed outcome and payoff law. The
first-turn clients and this assessment give the same distribution on complete
play from initialization.

The audit enters in the second step. Whenever its detection probability
times the deposit covers the possible gain from forbidden traffic, every
one-packet sequential equilibrium extends to the bounded raw game. The
extension has zero audit charges on its supported histories. After normalizing
alternative packet representations, those histories have the same law as the
first-turn clients for the selected equilibrium. At unreached decisions Lean
supplies a sequentially rational continuation and consistent beliefs.

The exact statements are `Vegas.Paper.intended_onePacket_preservation`,
`Vegas.Paper.funded_onePacket_lift`, and `Vegas.Paper.firstTurn_history_laws`.
[Guarded theorem statements](../Paper.lean).

## Input and output

Complete reactive execution uses `Interaction.ReactiveApplication.ResponseMenu.run`
from initialization and `Interaction.ReactiveApplication.ResponseMenu.runFrom`
from any legal history. The response menu's game form uses that complete
execution law. `Vegas.AsyncServiceSpec.run` and `Vegas.AsyncServiceSpec.gameForm`
also supply the service's initial law, scheduler and round horizon. Callers
provide no evaluator fuel. The execution layer derives its step budget and
proves agreement with the well-founded terminal law for every profile and
legal history. The scheduler-round horizon remains part of the runtime model;
completion of the source game still requires the stated service contract.

`Vegas.ClientSpec` packages the source and runtime premises:

* source well-formedness;
* finitely many players;
* finite support for the physical initial law, scheduler decisions, application
  environment steps and pending-observation kernels;
* a finite response catalogue and candidate capacity;
* all-history opportunity, protected inclusion, completion and deadline margins;
* an exclusion floor and evidence coverage that funds each player's terminal
  raw payoff gain over any terminal one-packet payoff.

`FiniteNature` is the finite-support premise on nature kernels. Finite menus
and the fixed horizon then imply finitely many legal histories of the bounded
game. This does not assert finiteness of the unrestricted physical history
space.

The catalogue coverage premises are stronger than coverage of the equilibrium
strategy's support. `outputValues : bounds.CoversOutputValues` requires **every
value** of each binding or publication payload type to belong to a `Finset`.
Those value types must therefore be finite. The initial-input premise
`Vegas.EventGraphRuntime.MessageBounds.CoversInputValues` similarly covers
every value of each initial binding input type. A finitely supported strategy
over an unbounded integer bid type does not satisfy these premises. Terminal
payment values are distinct from binding and publication payload types. A
finite guard on an integer bid does not make its value carrier finite either.

The runtime operates on the source's compiled sequential graph. Its
specification is fixed before selecting the source equilibrium.
`Setup.IntendedSequentialEquilibrium` names the intended-game hypothesis in
[the source preservation layer](../Vegas/Game/IntendedPreservation.lean).

`Vegas.ClientSpec.compile` returns a `ClientCompilation` with:

* a bounded raw-menu assessment with consistent beliefs;
* sequential equilibrium of the same retained one-packet assessment;
* one common intended-assessment refinement, covering every intended decision
  history and retaining its source decision laws and actual replay posteriors;
* whole-continuation sequential rationality against that menu's behavioral
  policies, including off-path decisions;
* no public defaults or audit charges on its supported paths;
* the exact joint full source-configuration/default-history and settled-payoff law;
* actual settled continuation laws at every represented legal history, with
  source correctness and clean play from represented intended boundaries.

`ClientCompilation.equilibrium` is the full terminal-play sequential-equilibrium
predicate, including the same belief-consistency requirement. The complete
continuation laws take a legal starting history without an additional fuel
bound or sufficiency proof.

## Assessment correspondence

`ClientCompilation.refinement` records one native one-packet assessment and
its exact extension to the selected raw assessment. Its
[`OnePacketAssessmentFidelity`](../Vegas/Game/OnePacket/AssessmentFidelity.lean)
certificate identifies genuine first source decisions: the intended source
view is displayed, the site is forced, and its pending event has no earlier
activation. In a well-formed setup, the projected intended view entails no
public default and no own source debt; callers supply neither as a premise.
At every such site the native choice law equals the canonical realization
`honestChoice` of the supplied intended strategy. This is pointwise agreement,
including at sites of zero equilibrium probability. At a later activation the
player may keep silent again. If it speaks, it follows the same law.

At forced sites with a pending event of the player whose projection is an
intended decision, the actual partial replay law of the native posterior equals
the supplied intended posterior on complete source histories. This includes later
activations, as long as the player has not submitted for the event. Replay failure has
zero posterior mass. Every intended information site has a native realization.
At each such corresponding native site, every legal history in its intended
source information set has a native history that replays to it exactly,
including histories of zero probability under the preserved equilibrium.
Every retained native site also has a corresponding raw site.

From any legal clean scheduler boundary decoding to an intended source state,
the native continuation has the intended full configuration law. The
[settled continuation contract](../Vegas/Game/ClientContinuation.lean)
retains the complete normalized terminal history jointly with the actual
settled payoff vector, with zero audit charges, from every matching legal
one-packet/raw history pair. At clean intended source boundaries it retains the
joint full source configuration and ordinary utility vector, with no defaults
or failed reveals. The artifact stores this as `ClientCompilation.continuation`,
in addition to the initialized guarantees in `ClientCompilation.outcomeDistribution_eq`
and `ClientCompilation.noCharges`.

The [audit and raw-alias transport](../Vegas/Game/OnePacket/Raw/AssessmentExtension.lean)
retains local strategies and complete normalized-history posteriors at
corresponding sites, and complete continuation histories when the normalized
raw starting history equals its embedded one-packet history. This full history
correspondence is stronger than equality of the decoded source view.
[Physical fidelity](../Vegas/Game/ClientAssessmentFidelity.lean) states this for
the clients themselves (`Vegas.ClientCompilation.clients_keep_decisions_and_beliefs`).
Every decision of the program has a first turn on the raw ledger. At every turn for
the decision the client's belief is the program's belief, and the client draws
whether to speak now. If so, what it says (`Vegas.spoken`) has the law of the
program's strategy. At a first turn it surely speaks. The same file carries the
clean-boundary joint settled-payoff law through the client decoder, with no
defaults, failed reveals or audit charges on supported continuations. No pending-delivery restriction is needed for ordinary clients.

All these properties are proved for the same common limit as the equilibrium
and stored before `ClientSpec.compile` applies `Classical.choice`. Completion
of additional operational sites supplies the remaining native behavior.
`ClientCompilation.nativeEquilibrium` retains the full sequential-equilibrium
certificate of that same one-packet assessment. The auxiliary fully mixed
reference used to prove exact replay coverage witnesses legal history
existence; it does not select a different implementation.

The artifact exposes physical `clients` and projected
`ClientCompilation.ledgerClients` over the Interaction callback API. The latter
satisfy the exact `IgnoresLeakedFields` projection described below. Each callback law
is supported within a finite response menu. Physical policy realization does not enlarge the
assessment's deviation domain: its menu is
`Vegas.EventGraphRuntime.MessageBounds.rawMenu`, built from the configured bounded
submissions and known packets. Backtranslation of arbitrary out-of-menu
Interaction deviations is a separate target.

## Compiler correctness

`Vegas.ClientSpec.compile_correct` is the ordinary-client capstone.
`Vegas.ClientSpec.compile_ledger_correct` additionally combines the
ledger information restriction, bounded-menu SE, strategy agreement at every
legal bounded-menu decision and the initialized outcome law under no pending
delivery.

`ClientCompilation.clients_strategy` proves that restricting decoded
physical clients recovers the selected behavioral strategy exactly.
`ClientCompilation.clients_stateDistribution` identifies the physical execution
state law with the assessment's state law. Its `ClientCompilation.clients_outcomeDistribution` composes
that identity with source preservation, retaining the full source configuration and default history jointly with the settled payoff vector.

`ClientCompilation.clients_sequentiallyRational` states the incentive
guarantee directly for physical policies: at every information set, the
assessment's belief average of the actual physical continuation payoff cannot
increase under any `app.Policy` satisfying the menu's `Admissible` predicate.
Admissibility requires menu coverage at every legal decision history, including
off-path histories; it imposes no condition on inconsistent callback inputs.
This is the physical form of the same bounded-menu guarantee, with no extra
service, observation or prior premise.

`ClientCompilation.clients_noDefaults` and
`ClientCompilation.clients_noCharges` transfer clean-path guarantees
to supported ordinary physical runs. They require no empty-observation
premise: arbitrary finitely branching pending-observation kernels satisfying the specification
remain allowed.

For valuation plus the setup's executable receipts, the
[monetary capstone](../Vegas/Game/PaymentPreservation.lean) applies to **every
supplied `ClientCompilation`**. Its cash law uses the same assessment and the
same audit, not a separately selected completion. The companion
`ClientCompilation.clients_programPayments_preserved` identifies actual physical
client receipts jointly with the fixed initial-state, terminal-state and public
readers. In particular, it applies to the exact clients returned by
`spec.compile intended equilibrium`. Once the artifact is supplied, the cash
proof needs no additional source-equilibrium premise.

For interfaces delivering no pending observations:

* `ClientCompilation.ledgerClients_agree` proves callback-law identity
  at every initialized legal raw history, including arbitrary earlier
  responses. This identity does not extend the SE deviation domain.
* `ClientCompilation.ledgerClients_strategy_at_history` identifies the
  represented strategy at every legal bounded-menu decision, including
  zero-probability decision histories.
* `ClientCompilation.ledgerClients_continuation` identifies complete
  physical continuation laws from legal bounded-menu histories.
* `ClientCompilation.ledgerClients_sequentiallyRational` compares the
  actual ledger clients against every admissible physical continuation policy,
  using the same beliefs at on-path and off-path information sets.
* `ClientCompilation.ledgerClients_finish_eq_clients` identifies the
  initialized ledger and ordinary physical runs. The ledger outcome and
  clean-path lemmas follow from the ordinary-client results.

The generic continuation theorem applies to every bounded-menu behavioral
profile, including unilateral alternatives. It uses the protocol runner,
finite-menu restriction, policy decoder and recorded-response origin theorem.
The compiler instantiates it with a common consistent equilibrium completion;
no game-specific client policy is an input.

## Observable laws and coverage

[Observable closure](../Vegas/Game/ClientObservables.lean) exports
`ClientCompilation.clients_postprocessDistribution` and its ledger counterpart.
Any common stochastic observation of the certified full-configuration/payoff pair
has exactly the intended law. Deterministic readers are the pure-kernel case;
the observation kernel itself needs no finite-support premise.

`Vegas.ClientSpec.intended_outcomeDistributions_subset` states the coverage
conclusion as set inclusion: every intended SE joint law belongs to the clean
bounded-runtime SE laws. Additional runtime equilibria and their outcome laws
are not characterized by this inclusion.

[Funding monotonicity](../Vegas/Game/ClientFunding.lean) is packaged as
`Vegas.ClientSpec.withDeposit`: every pointwise larger deposit produces
another certified specification for the same source, runtime and evidence
service. It normalizes the declared observation-rate lower bound to be
nonnegative, without adding a hypothesis or changing the actual observations.
Recompilation preserves the intended law; its off-path completion can change.

[Utility linearity](../GameTheoryExtensions/Analysis/Protocol/UtilityLinearity.lean)
applies to one fixed assessment and continuation runner: nonnegative playerwise
linear combinations of utilities preserve sequential rationality when that
assessment is rational for each component. The equilibrium theorem retains its
consistency witness. Finite bounded-menu histories supply integrability. This
does not mix different equilibria or assert that compiling different utilities
selects a common completion.

## Necessary funding for the compiler

Fix the game's certified runtime, observable packets, and evidence service.
Let a compiler choose any nonnegative deposits and any native sequential
assessment for each input and selected source equilibrium. Require only the
exact distribution of the source's complete typed outcome. An obstruction
under this requirement also applies when the compiler promises the stronger
joint outcome and settlement guarantee. [Compiler contract and projection](../Vegas/Game/CompilerDeposit.lean).

For an individual input, let a player replace its entire physical policy by
any admissible alternative. Write $G$ for the deviating gross expected payoff
minus the selected source expected payoff, $d$ for that player's deposit, and
$p_1,p_0$ for its audit probabilities under deviation and incumbent play.
Then $G \le (p_1-p_0)d+\varepsilon$ for an $\varepsilon$-Nash implementation.
In particular, a strictly profitable disclosure with no increase in expected
audit probability rules out exact implementation by that profile. The result
allows source utility to depend on the initial draw and uses both audit
probabilities even when equilibrium traffic is charged. For the compiled
clients the incumbent probability is zero, so the deviator’s own expected
audit payment covers its entire gross gain.
[Native deviation comparison](../Vegas/Game/CompilerDeviationFunding.lean).

For a uniform guarantee, let $B(D)$ cap a player's actual deposit whenever its
input specification certifies a sufficient deposit $D$. Clients, assessments,
and actual deposits may depend on the entire input and the chosen source
equilibrium. Such a budget works **if and only if** $B(D) \ge D$ at every
$D\ge0$. In particular, the optimal uniform fraction is **1**, attained by
the existing compiler. A single discount at a positive price level already
breaks the guarantee. [Exact budget characterization](../Vegas/Examples/Coordination/CompilerBudget.lean).

For the lower bound, fix $0<t<1$. Alice receives 20 if Bob publishes opera,
and $20t$ if he publishes the other venue, provided she publishes successfully.
Bob retains his original venue preferences. The selected source equilibrium
is fully mixed. Alice's mixture makes Bob indifferent, and Bob chooses opera
with probability $t$, giving Alice $20t(2-t)$ in expectation.
[Source games and funding certificates](../Vegas/Examples/Coordination/RareOpera.lean).

After a certified opera disclosure, Alice strictly prefers opening to default
even at the lowest surviving payoff $20t$. Bob observes the certificate and
strictly prefers matching. The deviation therefore earns Alice 20 before the
quarter audit. Root optimality gives $20-d_A/4\le20t(2-t)$, hence
$d_A\ge80(1-t)^2$. The certified deposit is 80 for every $t$. Rescaling the
payoffs by $D/80$ gives the same ratio at any prescribed $D>0$. Taking $t$
arbitrarily small forces $B(D)\ge D$ at that particular price, without a
continuity assumption on $B$. The positive gap used to prove opening holds
for each member of the family.
[Native lower bound](../Vegas/Examples/Coordination/RareOperaDeposit.lean) ·
[Scaling of compiler inputs](../Vegas/Game/CompilerDeposit.lean).

## Ledger observation scope

`Interaction.MessageNetwork.ObservationRule.DeliversNothing` states that every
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
projected callback can read it from own-output recall. This behavior is checked
in [the pending-observation regression](../VegasTests/PendingObservationPrivacy.lean).

Under `DeliversNothing`, the leaked fields of every actual current and recalled
view are empty. The projection is then the identity at every initialized legal
history, which yields the stated ledger-client physical realization and
continuation laws. The periodic service satisfies this premise. A realization
claim for informative pending delivery requires a separate argument about the
information retained in actions, emitted packets and application observations.

## Semantic construction and executable synthesis

The semantic compiler selects an assessment by classical choice. Its strategies
can assign arbitrary real probabilities, even to two actions. For a fixed
randomness interface, any countable language of clients misses some fully
supported binary law. Lean proves this in
[the rational client module](../Vegas/Game/RationalClient.lean).

A supplied bounded-menu strategy can instead give an executable function from
the current view and own recall to a finite row of exact rational weights and
legal native actions. `RationalMenuPolicy.compile` produces a response sampler.
`compileLedger` first removes pending observations from the current and
remembered views. To invoke either callback, sample a fresh uniform integer
from zero through `bound - 1` and pass it to `sample`. The
[exact sampler](../Vegas/Foundation/RationalSampling.lean) clears denominators
using their least common multiple. Zero-weight entries receive no tickets and
several entries may emit the same action.

`ClientCompilation.clients_eq_of_rational_rows` connects executable rows to
a selected assessment. Its premise identifies the behavioral profile represented
by the rows with the assessment's strategy, including at unreached decisions.
Its conclusions give the exact ordinary and ledger-only policy laws.

A fixed two-player source game shows why these rows cannot be synthesized for
every selected equilibrium. Give both players zero utility on the existing
two-binding periodic service. Each may mix freely at its commitment and open
its bit. Every fully supported Boolean law then occurs as the distribution of
the second published bit at a source sequential equilibrium. Any countable
language of physical clients, with a fixed interpretation on this one ledger,
misses at least one such selection. [Source and ledger readouts](../Vegas/Examples/ClientRepresentability.lean).

There is also an explicit, computable example. Each commitment chooses true
with probability $\sqrt{2}-1$. To compare a rational threshold $q$ in the unit
interval with this bias, test $(q+1)^2<2$. Comparing successive fair bits to
the threshold yields the exact source lottery. After $n$ bits the probability
of needing another bit is $2^{-n}$. [Executable fair-bit reader and proof](../Vegas/Foundation/BinarySampling.lean).

On this ledger, nature and the scheduler make deterministic transitions.
At a finite horizon, composing finite rational callback laws gives rational
probability to every final bit, even when the ticket bound depends on the
entire private recall. Thus **every** certified completion of this explicit
source assessment fails the rational-row representation premise. The conflict
is already present in the initialized public readout. [Rational execution](../Interaction/ReactiveRationalExecution.lean) · [Exact obstruction](../Vegas/Examples/ClientRepresentability.lean).

Even a deterministic one-ticket source on a rational funded service can force
irrational off-path transmission probabilities. Adaptive fair bits realize
the particular four-ticket example's forced send probability. The full audit
interface can impose any interior real probability at the same native input.
Every countable client language therefore misses some funded service with
that deterministic source. [Exact statements and effective-input scope](rational-client-completion.md).

[The compiler regression](../VegasTests/ClientCompiler.lean) supplies
Odds–Evens service, audit and source certificates to the generic compiler for
every supplied intended equilibrium. It also checks ordinary-client clean
runs and the fair assessment's exact joint outcome law. The
[scenario fixtures](sequential-client-scenarios.md) are operational diagnostics;
their manually prescribed candidate is distinct from the certified strategy.
