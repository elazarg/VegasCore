# Paper model position and research path

This note records which ledger model the paper states, how the paper
defends it, and the research path toward a more operational target. The
paper is maintained separately; references to it below name its sections.

## Model the paper states

The current ledger model is the reference specification, and the service
boundary is the organizing idea: the paper proves what a ledger service has
to provide for source-level equilibrium analysis to carry through
compilation. The [tick ledger](target-ledger-model.md) is a target for
testing whether a deployment provides that service. It already proves where
the reference guarantees fail, but it does not yet have the general
preservation result. The paper therefore keeps its backend until the tick
ledger has a checked preservation theorem on `main`.

The paper describes the leak rule of `main`. On the research branch the
observation rule also reads the clock, all authored traffic and the service
history (`Interaction.MessageNetwork.ObservationContext`), which covers
delivery that depends on packet age; the paper adopts that form once it is
on `main`.

### What the theorems buy

* **Compiler correctness and Nash are the broad results.** The paper proves
  exact typed readout and simulates arbitrary unilateral native deviations
  against the prescribed first-turn clients. The first-turn Nash
  correspondence needs no audit coverage and works with zero deposits. The
  forfeit theorem gives an audit-free Nash route for the relaxed graph.
  "First-turn" describes the compiled clients' behavior; it does not limit a
  player to one opportunity to act. The `2δW` slack of the Nash
  correspondence concerns client deferral and is distinct from any bound on
  ledger failures.
* **Sequential equilibrium is the stronger, more conditional result.** It
  preserves the intended joint distribution of typed configuration and
  realized payoffs, with consistent beliefs and optimal continuations at
  unreached native decisions. It uses fixed exit utility, a funded count
  audit, and either conditional independence or the two-player
  single-opportunity alternative; the shared-signal theorem extends the prior
  coverage. The assessment is chosen noncomputably. The executable compiler
  and the explicit Nash clients are the constructive results.

### How the modeling choices are defended

**Timeliness protects the action the source says a player can take.** A
ready owner gets an opportunity to act, and its qualifying submission is
included before expiry. This is a service assumption over all legal
histories, including deviations, and is stronger than eventual delivery or
short average confirmation times. BitML's computational semantics and the
Bitcoin Backbone analysis separate comparable liveness assumptions from the
protocol logic. The checked late-opening example answers the objection that
late packets usually land: it separates the outcome laws of the protected and
fallible games even at 99% late inclusion.

**The scheduler specifies service; the observation rule specifies
information.** The builder has a full pending-pool view and a fixed,
nonstrategic policy, and players see pending openings through a fixed
observation rule. The theorem therefore confronts pending information
directly. Recipient-specific propagation, strategic routing and rebroadcast
can change who learns what before which decision. The paper states the
refinement obligation: a deployment must bound how far a player's relay or
routing choices can shift what others see or what gets included. Ethereum's
peer protocol exchanges transactions through local pools, announcements and
requests, so this obligation is expected to hold on public gossip and to fail
with private order flow. Jakobsen, Sørensen and Conitzer show that access to
a clock alone can make some perfect-recall information structures
unimplementable exactly.

**An audit prices attributable conduct.** The model separates the traffic
record that defines authentic evidence from the evidence a watcher obtains.
A watcher can miss a packet or lack its context. The sequential theorem
assumes a lower bound on collecting a charge for forbidden traffic and sizes
the deposit against the gain. Deposit-backed Bitcoin protocols and Hawk are
precedents for enforceable penalties around disclosure and abort; they do not
supply the evidence-coverage premise. The precise failure mode is a
disclosure credible to its recipient that leaves no chargeable evidence, a
limit on enforcement even with a perfectly reliable ledger
([observable enforcement](../GameTheoryExtensions/Analysis/ObservableEnforcement.lean)).

**One accepted transaction per event does not establish one decision
opportunity.** A client that can wait, observe and submit later has a second
strategic opportunity even if the contract accepts one bid. The periodic,
independent-prior auction with retries is the baseline; arbitrary correlated
priors are the stronger result for a service that grants one opportunity.
The shared-signal theorem is the intermediate case.

## Research path

The priority is one generic typed backend with a quantitative Nash theorem
and a precise account of which continuations still admit exact sequential
equilibrium. The tick compiler preserves the initialized typed law under its
protected cutoff and bounds readout error under changes to delivery and
publication. The missing piece is a general incentive proof on a backend
where extra observations change, with one compiler serving both a wager and
the bounded auction.

1. **Expose expiry as a source event.** Make "no accepted call by the
   cutoff" contract-observable and price that continuation explicitly. An
   empty record does not distinguish silence, a dropped call and builder
   omission; give these different payoffs only when the deployment supplies
   evidence to distinguish them. This yields exact preservation of a source
   game with timeouts, or approximate preservation of the ideal game. When
   the timeout probability depends on the player's action or information, it
   enters the deviation comparison as well as the honest outcome law.
2. **Compare payoffs at the decisions that matter.** For Nash, certify the
   honest payoff and bound every unilateral target gain; source and target
   may differ in histories, observations and requests. For sequential
   equilibrium, reuse Nash at reached sites under consistent beliefs and
   prove continuation optimality at unreached sites
   ([bounded sequential incentives](../GameTheoryExtensions/Analysis/Protocol/BoundedSequentialIncentives.lean)).
   The [pointwise payoff certificate](../GameTheoryExtensions/Analysis/Protocol/UnilateralPayoffBound.lean)
   fits a protected opening that is optimal whatever extra packet the opener
   has seen. At a binding decision with hidden values the comparison must
   average over the player's posterior; optimality in every hidden state can
   reject a rational strategy. The next generic lemma allows that averaging
   while tracking which posteriors a player can reach after waiting or
   relaying. Post-binding visibility is the positive test and credible
   pre-binding disclosure the negative test.
3. **Build the audit around evidence a contract can verify alone.** A signed
   application intent naming session, event and action, executed at most
   once, lets a relayer retry or bump fees without creating a second move.
   Two conflicting signed intents are directly checkable evidence. A claim
   that a single intent was sent too early needs authenticated ordering
   evidence, since a signature establishes authorship and a readiness check
   establishes eligibility only at execution. Capture uses watchers or an
   authenticated inbox, with the covered submission routes stated; delivery
   lets anyone report within a separate window. An L2 forced-inclusion path
   is a concrete fallback whose deadline must include L1 admission,
   derivation and the finality the contract relies on. A uniform coverage
   bound must also cover the routes a profitable deviator would choose.
4. **Match the solution concept to what the deployment can guarantee.** On
   fallible public gossip, a bound on outcome error and an `ε`-Nash bound are
   the first meaningful results. For sequential equilibrium, report gains
   conditional on rare signals separately: a signal of probability `10^-6`
   can carry a gain of one once seen, so a small root error says little about
   that continuation. For covert communication, a source extension with a
   pre-binding disclosure opportunity is a better stress test than universal
   audit coverage.

The decisive result would run the same typed compiler on two services, one
with protected inclusion and one with local fallible delivery, prove exactly
which observations and failures change the equilibrium conclusion, and check
the same proof interface on a second source program.

## External sources

These are candidates for citation. Each must be checked against the source
before it enters the paper's bibliography.

* BitML, §§5–6: <https://eprint.iacr.org/2018/122.pdf>
* The Bitcoin Backbone protocol: <https://doi.org/10.1007/978-3-662-46803-6_10>
* Ethereum transaction exchange: <https://github.com/ethereum/devp2p/blob/master/caps/eth.md#transaction-exchange>
* Timeability of extensive-form games: <https://arxiv.org/abs/1502.03430>
* Secure multiparty computations on Bitcoin: <https://eprint.iacr.org/2013/784.pdf>
* Hawk: <https://doi.org/10.1109/SP.2016.55>
* Computational extensive-form games: <https://arxiv.org/abs/1506.03030>
* EIP-712: <https://eips.ethereum.org/EIPS/eip-712>
* OP Stack sequencing window: <https://specs.optimism.io/protocol/overview.html>
* Disclosure-proof correlated equilibria (unverified): <https://www.scottsaas.com/research>
* Pseudo-equilibria (unverified): <https://arxiv.org/abs/2506.22089v2>
