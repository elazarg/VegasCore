# Target ledger model

This is the specification for the ledger model the paper should state. Each
service assumption is one property that a deployment can check separately.
The compiler correctness and preservation theorems use exactly these
assumptions.

## Parties and state

| Part | Strategic | Sees | Acts |
| --- | --- | --- | --- |
| Players | yes | The published chain, own private state and recall, envelopes delivered to it | At every tick: send a fresh envelope, relay a held envelope, or wait |
| Transport | no, a fixed law | Everything it needs | Delivers each emitted envelope to each party (player, builder, watcher) at some tick, or never |
| Builders | no, fixed policies in a stated class | Own inbox and the chain | At each slot, propose a block from its inbox |
| Contract | no | Published calls | Checks readiness credentials, deadlines and typing; issues receipts; executes payouts |
| Watchers | any party | Own inbox, and the admission archive after close | Submit count reports before the settlement deadline |

The global state is used only by the transition kernel and by proofs. Every
policy reads only its own view and recall.

Time is a public slot clock. The chain publishes one block per slot. Every
player has a decision opportunity at every tick; no other party grants or
withholds opportunities. An event becomes ready when the block completing its
predecessors is published, and its deadline is an absolute slot.

An envelope carries its author, a sender serial, its send tick and opaque
content of fixed size. Admission issues a receipt binding each
`(game, sender, serial)` to one envelope digest, so serials are unique. A
relayed copy keeps all four fields and the receipt.

## Service assumptions

* **A1. Content-blind transport.** The delivery law may depend on author,
  serial, send tick, route and transport history, never on content. This is
  the network counterpart of ideal cryptography. The
  [ordered route type](../VegasExperiments/OrderedLedgerRuntime.lean)
  enforces it by construction.
* **A2. Relays leave delivery unchanged.** A player's relay does not change
  any party's delivery law. Public gossip satisfies this; private order flow
  to a builder does not.
* **A3. Protected arrival.** An owner's sole well-formed envelope for a ready
  event, sent by the latest permitted tick, reaches some builder by a usable
  cutoff with probability at least `1 - δ_arr`.
* **A4. Selection and publication.** A builder holding a qualifying envelope
  at a cutoff includes it, and the block is published before the deadline,
  with probability at least `1 - δ_sel`. Other authors and relayed copies
  cannot consume the reserved slot.
* **A5. Visible implies includable.** If a rival receives an opening before
  the rival's next payoff-relevant choice, the opening is included before its
  deadline with probability at least `1 - δ_vis`. Arrival at the builder may
  follow the rival's receipt.
* **A6. Audit coverage.** With probability at least `p_i`, a usable witness
  for a forbidden envelope of player `i` (the envelope and the sender's lower
  serials) reaches some watcher, and the resulting report is included before
  settlement. Eventual delivery alone gives no such bound.

No further service property is assumed. In particular the builder has no
access to the whole pending pool, player delivery is not restricted to a
function of the pending pool, and no player is limited to a single
opportunity.

## Theorems

1. **Exact preservation.** If `δ_arr = δ_sel = δ_vis = 0` and each deposit
   satisfies `p_i d_i` at least the largest gain in base payoff from extra
   traffic, every intended sequential equilibrium is realized by a
   sequential equilibrium of the ledger game that is also Nash, with the
   intended joint law of typed outcome and settled cash.
2. **Approximate preservation.** With `δ = δ_arr + δ_sel + δ_vis > 0`, the
   compiled clients form an `ε`-equilibrium with `ε` bounded by a constant
   times `δ` times the payoff range, and the outcome law is within total
   variation `O(δ)` of the intended law. The form of the constant is open.
3. **Necessity.** Each assumption has a checked obstruction:
   * without A3 or A4, a law requiring publication is impossible when every
     legal client has a supported run missing all usable cutoffs
     ([deadline obstruction](../VegasExperiments/OrderedLedgerImplementation.lean));
   * without A5, the late-opening mechanism separates every sequential
     equilibrium from the intended law
     ([late-opening separation](../Vegas/Examples/LateLeak/ObservableOutcomeSeparation.lean));
   * without A1, delivery can carry a bound value to the rival before it
     binds; an arrival signal of that kind rules out Nash error below 26 in
     the fair wager
     ([actionable arrival](../VegasExperiments/ArrivalIncentives.lean));
   * without A6, no sound sanction deters a profitable deviation whose
     watcher view stays in the uncharged set
     ([observable enforcement](../GameTheoryExtensions/Analysis/ObservableEnforcement.lean)).

Every player acts at every tick, so the single-opportunity branch of the
prior condition is unavailable. Correlated private priors need the
shared-signal condition. A single-opportunity result requires a contract rule
that admits only one information-dependent response per event, for example a
readiness window of one slot.

## Proof route

* Theorem 1 extends the [ordered ledger compiler](../VegasExperiments/OrderedLedgerCompiler.lean),
  which proves step agreement between local delivery with local builders and
  the reference service. The remaining work replaces calendar callbacks by
  tick-driven opportunities for every player and derives A3 to A5 from the
  reserved-lane transport instead of building them into the driver.
* Theorem 2 needs whole-deviation gain bounds and coupled continuations
  ([expected gain coverage](../GameTheoryExtensions/Analysis/UtilityComparison.lean),
  [coupled continuations](../GameTheoryExtensions/Analysis/Protocol/CoupledContinuations.lean)).
  Whether these give a bound linear in `δ`, and how rare-signal sites affect
  the sequential part, is unchecked.
* Theorem 3 is checked piece by piece; each piece must be restated against
  the assumption it witnesses.

The paper should adopt this model once Theorem 1 holds on `main`. Theorem 2
can remain future work in the paper.
