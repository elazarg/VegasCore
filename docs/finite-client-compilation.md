# Executing finite client compilation

The finite compiler takes indexed legal histories, decision rows, exact chance and payoff coefficients, and the source-to-ledger maps. It returns cumulative probabilities for every raw decision row. The output consists of rationals and integer polynomials with rational isolating intervals. At ledger an activation needs its row index, the corresponding action enumeration and fresh fair bits.

## Running the example

The synthesis command uses Python 3, SymPy and the QEPCAD B executable. On Ubuntu the distribution packages are `python3-sympy` and `qepcad`. The tests that need them are skipped where they are missing, unless `VEGAS_REQUIRE_SOLVER` is set. From the repository root run

```sh
python3 -m scripts.finite_clients scripts/finite_clients/examples/retained-row.json
```

The result is `[["2/3"]]`. The prescribed source law gives its first action probability one third. The raw menu reverses the two action labels, so the first raw action has probability two thirds. The fixture checks the projected belief, boundary terminal configuration, both inclusion maps, and the initialized settlement. The default output order is the enumeration of raw decision sites. An optional `clients` list of pairs of game and row indices selects a projection of the same joint feasible set. [Example input](../scripts/finite_clients/examples/retained-row.json)

Pass the result text to `Tools.FiniteClientRows.load`. The executable Lean function `Tools.FiniteClientRows.read` takes the loaded rows, a site index and a list of fair bits. It returns an action index or an unresolved answer. The typed lookup checks table dimensions, finds a site from the observed information, and returns an actual legal menu choice. Outside the enumerated sites it uses the supplied legal fallback. Extending a resolved ticket preserves the selected action. A Python caller can pass an iterator of independent fair bits to the reference reader. Both readers require only exact rational arithmetic. [Lean loader](../Tools/FiniteClientRows.lean) · [Python reader](../scripts/finite_clients/cuts.py)

## Input contract

All indices start at zero. An integer or a rational string such as `"2/3"` denotes an exact coefficient. An algebraic coefficient has `coefficients` in increasing degree order and rational `lower` and `upper` endpoints. The synthesis tool checks opposite endpoint signs and counts the roots in that interval. The common `constants` array names these coefficients.

The Lean game exporter accepts explicit `FinEnum` instances for players, histories, sites, choices and belief fibers. It computes reach and continuation products from actual legal traces. It uses a terminal test, a chance-coefficient index per transition and a payoff-coefficient index per player and history. Use the certified global horizon for the equilibrium games. [Exporter and observation-map encoders](../Tools/FiniteClientTables.lean)

| Field of each game | Meaning |
| --- | --- |
| `rows` | Owner, number of legal choices, and the list of **all** histories observed at each genuine decision site, in belief-coordinate order. |
| `reach` | One product per history. A factor `["c",k]` is a chance constant and `["a",r,j]` is choice `j` at row `r`. An empty product equals one. |
| `runs` | For each starting history, pairs of endpoint and continuation product. An omitted endpoint has probability zero, and the products of a row must sum to one whatever the actions are. Products start at the given history even when its root reach is zero. |
| `payoffs` | One history-indexed array for each player. An entry can reference a constant by `["c",k]`. |
| `equilibrium` | Require consistency and sequential rationality. The one-packet and raw games require both. The effective game supplies the intermediate extension witness. |

The `fidelity` object names the three games by index. Its remaining entries are finite operational data for the supplied source assessment and ledger.

| Field | Data |
| --- | --- |
| `prescribed` | For every applicable source decision, a ledger row and its complete prescribed action masses. |
| `replay` | For every required posterior comparison, a ledger row, the replay label of each history in its fiber, and the prescribed source mass at each label. The label for failed replay must be retained whenever it occurs. |
| `boundaries` | For each required clean boundary, its starting history, the terminal configuration label of every endpoint, and the source continuation masses. |
| `inclusion` | For every one-packet row, its effective row, the action inclusion, and the posterior-history inclusion. |
| `normalization` | For every raw row, its effective row, the canonical choice map from effective to raw, and the history map from raw to effective. History indices in these two maps are local to the named site's fiber. |
| `root` | Initial raw history, forbidden endpoints carrying a disqualification or a possible charge, joint terminal configuration and base-payoff label of each endpoint, and the corresponding prescribed outcome masses. |

The source comparisons and forbidden endpoints must be exhaustive for the specification. Two archived modules prove that finitely many equations between real numbers suffice, given that the source sites are covered and can be replayed, and build a client compilation from a solution. A concrete ledger supplies executable enumerations, source-law coefficients, the static decision and observation maps, and the correspondence between ledger views and row indices. Proofs that the semantic carriers are finite alone do not supply those programs. For the whole raw behavioral policy, its value at other observations comes from canonical normalization of the effective strategy with a chosen legal fallback. [FiniteFidelity and FiniteCompilation](archives.md#results-that-nothing-used)

## Verification boundary

The finite equilibrium theorem is an equivalence for bounded information models with finite histories and decision coordinates and antichain decision fibers. It compares all unilateral behavioral continuations. One completely mixed perturbation must approximate all beliefs simultaneously, including beliefs at sites with zero equilibrium reach. Cross-multiplying a trial posterior uses the positive **perturbed** information mass. Prescribed continuation laws use products along the suffix from the given history, so their evaluation also works at zero reach. [Equilibrium characterization](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/Equilibrium.lean) · [Off-path consistency](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/Consistency.lean)

There is a second characterization for a **specified assessment**.
[Monomial consistency](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/MonomialConsistency.lean)
is equivalent to simultaneous consistency of all action and belief rows
for a representation of reach by products of chance and action factors.
One set of natural orders and positive real weights is shared across every
occurrence of an action. With decision recall, bounded play and a faithful
chance table, [pure one-shot scores](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/MonomialEquilibrium.lean)
complete the equilibrium test. The [off-path example](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/MonomialEquilibriumTest.lean)
has two consistent assessments that agree on initialized play. One fails the
score test at the unreached decision.

`sequentialEquilibrium_iff_boundedCertificate` gives finite ranges for every
order and every site minimum. Let `r` count action and belief coordinates,
`c` count action and site coordinates, and `L` be the longest history factor
list, increased to one if necessary. An inclusive [bound](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Math/BoundedOrders.lean)
is `(c+r)! · ((r+1)(L+2)²)^(c+r)`. The reduction preserves the weights,
including rational weights when available. The bound can be very large.
It gives finitely many choices of exponents, with a real feasibility question
remaining for each choice. The rational producer below checks a selected
order pattern. It does not enumerate that range or decide real feasibility.

For finite extensive games, [Dilmé, Proposition 4.2](https://link.springer.com/article/10.1007/s00182-023-00874-z)
characterizes consistency by integer powers. [Reny, Remark 2.5 and appendix](https://link.springer.com/article/10.1007/s00182-026-00997-z)
gives a finite bound and a proof using Farkas' lemma. The protocol formulation
here uses a variable for each site minimum in addition to the action orders.
The same orders and leading weights can then be checked against every history
in each supplied row. For a symbolic computation of equilibria by polynomial
constraints and cylindrical algebraic decomposition, see
[Graf, Engesser and Nebel](https://arxiv.org/pdf/2402.04452).

The Python front end writes the ordered-field conditions and invokes cylindrical algebraic decomposition. For each cumulative coordinate it projects the joint feasible set onto that coordinate, reads an exact sample and fixes that sample before projecting the next coordinate. It checks feasibility once more with every returned cut fixed. It reports infeasibility separately from a solver failure or a per-projection deadline. CAD cost can grow rapidly with the number of real variables. The regression tests exercise rational and irrational outputs, joint selection, reversed action labels and an impossible off-path posterior. [Solver](../scripts/finite_clients/cad.py) · [Regression tests](../scripts/test_finite_clients.py)

A successful Lean load certifies that each polynomial cut has exactly one root throughout its supplied interval and that each row runs in nondecreasing order between zero and one. The checker encloses polynomial values and divided differences using rational arithmetic and bisects when a whole-interval bound is inconclusive. Equal consecutive cuts give zero probability to the intervening action. The default search depth is 16. A valid row can require a greater depth, and equal irrational roots encoded by different polynomials can remain inconclusive at every depth. Supplying the same defining polynomial for a repeated root allows the checker to recognize equality. [Root isolation](../Vegas/Foundation/AlgebraicIsolation.lean) · [Row validation and limiting law](../Vegas/Foundation/CheckedAlgebraicRow.lean)

For a particular target law, `wordLaw_of_load` requires only that the cumulative probabilities satisfy the emitted scalar equations and strict brackets. It then gives every action its target probability in the limit and proves that pending mass tends to zero. When only activation rows are emitted, joint feasibility relies on the Python translation, SymPy and QEPCAD. For instance, a fabricated row containing the single rational threshold one half passes numerical validation even when a prescribed action must have mass two thirds. The ledger adapter also needs a proof relating its enumerated histories, coefficients and view lookup to the ledger. [Loader and target-law theorem](../Tools/FiniteClientRows.lean)

## Checking a joint rational witness

For rational input tables, ask the solver for the hidden action and posterior coordinates as well as the activation rows. Replay its answer against the original input with Lean.

```sh
python3 -m scripts.finite_clients scripts/finite_clients/examples/retained-row.json \
  --rational-witness > /tmp/finite-client-witness.json
lake env lean --run Tools.lean --check-finite-client-witness \
  scripts/finite_clients/examples/retained-row.json /tmp/finite-client-witness.json
```

The example accepts three game tables and returns the raw activation cut `2/3`. The checker recomputes each requested cut from the accepted actions. It checks the supplied source actions, belief and boundary pushforwards, inclusion and normalization maps, forbidden endpoints, root settlement law and extra equalities on that same assignment. It also checks that the listed continuations of every history have mass one, under the submitted actions and after every pure change of the action at a decision. A table that leaves out a continuation of positive probability is therefore rejected, both here and by the solver front end. Its receipt identifies both input files and records a proof of each finite test. These checks use exact rational arithmetic and run independently of the solver. [Replay checker](../Tools/FiniteClientReplay.lean) · [Pushforward theorem](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Math/Probability/FiniteObservation.lean)

Each equilibrium game supplies a natural exponent and a positive rational weight for each action. For a positive real parameter `t`, multiply each weight by `t` to its exponent and normalize within the action row. The checker uses the same exponents and weights at every occurrence of an action throughout that game. At an unreached site, it computes the lowest order in the history fiber, adds the leading masses there, and compares their ratios with the submitted beliefs. Lean proves that this single family of fully mixed profiles approaches every accepted action and posterior simultaneously. The checker also compares the submitted continuation payoff with every pure one-shot change. Given a bounded ledger protocol with decision recall and faithful rational chance and payoff tables, these checks certify a sequential equilibrium with exactly the submitted coordinates. They also apply to a specified assessment, including a canonical raw normalization, when its coordinates match. [Tremble theorem](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/Trembles.lean) · [Ledger equilibrium theorem](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite/AssessmentCertificate.lean)

By default the producer gives positive actions order zero and unused actions order one. An optional JSON field `"trembleOrders"` on a game supplies a matrix of other natural orders, one per action. For example, two unseen actions of orders one and two give all limiting posterior mass to the first when their history factors otherwise agree. Failure to find rational coordinates or weights with the supplied orders is inconclusive. Algebraic joint witnesses and certificates of infeasibility remain open.

An acceptance is relative to the supplied tables. A consistent change of the payoffs, or a source comparison that is left out, cannot be seen from the tables alone. For a concrete ledger, interpreting a successful replay still requires identifying the exported histories, menus, scores and observation maps with the ledger, and showing that the listed source queries cover its specification. `Game.Valid.ledgerValid` transfers the indexed row checks along those identifications. The typed loader can instead check the candidate directly against a ledger protocol with explicit enumerations. [Indexed transfer](../Tools/IndexedClientWitness.lean) · [Typed loader](../Tools/FiniteClientWitness.lean)
