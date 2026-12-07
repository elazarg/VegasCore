# Executing finite client compilation

The finite compiler takes indexed legal histories, decision rows, exact chance and payoff coefficients, and the source-to-runtime maps. It returns cumulative probabilities for every raw decision row. The output consists of rationals and integer polynomials with rational isolating intervals. At runtime a callback needs its row index, the corresponding action enumeration and fresh fair bits.

## Running the example

The synthesis command uses Python 3, SymPy and the QEPCAD B executable. On Ubuntu the distribution packages are `python3-sympy` and `qepcad`. From the repository root run

```sh
python3 -m scripts.finite_clients scripts/finite_clients/examples/retained-row.json
```

The result is `[["2/3"]]`. The prescribed source law gives its first action probability one third. The raw menu reverses the two action labels, so the first raw action has probability two thirds. The fixture checks the projected belief, boundary readout, both inclusion maps, and the initialized settlement. The default output order is the enumeration of raw decision sites. An optional `clients` list of pairs of game and row indices selects a projection of the same joint feasible set. [Example input](../scripts/finite_clients/examples/retained-row.json)

Pass the result text to `Tools.FiniteClientRows.load`. The executable Lean function `Tools.FiniteClientRows.read` takes the loaded rows, a site index and a list of fair bits. It returns an action index or an unresolved answer. The typed lookup checks table dimensions, finds a site from the observed information, and returns an actual legal menu choice. Outside the enumerated sites it uses the supplied legal fallback. Extending a resolved ticket preserves the selected action. A Python caller can pass an iterator of independent fair bits to the reference reader. Both readers require only exact rational arithmetic. [Lean loader](../Tools/FiniteClientRows.lean) · [Python reader](../scripts/finite_clients/cuts.py)

## Input contract

All indices start at zero. An integer or a rational string such as `"2/3"` denotes an exact coefficient. An algebraic coefficient has `coefficients` in increasing degree order and rational `lower` and `upper` endpoints. The synthesis tool checks opposite endpoint signs and counts the roots in that interval. The common `constants` array names these coefficients.

The Lean game exporter accepts explicit `FinEnum` instances for players, histories, sites, choices and belief fibers. It computes reach and continuation products from actual legal traces. It uses a terminal test, a chance-coefficient index per transition and a payoff-coefficient index per player and history. Use the certified global horizon for the equilibrium games. [Exporter and observation-map encoders](../Tools/FiniteClientTables.lean)

| Field of each game | Meaning |
| --- | --- |
| `rows` | Owner, number of legal choices, and the list of **all** histories observed at each genuine decision site, in belief-coordinate order. |
| `reach` | One product per history. A factor `["c",k]` is a chance constant and `["a",r,j]` is choice `j` at row `r`. An empty product equals one. |
| `runs` | For each starting history, pairs of endpoint and continuation product. An omitted endpoint has probability zero. Products start at the given history even when its root reach is zero. |
| `payoffs` | One history-indexed array for each player. An entry can reference a constant by `["c",k]`. |
| `equilibrium` | Require consistency and sequential rationality. The one-packet and raw games require both. The effective game supplies the intermediate extension witness. |

The `fidelity` object names the three games by index. Its remaining entries are finite operational data for the supplied source assessment and service.

| Field | Data |
| --- | --- |
| `prescribed` | For every applicable source decision, a native row and its complete prescribed action masses. |
| `replay` | For every required posterior comparison, a native row, the replay label of each history in its fiber, and the prescribed source mass at each label. The label for failed replay must be retained whenever it occurs. |
| `boundaries` | For each required clean boundary, its starting history, the source readout label of every endpoint, and the source continuation masses. |
| `inclusion` | For every one-packet row, its effective row, the action inclusion, and the posterior-history inclusion. |
| `normalization` | For every raw row, its effective row, the canonical choice map from effective to raw, and the history map from raw to effective. History indices in these two maps are local to the named site's fiber. |
| `root` | Initial raw history, forbidden endpoints carrying a default or a possible charge, joint readout and base-payoff label of each endpoint, and the corresponding prescribed outcome masses. |

The source comparisons and forbidden endpoints must be exhaustive for the specification. Lean proves the clean-boundary query type is finite and checks the source-site coverage and replay hypotheses separately. A concrete service supplies executable enumerations, source-law coefficients, the static decision and observation maps, and the correspondence between physical views and row indices. Proofs that the semantic carriers are finite alone do not supply those programs. For the whole raw behavioral policy, its value at other observations comes from canonical normalization of the effective strategy with a chosen legal fallback. [Source fidelity](../Vegas/Game/FiniteClientFidelity.lean) · [Native reconstruction](../Vegas/Game/FiniteClientCompilation.lean)

## Verification boundary

The finite equilibrium theorem is an equivalence for bounded information models with finite histories and decision coordinates and antichain decision fibers. It compares all unilateral behavioral continuations. One completely mixed perturbation must approximate all beliefs simultaneously, including beliefs at sites with zero equilibrium reach. Cross-multiplying a trial posterior uses the positive **perturbed** information mass. Prescribed continuation laws use products along the suffix from the given history, so their evaluation also works at zero reach. [Equilibrium characterization](../GameTheoryExtensions/Analysis/Protocol/FiniteEquilibrium.lean) · [Off-path consistency](../GameTheoryExtensions/Analysis/Protocol/FiniteConsistency.lean)

The Python front end writes the ordered-field conditions and invokes cylindrical algebraic decomposition. For each cumulative coordinate it projects the joint feasible set onto that coordinate, reads an exact sample and fixes that sample before projecting the next coordinate. It checks feasibility once more with every returned cut fixed. It reports infeasibility separately from a solver failure or a per-projection timeout. CAD cost can grow rapidly with the number of real variables. The regression tests exercise rational and irrational outputs, joint selection, reversed action labels and an impossible off-path posterior. [Solver](../scripts/finite_clients/cad.py) · [Regression tests](../scripts/test_finite_clients.py)

A successful Lean load certifies that each polynomial cut has exactly one root throughout its supplied interval and that each row runs in nondecreasing order between zero and one. The checker encloses polynomial values and divided differences using rational arithmetic and bisects when a whole-interval bound is inconclusive. Equal consecutive cuts give zero probability to the intervening action. The default search depth is 16. A valid row can require a greater depth, and equal irrational roots encoded by different polynomials can remain inconclusive at every depth. Supplying the same defining polynomial for a repeated root allows the checker to recognize equality. [Root isolation](../Vegas/Foundation/AlgebraicIsolation.lean) · [Row validation and limiting law](../Vegas/Foundation/CheckedAlgebraicRow.lean)

For a particular target law, `wordLaw_of_load` requires only that the cumulative probabilities satisfy the emitted scalar equations and strict brackets. It then gives every action its target probability in the limit and proves that pending mass tends to zero. Joint feasibility still relies on the Python translation, SymPy and QEPCAD. For instance, a fabricated row containing the single rational threshold one half passes numerical validation even when a prescribed action must have mass two thirds. The service adapter also needs a proof relating its enumerated histories, coefficients and view lookup to the native service. [Loader and target-law theorem](../Tools/FiniteClientRows.lean)
