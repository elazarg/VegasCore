# Repository cleanup plan

Keep the same source programs, protocol observations, legal responses, settlement
laws, and published theorem statements while reorganizing their proofs. Give
each semantic object one owning layer and make the main examples consumers
of those layers. A specific game can establish its own payoff inequalities,
typed graph, and scheduler parameters. The equilibrium transfer, support
argument, and packet semantics belong in reusable libraries. The existing
layer boundaries set the starting point.
[Module ownership](module-architecture.md).

## Baseline and priorities

The lexical inventory of the venue research baseline counts 1,298 local Lean
modules, 309,019 lines, and 140,168 lines in proof bodies. The three largest
groups of proofs are below.

| Layer | Modules | Proof-body lines |
| --- | ---: | ---: |
| Vegas.Game | 498 | 68,602 |
| Vegas.Pending | 215 | 22,315 |
| Vegas.Examples | 139 | 17,009 |

One-packet modules alone account for 296 modules and 38,372 proof-body lines.
The inventory found 1,033 repeated cross-file eight-line windows lying wholly
in Vegas.Game and 96 spanning Vegas.Game and Vegas.Pending. Those windows can
overlap or contain coincidental tactic text. Use them to select proofs for
review, and check their actual statements and dependency directions before
extracting a lemma. Re-run the inventory at each completed phase. Reports
belong under the ignored local output directory.
[Proof inventory](../scripts/proof-inventory.py).

## Order of work

1. **Unify continuation and deviation interfaces.** Start with the native
   binding cases in `PrefixDeviation.BindingStep` and
   `AsyncDeviationChoice`, then check the publication and chance cases.
   Keep one statement each for a supported prefix step, exact typed readout,
   and unilateral backtranslation. Move cutoff accounting and projection
   through probability laws to their lower owners as the second consumer
   appears. Turn public Nash and sequential compilation theorems into short
   corollaries of those interfaces. Verify joint typed outcomes, default
   history and realized payoffs, including at a represented legal start.
   [Deviation step](../Vegas/Game/PrefixDeviation/BindingStep.lean) ·
   [Asynchronous choice](../Vegas/Game/AsyncDeviationChoice.lean).
2. **Group the one-packet development by mathematical interface.** Build
   separate subtrees for choice and canonical realization, history
   representation, beliefs and consistency, continuation incentives, and raw
   audit lifting. Each subtree should export the facts called by the next
   layer. Check names and import directions before moving files, and update
   callers in the same change. Use common certificates for source projection,
   foreign-history equivalence, and guarded publication instead of rebuilding
   their premises at every leaf. Start with the transport and distribution
   families before touching the high-fan-out assembly. Measure the dependency
   closure of the top-level compilation declaration and the paper roots at each
   move. [Assembly](../Vegas/Game/OnePacketBaseAssembly.lean) ·
   [Compiler](../Vegas/Game/SequentialCompilation.lean).
3. **Make the runtime contracts precise and independent.** Keep authenticated
   network, observations and physical recall in Interaction. Keep graph
   completion and readiness in EventGraph. Keep accepted handles, deadlines,
   scheduler certificates, and count-audit verdicts in Pending. Group the
   periodic service around one clock and calendar model, with separate
   certificates for callback availability, next-block receipts, successful
   handler steps and terminal completion. Prefer all-history local lemmas
   where they discharge both the compiler and off-path counterexample
   obligations. Share packet-local charge and assessment-support arguments
   across services. [Graph steps](../Vegas/Pending/ReactiveGraphSteps.lean) ·
   [Periodic receipts](../Vegas/Pending/PeriodicServiceReceipts.lean) ·
   [Count verdict](../Vegas/Pending/ReactiveCountVerdict.lean).
4. **Make examples validate the general interfaces.** Extract a two-binding
   commit–reveal instance parameterized by payout and guard. Instantiate
   Odds–Evens and venue coordination with their payoff tables. Move common
   physical client and local acceptance proofs down to the appropriate layer.
   For the native late-opening family, retain its scheduler and typed source
   game in the example, and use library results for path ancestry, cross-site
   Bayes consistency, support constraints and payoff comparison. Review the
   auction, Monty Hall, and correlation examples against the same split.
   Give each multi-module example its own subtree and a short entry module.
   [Odds–Evens](../Vegas/Examples/OddsEvensSetup.lean) ·
   [Native late opening](../Vegas/Examples/LateOpeningLedgerSeparation.lean).
5. **Shrink proof scripts and exports after moving ownership.** Prioritize
   repeated proof bodies and the largest declarations on hot import paths.
   Replace repeated PMF extraction, nested configuration rewrites, and
   parallel proof cases with named facts about the semantics. Use concise
   checked tactics where they remain local and stable. Prefer explicit
   intermediate facts when dependent coercions or instance search hide the
   reason a proof works. Split public and private imports by need and give
   downstream users a small documented surface. Review central Lean options,
   theorem statement size and build costs together with source line counts.
   Move generic extensions upstream only when their ownership and minimal
   dependency closure are established.

## Check the existing results against their general theorems

| Result | General interface and remaining specialization |
| --- | --- |
| Arbitrary physical Nash preservation | Use the unilateral typed readout law and its payoff projection. Each game supplies its strategy and source equilibrium. [Backtranslation](../Vegas/Game/AsyncDeviationReadout.lean) |
| Sequential compilation and client play | Use one-packet completion, raw lifting and normalized complete history equality. Keep the scheduler and candidate capacity in the specifications. [Lean guide](semantic-client-compiler.md) |
| Initial draw and outside option | Use general initial-state recovery and comparison after subtracting the outside option. Auctions supply the utility and valuation. [Initial-draw exit](../Vegas/Game/InitialDrawExit.lean) |
| Odds–Evens at zero deposit | Already applies the generic security-law equilibrium selector. Its fixed Boolean strategy and payout bounds are local. Extract the two-binding settlement model shared with venue coordination. [Selector](../GameTheoryExtensions/Analysis/Protocol/SecurityProfileSelection.lean) |
| Periodic venue disclosure | Factor the proof into support invariants, deadline and inclusion, ownership of candidates, and sunk charges. The payout inequalities and graph are instance data. [Argument](venue-disclosure-argument.md) |
| Native late acceptance | The theorem already quantifies over service rates and forfeit. Cross-site Bayes is general. Extract the remaining labels, calls and output inspections into input data for the sequential comparison as reuse becomes clear. [Cross-site Bayes](../GameTheoryExtensions/Analysis/Protocol/CrossSiteBeliefs.lean) |
| Strategic Monty Hall | The current probability proof is uniform over placement, first-pick and legal host tie laws for three doors. State the reusable decision problem over a finite door type with at least three doors and a host rule that leaves exactly one unpicked door closed. Recheck the upper bound with a symmetric host rule and preserve the three-door frontend as the specialization. [Three-door game](../Vegas/Examples/MontyHall.lean) |

## Checkpoints

- Each checkpoint builds with `lake --wfail build`, passes the architecture,
  source-policy, and documentation checks, and keeps the exact guarded
  paper pins verified. Use the existing paper and tests as downstream
  consumers of the new APIs. [Validation commands](../scripts/README.md).
- For a proof pass, record which duplicated obligations became one theorem,
  which callers use it, and any heavier import or elaboration introduced.
  Keep example results only when a named checked specialization captures a
  concrete outcome, assumption boundary, or regression.
- For a change to a model or theorem hypothesis that appears mathematically
  necessary, establish the replacement argument on a research branch first.
  Compare the statements and observation/settlement laws explicitly before
  updating any manuscript pin.
