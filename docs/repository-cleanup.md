# Repository cleanup plan

Give each semantic operation and reusable proof one owning layer. Preserve exact
paper-facing statements and the source semantics, legal responses,
observations, and settlement laws that maintained consumers rely on. An example supplies a concrete program,
scheduler, or payoff calculation and uses the general results for the rest.
[Module ownership](module-architecture.md).

## Reproducible baseline

The baseline is main at `d2020956db90cbd276a7e8ab0d97d0b577d1f8dc`, which
includes the native late-opening pins. Run these commands from the root of a
checkout at the revision being measured, using its pinned dependencies. The
reports go under the ignored directory `ephemeral/cleanup/<revision>/`.

```sh
revision=$(git rev-parse --short=8 HEAD)
mkdir -p "ephemeral/cleanup/$revision"
lake --wfail build
python3 scripts/proof-inventory.py --window 8 --output "ephemeral/cleanup/$revision/inventory"
python3 scripts/report-unreached.py > "ephemeral/cleanup/$revision/unreached.txt"
```

Count local modules from *modules.csv*, excluding paths under `.lake/`.
For import reachability, follow the `imports` column transitively through
local modules. Count imports of `Paper` excluding `Paper` itself. For the
non-umbrella count, also exclude modules containing only imports and
module-level documentation. The
paper-and-test roots are `Paper`, `VegasTests`, `InteractionTests`, and
`GameTheoryExtensionsTests`. Count textual repetitions from
*duplicates.json*, one group per repeated cross-file proof window. Windows
can overlap. Verify their mathematical statements before extracting a
shared lemma. [Inventory script](../scripts/proof-inventory.py).

| Metric | Baseline |
| --- | ---: |
| Local Lean modules | 1,296 |
| Local Lean lines | 308,741 |
| Local proof-body lines | 139,924 |
| Local modules imported by Paper | 1,154 |
| Modules named `Vegas.Game.OnePacket*` imported by Paper | 296 of 296 |
| One-packet proof-body lines | 38,372 |
| Repeated eight-line proof windows wholly within `Vegas.Game` | 1,033 |
| Repeated eight-line proof windows spanning exactly `Vegas.Game` and `Vegas.Pending` | 96 |

## 0. Prune superseded code and decide what to retain

Use both audits. The import walk finds code outside the paper-and-test
dependency graph, including standalone examples. At the baseline it finds
65 local files totaling 14,143 lines, including umbrellas and validator
modules. Of those, 52 files with recognized proof bodies total 12,522 lines.
The declaration audit in `report-unreached.py` also treats the examples as
roots. Its report can identify code imported through an umbrella whose
declarations are unused. Use both as review queues and check actual callers,
documentation, frontend consumers, and active research before deleting
anything.
[Declaration audit](../scripts/report-unreached.py).

Start with `AsyncDeviationChoice` (1,823 lines, imported directly only by
`Vegas.Game`), the 11 reveal/deviation modules (2,335 lines), the 16
Odds–Evens client and posterior modules (3,657 lines), and the two program
payment examples (904 lines). Check whether each proof duplicates a live
theorem, validates a distinct result, or belongs to an active branch.
[Asynchronous choice](https://github.com/elazarg/VegasCore/blob/79a703e54ae3a9e3f0b5ea73d7c36b8e8c37aa61/Vegas/Game/AsyncDeviationChoice.lean) ·
[Reveal closure](https://github.com/elazarg/VegasCore/blob/79a703e54ae3a9e3f0b5ea73d7c36b8e8c37aa61/Vegas/Game/RevealClosureSimulation.lean) ·
[Odds–Evens posterior](../Vegas/Examples/OddsEvens/ClientPosterior.lean) ·
[Native program payments](../Vegas/Examples/ProgramPayments/Runtime.lean).

For each candidate, delete superseded code and its imports, keep it with a
specific documented consumer or purpose, or move research-only material out
of maintained umbrellas. A standalone example can justify retention with its
concrete checked result and a named regression, use case, or assumption it
demonstrates. Give infrastructure such as the validator its own entry-point
justification. Keep the existing three-door Monty Hall result as a standalone
example of strategic chance and a checked frontend case.
[Monty Hall proof](../Vegas/Examples/MontyHall.lean) ·
[Frontend and instance notes](sequential-se-instances.md).

Treat `CoordinationCertifiedBinding` and `CoordinationDisclosureIncentive`
as part of the venue research chain during this review. The venue branch
also carries later binding and matching modules and the support, pending-age,
persistent-charge, and certificate-readout helpers. Audit their consumers on
that branch before promoting or retiring them.
[Venue research checkpoint](https://github.com/elazarg/VegasCore/tree/e160837e210a4d10bf514b8d4a46cacd6cef57b9).

**Done when** every candidate from both audits has a recorded disposition,
every kept exception has a concrete purpose or consumer, and a fresh audit
finds zero unreviewed entries. Record modules and lines removed. Finish this
phase before selecting the files for the remaining passes.

## 1. Consolidate continuation and backtranslation proofs

Start with the live binding, publication, and chance cases under
`Vegas/Game/PrefixDeviation/`. Identify the shared prefix-step, exact
typed-readout, and unilateral-backtranslation obligations. Use a common
library lemma wherever two cases prove the same fact. Check the joint law
of typed outcomes, default history, and realized payments both from
initialization and from every legal runtime history represented by the
correspondence. [Live binding continuation](../Vegas/Game/PrefixDeviation/BindingStep.lean) ·
[Public readout](../Vegas/Game/AsyncDeviationReadout.lean).

**Done when** all three cases use the common interfaces for the obligations
they share, each lemma extracted to replace duplication has at least two
live callers, and the combined proof-body line count for the migrated
proofs drops. Count moved helpers
and count shared helpers once.

## 2. Organize the one-packet development

Use directories for canonical choice and realization, history representation,
beliefs and consistency, continuation incentives, and raw audit lifting.
Use directories for file organization and keep declarations in the
existing semantic or type namespaces. Start with
transport and distribution, then move the assembly that consumes them.
Consolidate certificates for source projection, foreign-history equivalence,
and guarded publication wherever their premises coincide.
[Assembly](../Vegas/Game/OnePacket/Beliefs/BaseAssembly.lean) ·
[Sequential compiler](../Vegas/Game/SequentialCompilation.lean).

**Done when** every reachable one-packet module is assigned to a documented
directory and imports follow an explicit acyclic order between the
directories. The pre-phase inventory has a path or owning-module mapping
for every moved theorem. The local non-umbrella Paper import count is at
most its pre-phase count.

## 3. Assign runtime contracts to their owning layers

Interaction owns authenticated traffic, recall, and message observation.
EventGraph owns typed readiness and completion. Pending owns submission and
acceptance, scheduler certificates, and audit verdicts. Use one periodic
calendar model for callback, receipt, and completion proofs. Separate the
receipt that records inclusion from the handler theorem that establishes
acceptance. [Graph steps](../Vegas/Pending/ReactiveGraphSteps.lean) ·
[Periodic receipts](../Vegas/Pending/PeriodicServiceReceipts.lean) ·
[Count verdict](../Vegas/Pending/ReactiveCountVerdict.lean).

**Done when** each of those runtime obligations has one documented owner,
each retained periodic consumer obtains clock and calendar facts through the
same interface, and distinct inclusion and acceptance facts have separate
statements and regression consumers. The module-boundary check must pass.

## 4. Turn retained examples into specializations

Use the Phase 0 retention decisions. Group files for each multi-module
example in a directory with an entry module and keep the existing semantic
namespaces. Put shared runtime and incentive arguments in the owning library
and keep instance-specific programs, scheduler parameters, and payoff
calculations with their examples. For the native late-opening result, use the
already checked generic belief and ancestry results in the existing proof.
[Odds–Evens](../Vegas/Examples/OddsEvens/Setup.lean) ·
[Native late opening](../Vegas/Examples/LateOpeningLedger/Separation.lean) ·
[Cross-site beliefs](../GameTheoryExtensions/Analysis/Protocol/CrossSiteBeliefs.lean).

**Done when** each retained example family has one entry module and a
documented checked result and use case. Each shared proof obligation
identified in the examples audit belongs to one library theorem or has a
recorded reason to remain instance-specific. Production library imports
from example directories must total zero.

## 5. Shorten proofs and narrow exports

Start with repeated probability-support and configuration-rewrite arguments
and the longest proofs in the Paper import closure. Use named semantic facts
to replace repeated reasoning. Keep intermediate facts visible when they
carry dependent type or instance information. Limit public exports to
documented interfaces and check downstream consumers. Keep timing logs for
`time lake --wfail build Paper` on the same runner with warm dependencies
and equivalent project-cache conditions before and after the pass.

**Done when** the combined count of the two tracked families of repeated
eight-line windows is at least 15% below the post-pruning baseline and the
one-packet proof-body line count is at least 10% below the start of this phase.
Include moved proof bodies and new shared helpers in the same scope.
Record the change in Paper imports and build time, and resolve a
reproducible build-time regression before closing the phase.

## Checked results to exercise during cleanup

| Result | Interface to keep under active verification |
| --- | --- |
| Arbitrary physical Nash preservation | Unilateral backtranslation of typed readout and settlement at fixed exit. [Backtranslation](../Vegas/Game/AsyncDeviationReadout.lean) |
| Sequential compilation and client play | One-packet completion and audit lifting with equality of normalized initialized history laws. [Compiler guide](semantic-client-compiler.md) |
| Initial-draw-dependent utility and exit | Initial-state recovery and the comparison after subtracting the exit utility. [Initial-draw exit](../Vegas/Game/InitialDrawExit.lean) |
| Fair Odds–Evens at zero deposit | The security-law selector instantiated with the fair profile and native payoff bounds. [Selector](../GameTheoryExtensions/Analysis/Protocol/SecurityProfileSelection.lean) |
| Native late-opening separation | The checked typed-law obstruction and its generic cross-site Bayes interface. [Native proof](../Vegas/Examples/LateOpeningLedger/Separation.lean) |

## Branches and checkpoints

- Before any file-moving phase, compare affected paths with active research
  branches. Record which tips are already integrated. For outstanding
  conflicting work, merge the checked result or archive and retire the branch
  before moving the affected files. A branch can be retired without deleting
  its ref. Native late acceptance and zero-deposit security selection are
  already integrated at the baseline. Venue certificate work is still on its
  research branch.
- Do each move on a short-lived branch from current `main`. Update the moved
  file, all imports, and documentation paths together. Use directories for
  organization and semantic namespaces for declarations.
- At every checkpoint run the strict build, boundary and documentation checks,
  and the Lean-native exact-pin audit. Preserve the guarded names and theorem
  types in `Paper.lean`. File moves can require import edits there. Update the
  manuscript's cited artifact revision only after the checkpoint passes and
  its guarded statements agree with the manuscript.
  [Validation commands](../scripts/README.md).

## Separate research work

- **Periodic venue disclosure.** Finish the all-history acceptance and
  continuation invariants needed for the mathematical bound. Evaluate any
  reusable interfaces for promotion once that proof is checked.
  [Mathematical argument and Lean obligations](https://github.com/elazarg/VegasCore/blob/e160837e210a4d10bf514b8d4a46cacd6cef57b9/docs/venue-disclosure-argument.md).
- **Monty Hall with more doors.** A finite-door theorem with a symmetric host
  rule is a separate research question from retaining the checked three-door
  example. [Existing example](../Vegas/Examples/MontyHall.lean).
- Any new theorem, hypothesis change, or stronger guarantee discovered during
  cleanup goes through a research checkpoint of its own.
