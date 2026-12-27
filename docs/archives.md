# Research outside the maintained core

The complete concurrent-preservation research is preserved at tag
`research/se-preservation-2026-10-27`, commit
`cb6b8df2d011c678c0c2bc03981feb8b04243048`.

* [Resume guide: status, assumptions, obstacles and next steps](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-preservation-resume.md).
* [Primary concurrent hand derivation](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-broadcast-preservation-derivation.md).
* [Literature and reuse survey](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-preservation-research-survey.md).
* [Checked experiment dispositions](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-preservation-experiments.md).
* [Open manuscript-audit findings requiring revalidation](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/paper-audit-open-items.md).
* [Fixed arbitrary-builder checklist](https://github.com/elazarg/VegasCore/blob/cb6b8df2d011c678c0c2bc03981feb8b04243048/docs/se-async-checklist.md).

The checklist's targets and evidence remain as stated at that revision; moving
their research outside the active core does not close any obligation or refute
preservation. Earlier retired code is available at `research-tree`.

For code or mathematical drafts outside this branch, use a separate checkout
of the pinned revision. The tag preserves all public tracked source, including
the concurrent complete-observation theorem and the unfinished partial-observation
construction. The concurrent hand argument is not a mechanized backend theorem.

Private notes and correspondence are retained in an undistributed local archive.
Its restoration instructions, manifest, hashed source ZIP and verified bundles
cover VegasCore, GameTheory and the private Overleaf repository. The archive is
local; the public checkpoint and reading guide are pushed. The ignored
`ephemeral/se-preservation-checkpoint.json` points to the archive.

The phase controller, its sequential preservation theorem and the earlier
concrete service examples are available at
[`39ba8ee6ccbc2a9d4a0f9b150e3085fd7bbab2be`](https://github.com/elazarg/VegasCore/tree/39ba8ee6ccbc2a9d4a0f9b150e3085fd7bbab2be).
An undistributed local archive also contains a hashed ZIP of the retired source
and its dependency manifest, including the concrete phase trace outside the
public checkpoint. The ignored `ephemeral/sequential-forced-exit-checkpoint.json`
records its location. Restore the phase implementation in a separate checkout
of the pinned revision. Adapting it to later interfaces and proving concurrent
preservation remain separate tasks; removing it from the maintained core does
not settle which recovery rules concurrent preservation needs.

The Overleaf `main` branch carries the non-concurrent manuscript that
corresponds to this core. A comment at the top of its main LaTeX file names the
VegasCore commit it describes. The broader manuscript that stated the concurrent
theorem is Overleaf commit `82bf748` and the local archive bundles.

## Paper checkpoints

Tag `paper-2026-12-24`, commit
`3411a5d101561e012530d0cfd9b26bc830dd1442`, holds the code that the
December 2026 manuscript describes. Its message names the Overleaf commit, the
VegasCore revision cited in the bibliography and the toolchain. The Lean files
at the tag and at the cited revision are identical.

## Declarations without a caller

Commit `b4ac72cfdf5f8d71d83411a33e76dbdb556f5adb` is the last one with the
declarations that no paper result, example, tool, test of live code or document
used. They include a separate route to Nash equilibrium on graphs with concurrent
reveals (the maintained route is that of the source-prefix clients) and bounds for
charges that are summed along a history.

## Standalone proof developments

The concurrent reveal closure and deviation simulation have a self-contained
[concurrent Nash branch](https://github.com/elazarg/VegasCore/tree/e8187abb16d1511888c872f9f79dd9d4c52c93c3).
The [standalone sequential and graph adapters](https://github.com/elazarg/VegasCore/tree/79a703e54ae3a9e3f0b5ea73d7c36b8e8c37aa61/Vegas)
include the asynchronous continuation-choice, binding checkpoint, and
chance-decision proofs. The maintained prefix-deviation and readout interfaces
are documented in [module ownership](module-architecture.md).

The [protocol-scoping branch](https://github.com/elazarg/VegasCore/tree/39082a3febc8d2e287f705dc1363efa847b95f59)
records alternatives for the earlier one-packet module layout. Its exact
checkpoint is the reference for that separate development.
