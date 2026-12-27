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

## Results that nothing used

These theorems were correct and documented, but no theorem of the paper, example, tool
or test used them. The links show them in the last commit that has them,
`a0305dae4f0671f327a6815302b3e9cd5537b54e`.

**Beliefs and decisions in protocols**

| Module | Main theorems | What it proves |
| --- | --- | --- |
| [BoundedBayesCompletion](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/GameTheoryExtensions/Analysis/Protocol/Beliefs/BoundedBayesCompletion.lean) | exists_consistent_completion_of_bounded, exists_consistent_completion_of_countable_menus | Every strategy profile has consistent beliefs if the horizon is bounded, a bounded number of players move at a time, and menus are countable. Histories may be infinitely many. The beliefs at a decision keep exactly the histories with the fewest unsupported actions. |
| [UnilateralPayoffBound](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/GameTheoryExtensions/Analysis/Protocol/Decisions/UnilateralPayoffBound.lean) | UnilateralPayoffBound.expect_terminal_le | If no single action of a player can raise a bounded potential in expectation, and the potential covers the final payoff, then it bounds the payoff of all policies of that player, including those that react to earlier observations. |
| [PooledDecision](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/GameTheoryExtensions/Analysis/Protocol/Decisions/PooledDecision.lean) | exists_pooled_decision_iff | When one lottery is good enough at several decisions with different beliefs: exactly when, for every mixture of decisions and alternatives, some shared option is good enough on average. |
| [IncentiveReadout](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/GameTheoryExtensions/Analysis/IncentiveReadout.lean) | implies_bindReadout_iff_of_surjective, implies_bindReadout_iff_of_recovers | Transfer of incentives survives a random step at the end of play, such as a settlement draw. The converse holds if the original outcome can be recovered from what is read. |

**Clients from finite tables**

| Module | Main theorems | What it proves |
| --- | --- | --- |
| [FiniteFidelity](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Game/Client/FiniteFidelity.lean) | onePacketAssessmentFidelity_iff_atoms | Whether an assessment of the one-packet game is faithful to one of the program, stated as finitely many equations between real numbers. |
| [FiniteCompilation](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Game/Client/FiniteCompilation.lean) | extendsOnePacket_of_fiberWeights, ClientCompilation.ofFiniteReadout | A compilation of clients, built from a solution of such equations and two checks on the finite law of the results. |

**Runs of the ledger in program order**

| Module | Main theorems | What it proves |
| --- | --- | --- |
| [StoppedPrefix](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Ledger/ProgramOrder/StoppedPrefix.lean) | stopped_prefix_of_config_distribution | If a run is stopped when a chosen event is complete, the events up to it have the law of the graph, although the ledger may already have completed later ones. |
| [PrefixDistribution](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Game/Ledger/PrefixDistribution.lean) | compiledClient_stopped_prefix_distribution, compiledClient_stopped_prefix_readout_distribution | The same for compiled clients, read as a state of the program. |
| [InitialDecision](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Ledger/ProgramOrder/InitialDecision.lean) | deviator_initial_decision_config_distribution | If the first event is the only decision of a player, each of its deviations on the ledger has the law of one policy of the graph. The other players may open values that a guard rejects, which the deviation theorem in use does not allow. |

**Failures and payments**

| Module | Main theorems | What it proves |
| --- | --- | --- |
| [BindingFailure](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Compile/Readout/BindingFailure.lean) | failed_publication_of_failed_compiled_binding, disqualified_of_failed_compiled_binding, failedReveals_pos_of_failed_compiled_binding | A commitment that was stored as failed always leads to a failed reveal and to the disqualification of its owner, under every order of concurrent events. Three lemmas in `Vegas/EventGraph` that only served this module went with it: eq_resolve_of_resolutionField, failed_output_of_publication_read and failed_publication_read_of_failed_subject. |
| [MonetaryExit](https://github.com/elazarg/VegasCore/blob/a0305dae4f0671f327a6815302b3e9cd5537b54e/Vegas/Game/Program/MonetaryExit.lean) | paymentUtility_eq_exit_iff, paymentUtility_ne_exit_of_disqualification_externality | When a fixed payment gives a disqualified player a required utility. It cannot if two results with the same initial draw, both after the disqualification, are worth different amounts to the player. |

To read one, use `git show a0305dae:<path>`. To use one again, copy the file back, add its
import to the entry file of its folder, and adapt it to the current names.

An approximate version of the Nash theorem for intended play,
[IntendedApproximate](https://github.com/elazarg/VegasCore/blob/51a321a4132a228de872da9c4d46be960259d305/Vegas/Game/Nash/IntendedApproximate.lean), was replaced by the
theorem that every ledger policy corresponds to a policy of the program. The old version
also allowed an arbitrary way of reading the final state. Commit
`51a321a4132a228de872da9c4d46be960259d305` is the last one with it.

Commit `97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1` is the last one with the earlier definitions of a client. They were
replaced by [one definition with a filling](client-language.md).

| Module | What it had |
| --- | --- |
| [FirstTurnClient](https://github.com/elazarg/VegasCore/blob/97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1/Vegas/Ledger/ProgramOrder/FirstTurnClient.lean), [StoppedRecovery](https://github.com/elazarg/VegasCore/blob/97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1/Interaction/Trace/StoppedRecovery.lean) and the policy clientPolicy in [Turn](https://github.com/elazarg/VegasCore/blob/97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1/Vegas/Ledger/Client/Turn.lean) | A client that also falls silent after a mistake of its own. The proof that the clause never changes a run from the start, for stopped runs as well. |
| [HonestResponse](https://github.com/elazarg/VegasCore/blob/97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1/Vegas/Game/OnePacket/Choice/HonestResponse.lean), [Honest](https://github.com/elazarg/VegasCore/blob/97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1/Vegas/Game/OnePacket/Delivery/Honest.lean) | The response of a player that acts at its first chance, defined separately in the one-packet game (honestChoice), and the profile of such players. |
| [ReferenceResponse](https://github.com/elazarg/VegasCore/blob/97eda0e3f8a00e1a46c8a37c431deb9f7882f8d1/Vegas/Game/Nash/ReferenceResponse.lean) | The proof that this response and the client of the Nash theorem agree at every first chance. |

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
