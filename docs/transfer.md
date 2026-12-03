# What to take back to main

The paper distribution has three build targets. `Paper` checks the stated mathematical results, `VegasTests` exercises the source and native runtimes, and `Tools` independently checks the paper statements and guards. The full language also serves users who want to construct games or prove new results. Those users give main a reason to retain some APIs and tests that none of the paper proofs call.

## Size and remaining proof cost

The counts cover tracked Lean source, including comments, the statement file, execution fixtures, and validator. Dependencies in the Lake manifest are excluded.

| Measure | Full tree at `977a6eb9` | Paper distribution |
| --- | ---: | ---: |
| Lean files | 1,317 | 1,144 |
| Lines of Lean source | 304,202 | 252,255 |
| Named, guarded paper results | 108 | 108 |

The decrease is 51,947 lines (17.1%). It includes 8,319 lines from the test suites. The branch keeps six execution fixture modules and their build root. It also removes proof declarations from retained files and shares witnesses and comparisons used by several paper claims.

The sequential one-packet construction still occupies 292 files and 78,232 lines. A further substantial reduction would need a shorter proof of consistency and off-path optimality. One concrete place to look is the interface between posterior beliefs and continuation payoffs. The common assessment and affine posterior comparison on this branch show which bounds need to hold for the *same* assessment. Each proof of a local incentive can consume those bounds directly.

## Refactors with independent uses on main

| Change | How to adopt it | What to check |
| --- | --- | --- |
| Configuration extensionality | Apply [the configuration commit](https://github.com/elazarg/VegasCore/commit/d6f0a1eba5bcea2d1410bb90de12f7df9a6effdd). Event-graph execution owns the theorem identifying a configuration by its fields. The event-swap and prefix proofs use it directly. | Compile both the binding and event-swap consumers. The original sources contained two declarations with the same printed name. |
| Two-binding equilibrium and service | Apply [the two-binding commit](https://github.com/elazarg/VegasCore/commit/d270f11b4528b87324a93521dc0645f243ebd41a). Fair Odds–Evens and rare-opera coordination instantiate the same root indifference argument. The service construction takes the payoff and funding data for each application. | Compile both examples, including the zero-deposit and sharp-budget conclusions. The fair-game and venue instances exercise both uses. |
| Sequential assessment | Apply [the assessment commit](https://github.com/elazarg/VegasCore/commit/44170daa296ef6e01650eba59aedd01eb134738c). Construct the irregular-mass, replay, and terminal-versus-stopped bounds for a common assessment. Derive the late-unforced bound from the irregular-mass bound. The same witness reaches every local incentive comparison. | Check the one-packet preservation theorem, the lift to the funded raw menu, and the shared-signal specialization. Reusing an existential assessment independently at each comparison would lose the common witness. |
| Foreign binding and native stopping | Retain the pre-action source and selected action in the joint binding law. Project that law for continuation and support. Construct the horizon, supported endpoint, ordered cut, unprocessed suffix, and run keys once for each stopped block. | Update the binding callers of `canonical_foreign_source_head_joint` and `native_focal_binding_graph_runUntil`. Build `Vegas.Game.PrefixClientNash` on the full tree and check the paper guards. |
| Calendar and late receipt | Prove the shared periodic calendar once for the two-binding ledger. In the native late-opening example use one receiver best-reply inequality for the posterior label and the score. | Preserve the real clock, receipt timing, and conditional label in the specializations. The full tree also has users of the label-only inequality. Derive their result from the new best-reply theorem when porting. |

The affected modules in the three linked commits compiled independently against the full baseline at `977a6eb9`. The later two rows describe design transfers from the reduced proof tree.

## Choosing the distribution

Use the three build targets for a paper artifact. Keep the language and library entry points on main where they serve independent uses. In particular, the branch removes library-wide test suites, alternative examples, and exported convenience results. A type-and-proof dependency walk can identify candidates for that distribution. The execution fixtures, elaboration dependencies, and the independently run validator still require their own checks. For example, the private-input execution fixture constructs a private-value auction directly. The binding deviation proof also uses automatic-checkpoint lemmas that the walk from exported constants misses. Both belong in the distribution.

The [manuscript study](paper-formulation.md) gives a parallel statement for each compiler and a common order for the case studies. Its wording distinguishes exact and approximate Nash, quantification over target deviations, and existence of a single consistent sequential assessment. Those distinctions determine which Lean arguments can be shared.
