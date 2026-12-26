# Documentation

The maintained development centers on checked non-concurrent SE preservation.

* [Strategic implementation, approximation and impossibility](strategic-implementation.md).
* [Open problems and exact theorem scope](sequential-se-open-problems.md).
* [Two-player instance, imperfect audit and funding](sequential-se-instances.md).
* [Certified disclosure and the necessary sender deposit](venue-disclosure-argument.md).
* [Correlated private information](sequential-correlated-prior-analysis.md).
* [Module ownership and reuse](module-architecture.md).
* [Standalone results, tools and public imports](module-review.md).
* [Repository cleanup plan](repository-cleanup.md).
* [Event dependencies, information order and actor service](event-graph-dependencies.md).
* [Concurrent commitments: graph and native Nash preservation](concurrent-commitment-preservation.md).
* [Why concurrency breaks sequential equilibrium](concurrent-sequential-equilibrium.md): three small games, by hand.
* [Source semantics](source-semantics.md).
* [Absorbing defaults and the compiler tower](source-absorbing-failure.md).
* [Adding ledger operations one at a time](gradual-compilation.md): which equilibria a late, droppable message can remove.
* [Road map to the compilation tower](tower-roadmap.md): what each step preserves, what is missing, and in which order.
* [A language of clients with holes](client-language.md): what each action of a client becomes at each step (design).
* [Ledger-client correctness and observation scope](ledger-client-correctness.md).
* [Sequential-client scenarios](sequential-client-scenarios.md).
* [Compilation and runtime boundary](compilation-design.md).
* [Compiler correctness completion plan](compiler-correctness-plan.md).
* [Uniform semantic client compiler and realization proofs](semantic-client-compiler.md).
* [Ideal authentication and commitments](ideal-commitment-capabilities.md).
* [Commitment and distance](commitment-and-distance.md), a discussion of what hides a move.
* [Archived research and restart material](archives.md).

[Paper.lean](../Paper.lean) contains the exact paper-facing statements and guarded
axiom pins. The [root README](../README.md) summarizes the checked results.
