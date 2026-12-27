# Documentation

The maintained development centers on checked non-concurrent SE preservation.

* [Strategic implementation, approximation and impossibility](strategic-implementation.md).
* [Open problems and exact theorem scope](sequential-se-open-problems.md).
* [Two-player instance, imperfect audit and funding](sequential-se-instances.md).
* [Certified disclosure and the necessary sender deposit](venue-disclosure-argument.md).
* [Correlated private information](sequential-correlated-prior-analysis.md).
* [Module ownership and reuse](module-architecture.md).
* [Standalone results, tools and public imports](module-review.md).
* [Plan for the codebase](repository-cleanup.md).
* [Event dependencies, information order and activation](event-graph-dependencies.md).
* [Concurrent commitments: graph and ledger Nash preservation](concurrent-commitment-preservation.md).
* [Why concurrency breaks sequential equilibrium](concurrent-sequential-equilibrium.md): three small games, by hand.
* [Source semantics](source-semantics.md).
* [Compiler correctness](compiler-correctness.md): the theorems between source, graph and ledger, and their hypotheses.
* [Adding ledger operations one at a time](gradual-compilation.md): which equilibria a late, droppable message can remove.
* [Road map to the compilation tower](tower-roadmap.md): what each step preserves, what is missing, and in which order.
* [Clients with a filling](client-language.md): what each action of the program becomes on the ledger, and what the compiler leaves open.
* [A handwritten client](ledger-client-correctness.md): what it reads, how it reacts to irregular traffic, and what its rationality still needs.
* [Uniform semantic client compiler and realization proofs](semantic-client-compiler.md).
* [Commitment and distance](commitment-and-distance.md), a discussion of what hides a move.
* [Archived research, and results that were deleted because nothing used them](archives.md).

[Paper.lean](../Paper.lean) contains the exact paper-facing statements and guarded
axiom pins. The [root README](../README.md) summarizes the checked results.
