# VegasCore

VegasCore checks compilation of a typed commit–reveal language into event graphs and an authenticated message ledger. The source describes who decides, what they observe, and what the program pays. The ledger adds deadlines, partial observation of pending packets, and choices of when and what to submit.

[Paper.lean](Paper.lean) states every mathematical result in the manuscript and checks its transitive axioms. The main results have three different scopes.

| Compilation result | Strategic comparison |
| --- | --- |
| Ordinary compilation on the source information graph | First-turn clients implement source play. A unilateral physical deviation can be simulated at source, yielding Nash correspondence for the specified settlement. |
| Intended play with independent binds and reveals concurrent | Under timely service and the forfeit bound, source-prefix clients preserve the intended joint law and the supplied approximate Nash error against arbitrary native policies. |
| Intended play on the sequential ledger | The compiler constructs a consistent one-packet assessment, extends it to the funded bounded raw menu, and realizes the joint law with physical clients. The information hypotheses, including the alternatives for private priors, and the coverage conditions are explicit in the certificate. |

The case studies establish sufficiency and necessity on specified services. They include fair Odds–Evens at zero deposit, a truthful bounded auction with private valuations, the necessary sender deposit for venue coordination, worst-case sharpness of the uniform funding budget, and a native late-opening obstruction.

Read the [module guide](docs/module-architecture.md) for the proof paths and the [formulation study](docs/paper-formulation.md) for proposed manuscript organization. The [transfer guide](docs/transfer.md) identifies changes that can be applied separately to main. Research scope and fixed checkpoints are in [open problems](docs/sequential-se-open-problems.md) and the [archive](docs/archives.md).

## Build and check

Run the commands below with the pinned Lean toolchain and Lake manifest.

```sh
lake --wfail build
python3 scripts/check-paper-audit.py
python3 scripts/check-lean-options.py
python3 scripts/check-module-boundaries.py
python3 scripts/check-doc-references.py
python3 -m unittest discover -s scripts -p 'test_*.py'
python3 -m unittest scripts.paper_audit_tests
```

The default build checks the paper, execution fixtures, and independent validator. The fixtures run source instructions and native packets, including heterogeneous payloads, private inputs, deferred checks, conditional chance, and failures. The manuscript-name check also accepts the path to a separate manuscript checkout. See [validation scripts](scripts/README.md).
