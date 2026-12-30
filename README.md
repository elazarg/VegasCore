# VegasCore

VegasCore is a Lean development of a small commit–reveal language, its compiler
to typed event graphs and message-ledger contracts, and preservation of strategic
behavior. The maintained core focuses on checked non-concurrent sequential
equilibrium (SE) preservation and the source, ledger and mathematical results
that support it.

## Checked preservation results

The [strategic implementation guide](docs/strategic-implementation.md)
compares exact and approximate preservation with impossibility for the same
game, observation and fidelity requirements. It covers both Nash and SE,
including positive distance bounds and the limits of observable charges.

Every paper-stated mathematical result has an exact guarded standard-axiom pin
in [Paper.lean](Paper.lean). Library and example results build with the same strict
source policy. The manuscript is maintained separately in `overleaf/`.

| Result | Checked scope |
| --- | --- |
| `Vegas.abstract_raw_sequentialEquilibrium_preserved` | Abstract-game SE extends to the bounded raw-menu game of the contract on the sequential graph with finite catalogues covering every binding, publication and initial-input value, under a finitely branching builder, arbitrary finitely branching pending observation and funded count-audit coverage. Private initial data may be correlated in any way. The realized joint outcome/payoff law is preserved and no player is disqualified or charged on the implementing path. |
| `Vegas.abstract_raw_sequentialEquilibrium_inputDisqualification` | The same bounded-menu compiler allows each player’s disqualification payoff to depend on the hidden initial draw. Subtract that disqualification utility from ordinary payoffs before checking the lower bound and deposit. The ledger implements the abstract joint configuration and settled-payoff law in the original units. |
| `Vegas.offered_raw_sequentialEquilibrium_preserved` | The same for programs in which players may also omit an action, including equilibria in which they withhold on purpose. The payoff after an omission is fixed but otherwise arbitrary. The private inputs are independent given the public ones, and those of a player that has failed do not matter to the payoffs of the others. The joint outcome/payoff law is preserved and nobody is charged. |
| `Vegas.SourceProgram.Setup.compileAbstractExtension_forfeit` | Source-prefix graph clients preserve abstract ε-Nash equilibrium with independent bindings and reveals concurrent, for every abstract extension that attempts every reveal and every public scheduler of any dependency choice retaining the required barriers. The complete source-configuration/payoff law is preserved, with no disqualifications or failed reveals; private inputs may be correlated. |
| `Vegas.ledger_compileAbstractExtension_distribution` | Under a timely builder, effective-opening source-prefix clients preserve the full source-configuration/payoff law of every abstract extension with independent bindings and reveals concurrent. Supported runs terminate without disqualifications or failed reveals. No equilibrium, finite binding catalogue, finite initial support, premise on attempts or utility bounds is required. |
| `Vegas.ledger_compileAbstractExtension_isεNash_iff` | For the same clients and dependency choices, an abstract profile is an ε-Nash equilibrium exactly when its clients are one against arbitrary raw ledger policies, for the same payoffs, whenever a player that failed a reveal receives at most its payoff in every completed play from the same initial state with no failed reveal. Payoffs are bounded. The converse needs no such condition on failures. |
| `Vegas.ledger_compileAbstractExtension_implements` | For every `RevealRelaxedOrdered` dependency choice, including concurrent independent bindings and reveals, first-turn effective-opening source-prefix clients of every supplied abstract extension preserve the same ε-Nash error against arbitrary raw ledger policies. The actual full terminal configuration of the ledger and forfeited payoff vector have the abstract joint law; supported runs terminate without disqualifications or failed reveals. The theorem assumes well formedness, finite players, finite binding types and initial support, the utility-spread forfeit bound, and a timely builder. It needs no premise on source attempts, independent-prior, audit or deposit premise. |
| `Vegas.abstract_raw_programPayouts_preserved` | Every supplied compilation and its exact ledger clients retain executable receipts jointly with initial inputs, typed terminal state and public results. |
| `Vegas.Ledger.MessageBounds.onePacket_raw_sequentialEquilibrium` | Extension from the one-permitted-packet game to the bounded raw response menu of the same ledger application and builder, for normalization-invariant utilities, authentic count-evidence coverage and deposits covering the legal-history payoff spread. |

The sequential-equilibrium theorems need neither complete pending visibility nor independent
inclusion jobs for different messages. Their substantive hypotheses include
timely activations, protected inclusion and completion on every legal raw
history; finite source and ledger branching; bounded utility and the stated
failure payoff; and conditional audit observation/delivery coverage. They are
theorems for ideal authenticated commitments and specified builders.
They do not themselves implement signatures, cryptography or an EVM backend.

The [open-problems guide](docs/sequential-se-open-problems.md) states the exact
boundaries and the next questions. The [two-player instance](VegasExamples/OddsEvens/Ledger.lean)
uses the [shared periodic ledger](Vegas/Ledger/Periodic/Completion.lean), whose
clock, activation, receipt and completion proofs exercise actual ledger
premises on the builder.

The [two-player Odds–Evens instance](docs/sequential-se-instances.md) combines
positive latency with imperfect evidence capture and delivery on the same
ledger. Its fair source equilibrium, exact joint law, expected
payoff of 100 per player, and funding scope are checked.

The [concurrent Odds–Evens application](VegasExamples/OddsEvens/ConcurrentLedger.lean)
uses the combined binding/reveal relaxation, full pending observation and the
same periodic builder. Its compiled clients preserve fair Nash play and the
complete configuration/payoff law against arbitrary ledger policies.
The [bounded private-values auction](VegasExamples/Auction/BoundedPrivateValueAuctionSequential.lean)
has a truthful abstract sequential equilibrium for every prior. Its
[concrete ledger compilation](VegasExamples/Auction/BoundedAuctionLedger.lean) uses
independent uniform values, full pending observation for players and a funded
finite raw menu, preserving the full law and expected utility 8/7 per bidder.
Its [periodic builder](Vegas/Ledger/Periodic/Delivery.lean) processes the
packets delivered at each block cutoff. The calendar schedules activations
separately from inclusion. A
[fixed public builder](VegasExamples/Auction/BoundedAuctionRoster.lean) gives each ready
event one activation and realizes truthful play for every joint
valuation prior.

## Language and compiler

Programs are finite, straight-line typed descriptions of public samples,
owner-private commitments, guarded reveals and terminal payouts. The abstract
game is the analysis view in which commitments and reveals succeed. Disqualifications are absorbing: a disqualified player stays inactive at later
instructions. The graph and ledger retain this absorbing rule.
See [source semantics](docs/source-semantics.md).

The compiler lowers source instructions to a typed dataflow graph. Its
information-preserving compilation adds total program order: every public graph
scheduler then produces the same event plan
(`Vegas.toProgramOrderGraph_policyPlan_eq`). The full-source law and Nash
correspondence results use that program-order graph. Composable binding and reveal
relaxations permit real scheduling choices. Prescribed source-prefix clients
preserve abstract Nash equilibrium under both relaxations on the graph and the
ledger. The [ledger capstone](Vegas/Game/Concurrent/Correspondence.lean) retains the same
Nash error, the joint law of the full terminal configuration of the ledger and forfeited payoff,
and clean terminal play for every abstract extension.
See the [dependency design](docs/event-graph-dependencies.md).
Source execution and the ledger
share absorbing disqualifications; the ledger mechanically
completes instructions of owners who are disqualified.
There is no API compatibility requirement.

The [direct ledger compiler laws](Vegas/Game/Ledger/FirstTurnCompletion.lean)
preserve every total observation of the joint typed terminal state and public
record of disqualifications under actual sequential clients, for every source profile.
They compare those clients with canonical execution of the compiled graph,
under a timely builder whose bounds fit the deadlines. No finite wire catalogue,
equilibrium or audit premise is required. The
[bounded-menu compiler laws](Vegas/Game/Client/Correctness.lean) realize this
observation on the program-order graph. Dependency choices and activation
conditions have separate APIs; the full-source ledger compiler uses the
program-order graph directly. Generic graph results and their regressions also
cover less restrictive dependencies.
[Operational refinement](Vegas/Ledger/Execution/Refinement.lean) separately covers
arbitrary raw responses. The [compiler guide](docs/compiler-correctness.md)
records their hypotheses.

The [uniform semantic client compiler](docs/semantic-client-compiler.md) takes
an abstract equilibrium and a certified specification, and returns an SE
assessment of the finite bounded raw-menu game plus ledger clients realizing
it. Deviations outside that menu are not covered. Catalogue coverage requires
finite binding/publication value types, including initial binding inputs;
finite strategy support over an unbounded bid type is insufficient. Ordinary
clients support arbitrary specified finitely branching pending observations; ledger clients have
the same run when no pending data is delivered. Equilibrium completion uses
classical choice. Supplied executable rational decision rows compile to
[exact ledger response samplers](Vegas/Game/Client/Rational.lean) for both clients.

Checked late-leak examples delimit preservation and show sufficient payoff
conditions in their stated finite games. Their impossibility conclusions do
not extend automatically to every ledger or compiler. The small auction and
payout examples distinguish the declared transfer law from truthful incentives.

## Working on the core

`import Vegas` brings in the language, the compiler, the ledger and the theorems. The worked
examples are a separate library, `import VegasExamples`. The default build covers both.

Start with the [documentation index](docs/README.md), [module ownership](docs/module-architecture.md)
and [open problems](docs/sequential-se-open-problems.md). Search the owning
modules and inspect signatures with `python lean-defs.py` before adding machinery.

The [research archive](docs/archives.md) preserves the broader concurrent work,
proof experiments and earlier design documents at fixed revisions, with a
restart guide. With concurrent events, sequential equilibria need not survive
compilation: in two example programs a timely builder leaves the ledger no
sequential equilibrium with the results of the program. Which further
conditions on late packets, leaks and payoffs suffice is open.
The [concurrent-commitment guide](docs/concurrent-commitment-preservation.md)
describes the checked graph and ledger Nash results and their observation scope.

## Build and validate

The GameTheory foundation is a separately managed Lake package. The pinned
toolchain and manifest determine dependencies, and Lake fetches them into
`.lake/packages`. The pinned foundation revision is
[`c797e9bc296a7c7f7e8b956e8db07b4ad706d802`](https://github.com/elazarg/GameTheory/tree/c797e9bc296a7c7f7e8b956e8db07b4ad706d802).
[Strategic compilation](docs/strategic-implementation.md) uses the opt-in
GameTheory compilation modules for static and sequential games.
Run:

```powershell
lake --wfail build
python scripts/check-paper-audit.py
python scripts/check-module-boundaries.py
python scripts/check-lean-options.py
python scripts/check-doc-references.py
python -m unittest discover -s scripts -p 'test_*.py'
python -m unittest scripts.paper_audit_tests
```

Required Lean options are centralized in `lakefile.toml`. The strict build rejects
compiler and Lake warnings, including cached diagnostics. Source policy rejects
admissions, axiom declarations and trust escapes.
The [script guide](scripts/README.md) explains the structural checks and inventories.

Released under the [MIT license](LICENSE).
