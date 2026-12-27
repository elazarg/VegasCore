# Plan for the codebase

Give each semantic operation and each reusable proof one owner, and name things
as the paper names them. A step counts as done only when the code it replaces is
gone. The [module guide](module-architecture.md) says who owns what, and the
[module review](module-review.md) says why a result without a caller is kept.

## 1. Remove what nothing uses

The roots are the paper file, the tools, the examples, the tests of code that is
still in use, and the results that these documents cite. A declaration that none
of them reaches is deleted. The exceptions are simplification lemmas and instances
whose statement concerns live definitions only, because tactics use them without
leaving a trace. Retired code stays available at the revision named in the
[archive](archives.md).

**Done when** `python3 scripts/report-unreached.py --check-review` has no
unreviewed entry, and no declaration is outside the roots above.

## 2. One statement for one step of the ledger

Nash equilibrium is preserved by two chains of proofs. One is for ledgers that
follow the order of the program, and one for ledgers on which independent
commitments and reveals are concurrent.

* In program order a deviation on the ledger has *the same* law of results as some
  deviation in the program
  ([readout](../Vegas/Game/Nash/DeviationReadout.lean)).
* With concurrency the deviating player only does *no better* than some deviation
  in the program
  ([correspondence](../Vegas/Game/Concurrent/Correspondence.lean)). An equality of
  laws is not available, by a hand argument: a player may see later reveals of the
  others and then withhold its own.

So neither statement contains the other. Both chains follow the ledger from one
completed event to the next, and in each case (a commitment, a reveal, a random
draw) they show the same facts: which program point has been reached, what the
deviating player has seen, and what the event does to both.

The concurrent proof has one statement of this step,
[`BoundedAt`](../Vegas/Game/Concurrent/Deviation/Boundary.lean), with its hypotheses in
one structure, `Vegas.ClientDeviation`. A random draw, a run of reveals and a run of
commitments are its three cases. What the ledger does to one event or one run of
events is stated for any event graph, in `Vegas/Ledger`, and both chains use it from
there. What a player sees of a run of events is
[one theorem](../Vegas/Ledger/View/Run.lean). Its cases are the runs of commitments
and of reveals in the concurrent proof, and
[a single event](../Vegas/Ledger/View/Event.lean) in the proof for program order.

**Done when** the three cases are instances of one statement, both chains use the
shared part, and no fact about one event is proved apart from the fact about a run.

## 3. Names and folders

Use the words of the paper: a player is *disqualified*, the *ledger* and its
*clients*, the *builder*, the *program* and its *game*. Two words of the code differ
from the paper's. A *source* program is the program, and an *intended* strategy is a
strategy of its game; the *source* game also lets players omit actions, which the
paper calls the game with disqualification.

The files of the [ledger](../Vegas/Ledger.lean) and of the [games](../Vegas/Game.lean)
are in folders by subject. Each of the two entry files lists its folders, and a folder
imports only folders above it in the list. Folders do not appear in the names of
declarations.

This step comes last because it touches almost every file.

**Done when** each of these ideas has one name, and a reader who knows the paper
finds the owner of a statement by its folder.

## At every checkpoint

* The strict build, the boundary and documentation checks and the paper audit pass.
  [Validation commands](../scripts/README.md).
* The names and types in [Paper.lean](../Paper.lean) are preserved. When a pin is
  renamed, the manuscript changes in the same step.
* Moved files, their imports and the documents change together.
* A new theorem or a changed hypothesis is a research step of its own.

`python3 scripts/proof-inventory.py --window 8 --output ephemeral/inventory`
lists modules, proof lengths and repeated passages.
