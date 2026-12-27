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
leaving a trace. The [archive](archives.md) lists the deleted results and the last
commit that has them.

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

The files of every layer are in folders by subject. The entry file of a layer, such as
[Vegas/Ledger.lean](../Vegas/Ledger.lean), lists the folders, and a folder imports only
folders above it in the list. Folders do not appear in the names of declarations.

This step comes last because it touches almost every file.

**Done when** each of these ideas has one name, and a reader who knows the paper
finds the owner of a statement by its folder.

## 4. One proof for each theorem, with a short statement

Steps 1 to 3 leave repeated passages inside proofs, and statements that spell out
what a definition could name.

* An approximate version of a theorem follows from the exact one and a bound on the
  change. It does not repeat the exact proof. Clients that defer are an example: they
  are close to clients that act at their first turn, so
  [the exact correspondence](../Vegas/Game/Nash/Unrestricted.lean) gives theirs.
* A theorem for a response menu follows from the one for every ledger policy
  ([Menu](../Vegas/Game/Nash/Menu.lean)).
* Play in which everybody follows the rules and play against a deviating client share
  their lemmas. So the lemmas on
  [runs of commitments](../Vegas/Ledger/Concurrent/BindingRun.lean) let some players
  play anything.
* The hypotheses that several theorems share are one structure, for example
  [`Vegas.HonestPrefix`](../Vegas/Ledger/Concurrent/HonestPrefix.lean) and
  [`Vegas.RevealStart`](../Vegas/Ledger/Concurrent/PublicationSurvival.lean).
* The game, its clients, its payoffs and its settlement have names on
  [`Vegas.LedgerSetup`](../Vegas/Game/Ledger/Setup.lean), and statements use them.
* [Paper.lean](../Paper.lean) keeps its statements spelled out, because a reader checks
  them there.

**Done when** no passage of twenty lines or more occurs twice, except in examples that
are meant to be read alone.

## At every checkpoint

* The strict build, the boundary and documentation checks and the paper audit pass.
  [Validation commands](../scripts/README.md).
* The names and types in [Paper.lean](../Paper.lean) are preserved. When a pin is
  renamed, the manuscript changes in the same step.
* Moved files, their imports and the documents change together.
* A new theorem or a changed hypothesis is a research step of its own.

`python3 scripts/proof-inventory.py --window 8 --output ephemeral/inventory`
lists modules, proof lengths and repeated passages.
