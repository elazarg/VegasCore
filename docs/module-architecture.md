# Module guide

This guide says what each folder owns and where the main proofs run. It uses the
words of the paper, and so do the [names in the code](#names). A folder has an entry file of the same name,
such as `Vegas/Ledger/View.lean`, which says what the folder is about and imports its
files. A statement is owned by the folder of its subject.

## Names

The names in Lean use the vocabulary of the paper. The three games of a setup are the
[abstract game](../Vegas/Source/Abstract/Game.lean) `abstractModel`, the game with
omissions `omissionModel` beside it, and the
[game with disqualification](../Vegas/Source/Protocol/Setup.lean) `Setup.disqualificationModel`,
which takes an [admission rule](../Vegas/Source/Language/AdmissionRules.lean). These words differ:

| Paper | Lean | Why |
| --- | --- | --- |
| strategy | `Policy`, `BehavioralPolicy` | The game theory library calls it so. |
| distribution | also "law" | Shorter, and common in probability. |
| dependency graph | `EventGraph` | The name of the layer. |
| program | `SourceProgram`, and `source` in other names | The name of the layer. |
| initial state $\theta$ | also `parameter`, a function of it | Payoffs may depend on a part of the inputs only. |
| variable `x` after its reveal | a new variable of kind `publication` beside `x` | The state in Lean keeps the committed value, so its theorems also cover values that were never published. |
| information set | `InformationSite`, or an input of the player | A site is the information of a player at a decision, not a set of histories. |

## Layers

A layer may import only the layers above it.
[The boundary check](../scripts/check-module-boundaries.py) enforces this.

| Layer | What it owns |
| --- | --- |
| GameTheory | Probability, game forms, protocols, local deviations, belief consistency and equilibria. A separate package. |
| [GameTheory.Compilation](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Compilation.lean) | The implementation relation, profile translation, Nash preservation, approximation and composition. |
| [GameTheory.Analysis.Compilation](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation.lean) | Sequential implementation, delivery, observable charges, distance and disclosure obstructions. |
| [Interaction](../Interaction.lean) | A message network with pending packets, a builder and players who react to what they see. No program. |
| `Vegas.Foundation`, `Vegas.Expr` | Values, environments, disqualifications, and one concrete expression language. |
| [Vegas.Source](../Vegas/Source.lean) | Programs, their execution and their game. |
| [Vegas.EventGraph](../Vegas/EventGraph.lean) | Graphs of events with dependencies, and their execution under any public scheduler. |
| [Vegas.Compile](../Vegas/Compile.lean) | From a program to an event graph, and from graph states back to points of the program. |
| [Vegas.Ledger](../Vegas/Ledger.lean) | An event graph on the network: contract, builder, clients, audit. It does not know programs. |
| [Vegas.Game](../Vegas/Game.lean) | The theorems about games: equilibria of a program and equilibria on the ledger. |
| [VegasExamples](../VegasExamples.lean), `VegasTests` | Concrete programs, and checks of single definitions. |
| [Paper](../Paper.lean) | The statements of the paper, each followed by a check of its axioms. |
| [Tools](../Tools.lean) | Executable checkers. No proof library imports them. |

`Vegas.Compile` and `Vegas.Ledger` do not import each other. They meet in
`Vegas.Game`. The source, event graph and compiler can import the static
game theory foundations. They cannot import the analytic or compilation
modules. Both compilation roots are opt-in. In particular,
[realization plans](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Beliefs/RealizationPlan.lean),
[shared lotteries](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Decisions/SharedLotteries.lean)
and [finite certificates](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Finite.lean)
are available independently. The [compilation guide](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/docs/StrategicCompilation.md)
explains how to select the relation and its fidelity predicate.

## The program and its graph

| Folder | Subject |
| --- | --- |
| [Source/Language](../Vegas/Source/Language.lean) | Instructions, states and execution, and the [setup](../Vegas/Source/Language/Setup.lean) that fixes the inputs. There is one evaluator, `Vegas.SourceProgram.runFrom`. |
| [Source/Protocol](../Vegas/Source/Protocol.lean) | The [game of a program](../Vegas/Source/Protocol/Setup.lean) in which a player that fails is disqualified. |
| [Source/Choice](../Vegas/Source/Choice.lean) | Normal forms: choices that amount to the same. |
| [Source/Abstract](../Vegas/Source/Abstract.lean) | The [game that the author has in mind](../Vegas/Source/Abstract/Game.lean), in which nobody fails, the [check](../Vegas/Source/Abstract/WellFormedCheck.lean) that it always offers a value, the first departure from it, and the [forfeit](../Vegas/Source/Abstract/Forfeit.lean) of a disqualified player. |
| [EventGraph/Structure](../Vegas/EventGraph/Structure.lean), [Execution](../Vegas/EventGraph/Execution.lean) | Events, the order between them, and what completing an event does. |
| [EventGraph/Information](../Vegas/EventGraph/Information.lean) | What a player sees and remembers. |
| [EventGraph/Scheduler](../Vegas/EventGraph/Scheduler.lean) | Runs under a public scheduler, and when its choices do not matter. |
| [EventGraph/Relaxation](../Vegas/EventGraph/Relaxation.lean) | Which dependencies may be dropped. See the [guide](event-graph-dependencies.md). |
| [EventGraph/Canonical](../Vegas/EventGraph/Canonical.lean) | Runs in program order. |
| [EventGraph/Failure](../Vegas/EventGraph/Failure.lean) | What omitting and withholding can bring. |
| [EventGraph/Prefix](../Vegas/EventGraph/Prefix.lean) | Policies that see only what the program would show, on a graph that shows more. |
| [Compile/Lowering](../Vegas/Compile/Lowering.lean) | Instructions become events. |
| [Compile/State](../Vegas/Compile/State.lean), [Policy](../Vegas/Compile/Policy.lean), [Decoding](../Vegas/Compile/Decoding.lean) | States, views and policies in both directions, and the result that a state of the graph stands for. |
| [Compile/Correctness](../Vegas/Compile/Correctness.lean) | Program and graph have the same law of results, also when players deviate. |
| [Compile/Point](../Vegas/Compile/Point.lean) | The [point of the program](../Vegas/Compile/Point/Basic.lean) after some events, with the rest of the program and of the graph. |

The compiler first computes which event needs the result of which other event. It
then adds the order of the program, which keeps the time at which results and
disqualifications become public. In this graph one event is ready at a time.
The [compiler guide](compiler-correctness.md) lists the theorems.

## The ledger

The network is in `Interaction`, which knows no contract in particular.

| Folder | Subject |
| --- | --- |
| [Network](../Interaction/Network.lean) | The pool of pending packets, and what a player may see of it. |
| [Game](../Interaction/Game.lean) | One activation lets a player send at most one packet. Policies, and runs by rounds of the builder. |
| [Invariant](../Interaction/Invariant.lean), [Recall](../Interaction/Recall.lean), [Packet](../Interaction/Packet.lean) | What stays true in a run, what a player remembers, and the life of a packet. |
| [Policy](../Interaction/Policy.lean) | Policies built from other policies. |
| [Menu](../Interaction/Menu.lean), [Trace](../Interaction/Trace.lean) | Finite sets of responses, and how runs and legal histories correspond. |
| [Alias](../Interaction/Alias.lean) | Packets with the same effect. |
| [Audit](../Interaction/Audit.lean) | What a watcher can collect about signed packets. |
| [Equilibrium](../Interaction/Equilibrium.lean) | Decisions, subgames and continuations in an equilibrium. |
| [Commitment](../Interaction/Commitment.lean) | A study of commitments as an ideal object. |

A [state of the contract](../Vegas/Ledger/Contract/Basic.lean) contains the
configuration of the graph, the clock, the time at which each event became ready
and the accepted commitments. Everything below is in the namespace `Vegas.Ledger`.

| Folder | Subject |
| --- | --- |
| [Contract](../Vegas/Ledger/Contract.lean) | The contract alone: how it handles a packet, lets events expire and completes the events of disqualified players. |
| [Execution](../Vegas/Ledger/Execution.lean) | The contract on the network, under arbitrary players and builders. Every step is a path in the graph: [refinement](../Vegas/Ledger/Execution/Refinement.lean). |
| [Builder](../Vegas/Ledger/Builder.lean) | What a builder must do. A [timely](../Vegas/Ledger/Builder/Timely.lean) builder activates the owner of a ready event soon and includes its packet soon. |
| [Response](../Vegas/Ledger/Response.lean) | The packet that a player sends for a choice. |
| [Menu](../Vegas/Ledger/Menu.lean) | Finite sets of packets. |
| [Client](../Vegas/Ledger/Client.lean) | Policies on the ledger that play a policy of the graph. The first-turn client acts at its first chance. |
| [Event](../Vegas/Ledger/Event.lean) | The life of one event, until it is complete. |
| [View](../Vegas/Ledger/View.lean) | What a player sees of a round, an event, a run. |
| [Outcome](../Vegas/Ledger/Outcome.lean) | The law of the results from a state onward. |
| [ProgramOrder](../Vegas/Ledger/ProgramOrder.lean) | Runs in which one event is ready at a time. |
| [Concurrent](../Vegas/Ledger/Concurrent.lean) | Runs with several commitments or several reveals at once. |
| [Audit](../Vegas/Ledger/Audit.lean) | Charges for signed packets that break the rules. |
| [Roster](../Vegas/Ledger/Roster.lean), [Periodic](../Vegas/Ledger/Periodic.lean) | Two concrete timely builders. |

In a [roster](../Vegas/Ledger/Roster/Ready.lean) each event has one activation of its
owner, for any graph that keeps the program order. The
[periodic builder](../Vegas/Ledger/Periodic/Basic.lean) serves two players with at most
four events, in any order, under any rule for what players see of pending packets.

A player sees pending packets through an
[leak rule](../Interaction/Network/Basic.lean). The rule may depend on the pending
packets, the traffic so far and the clock. The theorems hold for every rule unless they say
otherwise.

## The games

| Folder | Subject |
| --- | --- |
| [Program](../Vegas/Game/Program.lean) | The game with disqualification keeps the equilibria of the abstract game. |
| [Graph](../Vegas/Game/Graph.lean) | The same for the game of the event graph, also when events are concurrent. |
| [Ledger](../Vegas/Game/Ledger.lean) | A compiled program on the ledger. [LedgerSetup](../Vegas/Game/Ledger/Setup.lean) collects the parameters: program, deadlines, builder, audit. |
| [Nash](../Vegas/Game/Nash.lean) | Nash equilibria on the ledger, in program order. |
| [Concurrent](../Vegas/Game/Concurrent.lean) | Nash equilibria on the ledger with concurrent events. |
| [RecordForm](../Vegas/Game/RecordForm.lean) | Games whose states split into a public part and one private part per player. |
| [Replay](../Vegas/Game/Replay.lean) | The point of the program behind a state of the ledger. |
| [OnePacket](../Vegas/Game/OnePacket.lean) | The game in which a player sends at most one packet, the canonical one. |
| [Client](../Vegas/Game/Client.lean) | Sequential equilibria on the ledger and the clients that play them. |

In [Ledger/Basic](../Vegas/Game/Ledger/Basic.lean) there are two groups of names.
`Vegas.ledgerApplication`, `Vegas.ledgerDeadlines` and `Vegas.ledgerInitialDistribution` are for any
graph that respects the reads of the program. `Vegas.application`, `Vegas.rankDeadlines` and
`Vegas.initialDistribution` are the same objects in program order.

## Path of the Nash theorems

*In program order.* The clients decide at their first turn for each event, and they give the
[law of the graph](../Vegas/Ledger/ProgramOrder/FirstTurn.lean). A
[deviating client](../Vegas/Ledger/ProgramOrder/Deviation.lean) has a policy in the graph
with the same law, provided the others open only values that will be accepted. The proof
goes event by event. An event of [another player](../Vegas/Ledger/ProgramOrder/ForeignEvent.lean)
shows the client what it shows in the program. An event that the client
[sees completely](../Vegas/Ledger/ProgramOrder/SeenEvent.lean) tells which action to copy.
[Game/Nash](../Vegas/Game/Nash/DeviationFinalState.lean) reads both laws in the program. The
result is a correspondence for
[all ledger policies](../Vegas/Game/Nash/Unrestricted.lean). It gives the one for the
[bounded raw ledger](../Vegas/Game/Nash/Menu.lean) and the one for the
[abstract game](../Vegas/Game/Nash/Abstract.lean). Clients that defer are close to first-turn
clients, which gives the approximate versions.

*With concurrent events.* The [graph result](../Vegas/Game/Graph/PrefixCorrespondence.lean)
lets independent commitments and reveals run together. It uses that a player
[gains nothing by withholding](../Vegas/EventGraph/Failure/Withholding.lean) if no result is
worse for it than a disqualification. On the ledger, clients that follow the
rules [have the outcomes of the graph](../Vegas/Ledger/Concurrent/HonestPlay.lean), and this gives
the [abstract law](../Vegas/Game/Concurrent/OutcomeDistribution.lean). The proof goes phase by
phase, and a [phase](../Vegas/Ledger/Concurrent/HonestPrefix.lean) starts when the events before
it are complete. A
[deviating client](../Vegas/Game/Concurrent/Deviation.lean) gains no more than a player of
the program can. That proof goes backward through the program, with one theorem for a random
draw, one for a run of reveals and one for a run of commitments. In a run of commitments it
draws the values of the other players in advance, since the ledger may order the commitments
differently. In a run of reveals the ledger can only leave the graph by
[disqualifying the client](../Vegas/Ledger/Concurrent/PublicationSurvival.lean), which the client
pays for. Together they give the
[correspondence](../Vegas/Game/Concurrent/Correspondence.lean).

Both paths use the same theorem on what a player
[sees of a run](../Vegas/Ledger/View/Run.lean) when the others follow different profiles.

## Path of the sequential equilibrium theorem

1. [Delivery.Laws.preserves](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery/Implementation.lean)
   replaces an immediate choice by opportunities to transmit it. The
   [delivery laws](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery/Basic.lean), payoff
   conditions and matching reports ensure that one target equilibrium preserves
   the reported law and prescribed decisions and beliefs.
2. The one-packet game [satisfies its laws](../Vegas/Game/OnePacket/Delivery/Laws.lean), and a
   failure [costs enough](../Vegas/Game/OnePacket/Delivery/Payoffs.lean). This covers the
   program as written and the one in which players may
   [omit their actions](../Vegas/Game/RecordForm/Withholding.lean).
3. The audit makes every other packet unprofitable, so the equilibrium
   [extends to the raw ledger](../Vegas/Game/OnePacket/Raw/Extension.lean).
4. [ClientSpec.preserves](../Vegas/Game/Client/Implementation.lean) composes
   `preserves_to_onePacket` with `LedgerSpec.preserves_of_onePacket`. The same
   one-packet assessment witnesses both passes. Its equilibrium proof and the
   audit extension give settled continuation correctness. For the source with
   omissions, [SequentialEquilibrium](../Vegas/Game/Client/SequentialEquilibrium.lean)
   composes `LedgerSpec.preserves_omissions_to_onePacket` with the same audit pass.

The result keeps more than the outcome. The strategies on the ledger are
[clients](client-language.md) of those of the program. At each decision of the program a
[client](../Vegas/Game/Client/AssessmentFidelity.lean) decides with the same probabilities and
holds the same beliefs. The [client compiler](semantic-client-compiler.md) selects such an
assessment for every equilibrium of the program.
[Rational](../Vegas/Game/Client/Rational.lean) runs clients whose probabilities are given as
fractions.

What fails with concurrent events is the subject of
[a separate guide](concurrent-sequential-equilibrium.md). The
[road map](tower-roadmap.md) lists the steps from program to ledger, one ledger operation at
a time.

## Where to look before adding something

| You want to | Start with |
| --- | --- |
| state that a translation keeps equilibria, or that none can | [ImplementationProblem](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Compilation/Implementation.lean) and [its guide](strategic-implementation.md) |
| compare the payoffs of two games with different moves | [UtilityComparison](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Core/UtilityComparison.lean), [CoupledContinuations](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Decisions/CoupledContinuations.lean) |
| carry a sequential equilibrium from one game to another | [Delivery](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery.lean), or [SequentialIncentiveTransfer](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/SequentialIncentiveTransfer.lean) if both games have the same decisions |
| prove a property of every state of a run | [Interaction/Invariant](../Interaction/Invariant.lean) |
| say what a player sees | [Ledger/View](../Vegas/Ledger/View.lean) |
| relate a state of the ledger to the program | [Game/Replay](../Vegas/Game/Replay.lean) |
| study an audit without assuming a compiler | [ClientGame](../Vegas/Game/Client/Specification.lean) |
| state a finite example | [the instance guide](sequential-se-instances.md) |

`python lean-defs.py FILE` prints the signatures of a file. Results that nothing else uses are
listed with their reasons in the [review of standalone modules](module-review.md).

## Examples

| Folder | What it shows |
| --- | --- |
| [OddsEvens](../VegasExamples/OddsEvens.lean) | The running example of the paper, on the raw ledger and with concurrent events, with an executable client. |
| [Coordination](../VegasExamples/Coordination.lean) | Two players who want to match, and the deposit that this needs. |
| [Auction](../VegasExamples/Auction.lean) | Truthful bids in an auction with finitely many bids, on the ledger, for every law of the valuations. |
| [TwoGuests](../VegasExamples/TwoGuests.lean) | A Monty Hall game with two guests, whose guard involves several reveals. |
| [ProgramPayouts](../VegasExamples/ProgramPayouts.lean) | Payouts computed by the program and paid on the ledger. |
| [OffPathAudit](../VegasExamples/OffPathAudit.lean) | An equilibrium that no clients with rational probabilities play faithfully. |
| [LateOpeningLedger](../VegasExamples/LateOpeningLedger.lean) | A late opening that others see before it counts. A deposit prevents it. |
| [LateLeak](../VegasExamples/LateLeak.lean) | The same problem as a small game, with exact bounds. |
| [LateDrop](../VegasExamples/LateDrop.lean) | A late message that may be dropped removes an equilibrium. |
| [DroppedOpening](../VegasExamples/DroppedOpening.lean) | A compiled program that loses the decisions of every equilibrium, because one condition fails. |
| [WaitingGame](../VegasExamples/WaitingGame.lean), [GuessingGame](../VegasExamples/GuessingGame.lean) | With concurrent events the ledger loses results of sequential equilibria. |
| [CoalitionPrediction](../VegasExamples/CoalitionPrediction.lean) | On the ledger two players together take from a third what the program secures for it. |

[ConcurrentRevealOrderDistribution](../VegasExamples/ConcurrentRevealOrderDistribution.lean)
shows that the order of two independent reveals can change the law of the result.
