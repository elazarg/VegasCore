# Road map to the compilation tower

The goal is to go from a program's game to its ledger game in small steps, where
each step adds one kind of ledger operation and says what it preserves and why.
[Adding ledger operations one at a time](gradual-compilation.md) explains the
steps that are checked. This page tracks the whole route.

## Destination

For a stated class of programs, every law of results of a sequential equilibrium
of the program's game is one of the ledger game. The proof is a composition of
one theorem per step, and each condition appears at the step that needs it.

The paper has an end-to-end theorem for equilibria in which everyone follows the
rules (`Vegas.Paper.intended_raw_sequentialEquilibrium_preserved`). Its proof is now
a composition of two steps of the tower. What is missing are equilibria in which
players withhold on purpose. The paper leaves those open for sequential equilibrium.

### The proof of the paper's theorem

| From | To | Theorem |
| --- | --- | --- |
| the program | the one-packet game | [delivered games](../GameTheoryExtensions/Analysis/Protocol/Delivery.lean), applied to the [one-packet game](../Vegas/Game/OnePacket/Delivery.lean) |
| the one-packet game | the raw ledger | the [count audit](../Vegas/Game/OnePacket/Raw/Extension.lean) deters every other packet |

The first row replaces a proof that treated the ledger directly. It bounded the
influence of hidden deviations, exchanged hidden values between histories, and
compared incentives site by site, all on ledger histories. That proof is deleted; the
tag `paper-2026-12-24` has it.

| Lines of Lean | Direct proof | Delivery |
| --- | --- | --- |
| behind the paper's results, whole files | 282,000 | 201,000 |
| about the one-packet game | 80,000 | 14,500 |
| general theorem, which mentions no ledger | none | 3,000 |

The statements differ from the tagged ones in three places:

* The theorem holds for every law of the initial draw, without a condition on private
  information.
* The first step does not assume that the message bounds cover the private inputs.
* The statement about beliefs covers only turns at which the player has not yet sent a
  packet for the open event. It used to cover later turns as well.

### What could limit it

For equilibria that include withholding, the late-message step needs independent private
information and a fixed payoff after a failure, and pending messages that everyone or
nobody sees. Where a program or its ledger does not provide these, the tower covers only
play that follows the rules.

## The steps

"Deadline games" are the abstract model of the tower. "Programs" are compiled
source programs.

| Step adds | Condition | What it keeps | Deadline games | Programs |
| --- | --- | --- | --- | --- |
| omitting and withholding | nobody prefers to fail | results, and play before a failure | checked | checked, with a forfeit as large as the payoff range |
| late messages that can be lost, and seeing pending messages | independent private information, a fixed payoff after a failure | results | checked, for any finite number of late chances | checked for Odds–Evens through its deadline game; for all programs if everyone follows the rules |
| forbidden packets | a funded audit | play, up to renamed packets | not needed | checked, from any equilibrium of the game above it |

The checked entries are `Vegas.DeadlineGame.Deterrent.results_withhold`,
`Vegas.RecordGame.Network.exists_same_outcome`,
`Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved`,
`Vegas.Paper.intended_onePacket_preservation` and
`Vegas.Paper.funded_onePacket_lift`.

The game above the last step is the paper's one-packet game. So the missing part
of the tower lies between the game with disqualification and the one-packet
game, for equilibria that may include withholding.

Seeing pending messages adds information and no new actions. On its own it changes
nothing, because it matters only for a message that is lost later. So it is one step
with late messages.

## What is settled

These results restrict the design of every later step.

* **Forced moves do not matter.** Turns with one option can be added or removed
  without changing the results in sequential equilibrium
  (`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`). So the two
  levels of a step may differ in such turns.
* **Decisions and beliefs cannot be carried through the late-message step.** Only
  results can (`Vegas.LateDrop.exists_decisions_lost`).
* **Results can be lost there too** if private information is correlated and
  someone withholds on purpose (`Vegas.LateDrop.exists_result_lost`).
* **A forfeit is not a fixed payoff.** A forfeit is deducted from what the player
  would have received. The late-message step assumes that a failed player's whole
  payoff is fixed by its own completed actions, which is what the paper calls a
  disqualification utility. The difference matters on the ledger with visible
  pending messages. In one program, every forfeit is defeated by some reward and
  inclusion probability, for all large enough deposits
  (`Vegas.Examples.LateOpeningLedger.no_uniform_native_forfeit`).

## Route

The order is by risk first and then by dependency. Each item says when it is done.

### 1. One program as a deadline game (done)

The Odds–Evens program, in which a player may fail at each instruction, and
[its deadline game](../Vegas/Examples/DeadlineOddsEvens/Game.lean) have the same laws
of results in sequential equilibrium (`Vegas.DeadlineOddsEvens.program_results`).

The definitions disagreed in these places:

| Difference | How it is resolved |
| --- | --- |
| The program completes the events of a failed player by itself; a deadline game gives them to a third player | a skipped event now offers one action, so this move is forced too |
| The program starts with a silent draw of the initial state | the deadline game starts after it, which is allowed if only one initial state is possible |
| The program can offer a binding that cannot be opened | excluded by the admission rule |

Two facts proved for this hold in general: the theorem about forced moves
(`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`), and the fact
that a state of any source program determines its history
(`Vegas.SourceProgram.Setup.protocol_state_injective`).

### 2. Late and pending messages for play that follows the rules (done)

These two operations have to be added together. The points below are hand
arguments, except where a theorem is named.

* The events of a program are totally ordered
  (`Vegas.SourceProgram.Setup.informationGraph_total`), so nothing else is ready
  while a message is pending. Seeing it early matters only if it is lost later. So
  pending messages have no content without late messages.
* If late messages come first and are invisible, players can use them to correlate
  their play. Showing pending messages then changes that game.
* If everyone follows the rules, a ledger history is a history of the program
  together with a history of deliveries: when messages are sent, seen and included.
  Deliveries depend only on public data and on the value being opened. Sending at
  once is optimal in the delivery part.

So one theorem covers late messages, repeated chances and pending messages. It keeps
decisions and beliefs, and it needs no independence of private information.

**The theorem.** A *delivered game* is a game together with a *delivery process*. At
a history in which everyone followed the rules, the state is a pair: a history of the
program and a delivery record. An automatic step moves the record by a law that
depends on the record only. It may fail, or let the program make its next random
draw. A player whose turn it is picks a delivery option, and also a program action if
the option sends something. Whatever else a player can do makes it fail for sure.

The theorem says that every sequential equilibrium of the program is played by one of
the delivered game, with the same decisions, beliefs and results. It assumes that
nobody prefers to fail and that a message sent at the first opportunity arrives. The
argument has three parts:

1. *Beliefs factor.* The probability of a pair is the probability of the program
   history times a weight of the record. So at a player's turn, the belief about the
   program is the one the program's equilibrium has.
2. *Values factor.* An option is worth $e+(1-f)(v-e)$: $e$ is the payoff after a
   failure, $v\ge e$ the program's continuation value, and $f$ the probability that
   the option fails, which depends on the record only.
3. *One lottery serves all.* Players who see the same deliveries share one lottery
   over options, whatever else they know. If the lottery is best on average, it is
   best for each of them, because $f$ is the same for all and $v\ge e$.

Then a ledger only has to be shown to be such a game, one step at a time.

The theorem is
`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`,
with `GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_law` for the results.
It covers any finite number of late chances. The one-packet game of a program is a
delivered game (`Vegas.delivery_laws`), and a failure costs what the theorem asks
(`Vegas.delivery_stakes`). The preservation theorem follows
(`Vegas.intended_onePacket_sequentialEquilibrium_preserved`).

*Not covered:* the same step for equilibria in which players withhold on purpose. There
only results can be kept, and correlated information is known to break it
(`Vegas.LateDrop.exists_result_lost`).

### 3. Late and pending messages for equilibria with withholding (done)

For play that follows the rules this is part of item 2. This item adds equilibria in which
players withhold on purpose.

**The theorem.** A *network* is a transformer of games. It takes a record game in which
players may fail at some turns, and gives the game in which actions travel as messages.
There is any finite number of chances to send, the time of sending is private, the network
includes messages at random, and the others may see pending messages. Every law of results
of a sequential equilibrium is kept
(`Vegas.RecordGame.Network.exists_same_outcome`).

For Odds–Evens every law of results of the program is one of its deadline game over any
network (`Vegas.DeadlineOddsEvens.program_results_subset`).

This replaced the theorem for one late chance per event, which added the chances of one
event after the other. Two things in the plan turned out differently:

* Pending messages were thought to be a separate and doubtful step for these equilibria.
  They cost nothing, as long as a message shows at most what its action shows.
* The time of a late message can carry information only where the smaller game
  expected no failure. Play there is chosen again, so the types that separate in the
  late-opening ledger ([timing](../Vegas/Examples/LateOpeningLedger/TimingChoice.lean))
  are no obstacle. That game has a forfeit in place of a fixed payoff.

*Not covered:*

* Networks that show a pending message to some of the players only. A record game cannot
  express this, because it would make private records dependent.
* Inclusion that depends on the content of a message.
* The identification of a program's one-packet game with its own game over a network.
  This is now a part of item 5.

### 4. A class of programs (next)

Show that the game of a program is itself a record game in which players may fail. Then
both theorems about such games apply to the program directly.

**Plan.** A state of the program splits into what everyone sees and what each player keeps
to itself. The first part becomes the public node, and the second the private records. An
instruction changes the public part and the record of its owner, by a law that depends on
these two only. That is what a record game asks for. A state determines its history
(`Vegas.SourceProgram.Setup.protocol_state_injective`), so the public nodes form a tree.
Draws and skipped events become moves with one option, which do not matter.

This goes by recursion on the program and needs no list of stages. It is better than the
earlier plan, which first turned the program into a deadline game.

The class grows in this order:

1. Programs without private inputs and with guards that accept everything. A failed
   player's payoff depends on its own record only.
2. Independent private inputs. A record game starts with fixed records. Its start has to
   become a draw that is independent for each player.
3. Guards that can reject an opening. The player then fails although it acted. In a record
   game with deadlines a failure is always a choice, so the owner has to know in advance
   that its opening will be rejected.

*Done when* the first two steps of the table hold for these programs, as
corollaries of the theorems about record games.

*Replaces* [deadline games](../Vegas/Game/RecordGame/DeadlineGame.lean) and the files of
[the Odds–Evens example](../Vegas/Examples/DeadlineOddsEvens.lean). Odds–Evens becomes an
instance of the general theorem.

### 5. Composition

Join the result with the ledger. Two parts are needed:

* The one-packet game of a program is its record game over a network, up to forced
  moves. This holds at best for observation rules that show a pending message to everyone
  or to nobody.
* The checked step for forbidden packets starts from any equilibrium of the one-packet
  game, so it applies as it is.

For play that follows the rules the paper's theorem is such a composition. *Done when*
the same holds for equilibria that include withholding, for a stated class of
programs.

*Risk:* the late-message step needs a fixed payoff after a failure, and the ledger pays a
forfeit. The forfeit has to be replaced by a disqualification payoff in the one-packet
game, or the class has to be restricted to programs in which a failed player is paid
nothing anyway, as in Odds–Evens.

### 6. Removal

The direct first stage and the code that only it used are gone. *Done when* the
paper describes the new proof, and what served only the old one is deleted.

One such result is left, because the paper states it:
`Vegas.Paper.two_player_repair_retains_draw`, with its
[proof](../Vegas/Game/SplicePoint.lean). No other proof uses it.

The theorems about [shared signals](../Vegas/Game/SharedSignalImplementation.lean)
and the [example with correlated bits](../Vegas/Examples/CorrelatedInitialBits.lean)
go in this step too. They served to get around the condition on private information
that the paper's theorem no longer has.

## Clients

A client language should descend the same steps. The question at each step is
which decisions of a client survive unchanged.

| Step adds | What happens to a client's decisions |
| --- | --- |
| omitting and withholding | kept before any failure; only play after a failure is new |
| late and pending messages | may have to change where nobody expected a failure |
| forbidden packets | kept, up to renamed packets |

For Nash equilibrium the clients compiled from a profile work all the way down if
nobody prefers to fail (`Vegas.Paper.audited_ledger_nash_iff`). For sequential equilibrium no countable client
language covers every audit (`Vegas.Paper.offPath_audit_outside_client_code`), so
the client side needs either a restricted class of audits or an approximate
statement.

*Next:* state the first row as a theorem about clients of deadline games. It
should follow from `Vegas.RecordGame.Deadlines.exists_same_play`. Not started.

## Beside the route

* **Concurrency.** Running independent events out of program order preserves Nash
  equilibrium (`Vegas.Paper.concurrent_ledger_nash_iff`). Sequential equilibrium
  is open. The tower stays in program order until it reaches the ledger.
* **New equilibria.** No step says whether the added operation creates results
  that the smaller game did not have. The passage from the Odds–Evens program to
  its deadline game creates none.
* **Necessity.** It is open whether the first step needs that nobody prefers to
  fail, and whether the late-message step needs the fixed payoff when no pending
  message is shown.

## Keeping this page current

A commit that checks, refutes or reorders a step updates this page as well. "Checked"
means a Lean theorem that is named here. Anything else is marked as open, as a
hand argument or as a guess. A refuted item moves to "What is settled" with the
theorem that refutes it.

New code for the tower names what it will replace. If it replaces nothing, this
page says why it is needed. An item that has a replacement is not done until the
old code is deleted.
