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
a composition of two steps of the tower. The paper leaves open equilibria in which
players withhold on purpose. The same two steps now cover these too
(`Vegas.offered_raw_sequentialEquilibrium_preserved`), for a known initial state.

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
| general theorem, which mentions no ledger | none | 5,400 |

The statements differ from the tagged ones in three places:

* The theorem holds for every law of the initial draw, without a condition on private
  information.
* The first step does not assume that the message bounds cover the private inputs.
* The statement about beliefs covers only turns at which the player has not yet sent a
  packet for the open event. It used to cover later turns as well.

### What could limit it

For equilibria that include withholding, the late-message step needs independent private
information and a fixed payoff after a failure. Where a program or its ledger does not provide these, the tower covers only
play that follows the rules.

## The steps

"Programs" are source programs, and "one packet" is their one-packet game on the ledger.

| Step adds | Condition | What it keeps | Programs | One packet |
| --- | --- | --- | --- | --- |
| omitting and withholding | nobody prefers to fail | results, and play before a failure | checked, with a forfeit as large as the payoff range or a fixed payoff after a failure | included in the next row |
| late messages that can be lost, and seeing pending messages | independent private information, a fixed payoff after a failure | results | checked for the [class of item 4](#4-a-class-of-programs-done), for any finite number of late chances | checked, for a known initial state; if everyone follows the rules, for any |
| forbidden packets | a funded audit | play, up to renamed packets | not needed | checked, from any equilibrium of the game above it |

The checked entries for programs are
`Vegas.SourceProgram.Setup.intended_sequentialEquilibrium_preserved`,
`Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved` and
`Vegas.SourceProgram.Setup.Settles.results_subset`. Those for the one-packet game are
`Vegas.offered_onePacket_sequentialEquilibrium_preserved`,
`Vegas.Paper.intended_onePacket_preservation` and `Vegas.Paper.funded_onePacket_lift`.

The game above the last step is the paper's one-packet game, so the last two rows compose
(`Vegas.offered_raw_sequentialEquilibrium_preserved`).

The first row does not meet the second one exactly. It ends at the source game, in which a player
may also commit to a value that its guard rejects. The second row starts from the game without
such moves. If the guards accept everything, these are the same game. For equilibria in which
everyone follows the rules this gap does not matter, because the second row starts from them
directly.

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

### 1. One program as an abstract game (done)

The Odds–Evens program, in which a player may fail at each instruction, was matched with a
hand-made abstract game. Item 4 does this for a class of programs and replaced it.

One fact proved for this holds in general and is still used, the theorem about forced moves
(`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`).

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
with `GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_map` for the results.
It covers any finite number of late chances. The one-packet game of a program is a
delivered game (`Vegas.delivery_laws`), and a failure costs what the theorem asks
(`Vegas.delivery_stakes`). The preservation theorem follows
(`Vegas.intended_onePacket_sequentialEquilibrium_preserved`).

The theorem also covers programs in which players may omit their choices, which item 5 uses.

### 3. Late and pending messages for equilibria with withholding (done)

For play that follows the rules this is part of item 2. This item adds equilibria in which
players withhold on purpose.

**The theorem.** A *network* is a transformer of games. It takes a record game in which
players may fail at some turns, and gives the game in which actions travel as messages.
There is any finite number of chances to send, the time of sending is private, the network
includes messages at random, and the others may see pending messages. Every law of results
of a sequential equilibrium is kept
(`Vegas.RecordGame.Network.exists_same_outcome`).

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
  This is a part of item 5.

### 4. A class of programs (done)

The game of a program is itself a record game in which players may fail. So the theorem
about networks applies to the program directly.

**The class.** The initial state is known, there are finitely many values, and the guards
accept every value (`Vegas.SourceProgram.Setup.Elementary`). A player that failed gets a
payoff that depends only on what it did (`Vegas.SourceProgram.Setup.Settles`).

**How.** A state of the program splits into what everyone sees and what each player has done.
The first part becomes the public node, and the second the private records. An instruction
changes the public part and the record of its owner, by a law that depends on these two only.
A protocol with this property is in *record form*, and has the same results as its record
game (`Vegas.RecordForm.results_eq`). Draws and skipped events become moves with one option.

**Theorems.**

* Every network keeps every equilibrium result of the program
  (`Vegas.SourceProgram.Setup.Settles.results_subset`). The results include those of
  equilibria in which players fail on purpose.
* If the payoff after a failure is fixed and nobody prefers it, this also holds for the
  results of the program in which everyone follows the rules
  (`Vegas.SourceProgram.Setup.intended_results_kept`).

Odds–Evens is an instance ([network](../Vegas/Examples/OddsEvens/Network.lean)).

This replaced deadline games, the hand-made game of Odds–Evens and its comparison with the
program. The first step for record games is gone too. The theorem about programs that was
there already covers it, and it also keeps decisions and beliefs.

*Not covered:* guards that reject (item 5) and private inputs (item 6). The paper's theorem
about equilibria in which everyone follows the rules has neither restriction.

### 5. The one-packet game with withholding (removal left)

Item 4 ends at an abstract network, on which everyone or nobody sees a pending message.
On the ledger each player sees pending messages in its own way, the scheduler may read
them, and commitments use slots. So the one-packet game is not a program over such a
network. The route is to prove the step for the ledger directly, in the way of item 2: a
delivery theorem for the program in which players may omit actions. It replaces the
abstract network.

The argument (by hand):

1. *What a failure does.* In item 2 a history stands for nothing once somebody has failed.
   Here the program goes on: a message that is lost has the effect of an omission. The
   player that failed has a fixed payoff, so it may as well be silent from then on.
2. *Late actions look like actions on time.* A player chooses an action or an omission as in
   the program, and separately a time to send. So a late action tells the others the same
   as one on time. A player that has not sent yet may be late or may have chosen to omit.
   The probability of sending now depends on how likely it was to have waited so far.
3. *What changes after a failure.* The others may believe something else than in the program
   about the player that failed, for example because they saw the lost message. This
   concerns only private data of a player that is out of the game. If private data are
   independent, nobody else's decision depends on it.
4. *Late actions are optimal.* An action sent late gives a mixture of its value and of the
   payoff after a failure, with weights that do not depend on the choice: a commitment
   hides its value, and at a disclosure there is only one value to send.

*Guards that reject.* This step should also drop the condition that guards accept every
value, which is a serious restriction. The theorem about networks needs it because there a
move that is sent never looks like an omission
(`Vegas.RecordGame.Deadlines.act_ne_fail`), while a rejected disclosure does. The record form
of a program has no condition on guards (`Vegas.SourceProgram.Setup.recordForm`): a guard
reads public data and commitments of its own player, so an owner knows whether its
disclosure will be rejected. By hand: such a disclosure is an ordinary action that happens
to lead to the payoff after a failure, so points 2 and 4 hold for it as well. On the ledger the
others may see the rejected value, which is private data of a player that is out of the game,
as in point 3.

**The general theorem (done).** The delivery theorem of item 2 now covers programs in which
players may omit (`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`).
It is one theorem, and the program decides what a failure does. If the program offers an
omission, a lost message becomes that omission and the program goes on. If not, a failure ends
the comparison, as before. It follows points 1 to 4:

* A player that may omit first draws its choice and then a time to send. At each chance it
  sends with the probability that this gives, if it has kept silent so far
  (`GameTheory.Protocol.InformationModel.Delivery.decision`).
* Beliefs are compared only in *what matters* of a program history, which may leave out the
  private data of a player that is out
  (`GameTheory.Protocol.InformationModel.Delivery.Outline`).
* Independence is one law, `mixes`. When a passage forgets something, the histories that still
  matter must keep their proportions. A delivery that forgets nothing satisfies it without
  independence, so the paper's theorem has no such condition.
* No law says that a choice that is sent never looks like an omission. So the general theorem
  puts no condition on guards.
* One step of the delivered game may cover several steps of the program. When a player has
  failed, the ledger completes the rest of its events at once, while the program still has a
  step for each of them, in which nobody decides anything. The outline names these steps, and
  the comparison leaves them out
  (`GameTheory.Protocol.InformationModel.Outline.settle`). So a player that is out never has
  a turn.
* A player without a turn may still be asked to act, and it may be able to send something. The
  ledger, for example, lets a player send a packet for an event that has expired. The rules tell
  it to keep silent. This is optimal, because whoever could send something has a fixed payoff.

**The ledger (done).** The one-packet game delivers both programs, the one in which players may
omit actions and the one in which they may not (`Vegas.delivery_laws`). It is one instance with
one proof. What the two programs do differently is in `Vegas.ProgramOutline`.

* If players may omit, every sequential equilibrium of the program is played on the ledger, with
  the same results and payoffs (`Vegas.offered_onePacket_sequentialEquilibrium_preserved`). The
  guards and the rule for who sees pending messages are arbitrary. The initial state has to be
  known.
* If they may not, this is the paper's theorem, for any law of the initial state.

The parts are:

* *The program that is delivered* (`Vegas.SourceProgram.Setup.offeredModel`). A player at each
  decision does what the program asks or, if this is allowed, omits it. A player can commit only
  to values that its guards accept. On the ledger it can still send other values. Then it has left
  the rules and ends with the payoff after a failure.
* *Where a history of the ledger stands* (`Vegas.place`). A state of a program determines its
  history (`Vegas.SourceProgram.Setup.state_injective`), so this is read from the ledger's state.
* *What the contract shows after a completion*
  (`Vegas.EventGraphRuntime.State.Renewed.publicView`). The record of a delivery adds one
  hidden value to what the network shows, the one that the open event discloses
  (`Vegas.DeliveryRecord`).
* *What matters of a history*: what everyone sees, and what the players that have not failed know
  (`Vegas.RecordForm.Exits.outline`). Leaving keeps the proportions that the law `mixes` asks for
  (`Vegas.RecordForm.Exits.exists_share`).
* *Expiry.* An event that expires completes with a failure, and then the rest of that player's
  events do. The program reaches the same state by the omission and the forced steps after it.
* *Payoffs* (`Vegas.delivery_stakes`). A player that has failed, or that has left the rules and
  still owes an event, gets the exit payoff whatever happens. If players may omit, nothing is
  assumed about how this compares with the payoffs of the program.

**The composition (done).** The audit deters every other packet, so the equilibria are played on
the raw ledger too (`Vegas.offered_raw_sequentialEquilibrium_preserved`). What the ledger has to
provide is stated apart from any comparison of payoffs (`Vegas.LedgerSpec`), because only the
theorem about rule-following play needs that nobody prefers to be excluded (`Vegas.ClientSpec`).

**What is left.** The abstract network of item 3 can now be deleted, with the parts of item 4 that
serve only it. Odds–Evens has to move to the new theorem first.

*Done when* the abstract network is deleted.

*Risk:* the payoff after a failure has to be fixed, and the ledger pays a forfeit. The
theorem is about the disqualification payoff `Vegas.exclusionBase`, which the one-packet game
already has.

### 6. A larger class

*Independent private inputs.* A record game starts with fixed records. Its start has to
become a draw that is independent for each player. The players could make this draw by
forced moves, but then one draw of the program corresponds to several moves.

*Done when* `Vegas.SourceProgram.Setup.Elementary` asks for independent inputs in place of a
known initial state.

### 7. Removal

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

*Next:* state the first row as a theorem about clients of programs. It should follow from
`Vegas.SourceProgram.Setup.intended_sequentialEquilibrium_preserved`, which extends the
strategies without changing them. Not started.

## Beside the route

* **Concurrency.** Running independent events out of program order preserves Nash
  equilibrium (`Vegas.Paper.concurrent_ledger_nash_iff`). Sequential equilibrium
  is open. The tower stays in program order until it reaches the ledger.
* **New equilibria.** No step says whether the added operation creates results
  that the smaller game did not have. The passage from a program to its record game
  creates none.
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
