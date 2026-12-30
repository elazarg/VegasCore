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
rules (`Vegas.Paper.abstract_raw_sequentialEquilibrium_preserved`). Its proof is
a composition of two steps of the tower. The same two steps cover equilibria in which
players withhold on purpose, for independent private inputs and payoffs
that ignore the inputs of failed players
(`Vegas.Paper.withholding_sequentialEquilibrium_preserved`). Both theorems keep decisions, beliefs
and results.

### The proof of the paper's theorem

| From | To | Theorem |
| --- | --- | --- |
| the program | the one-packet game | [delivered games](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery.lean), applied to the [one-packet game](../Vegas/Game/OnePacket/Delivery.lean) |
| the one-packet game | the raw ledger | the [count audit](../Vegas/Game/OnePacket/Raw/Extension.lean) deters every other packet |

In the [composition proof](../Vegas/Game/Client/Implementation.lean),
`Vegas.ClientSpec.preserves_to_onePacket` produces a particular one-packet
equilibrium. `Vegas.LedgerSpec.preserves_of_onePacket` extends that very
assessment. `Vegas.ClientSpec.preserves` keeps it as evidence for the
decisions, beliefs and settled continuations of the resulting raw clients.
The joint observation includes the complete terminal configuration and payoffs.

For rule-following play the initial draw may correlate private information.
The delivery step needs no message catalogue for the private inputs. The
belief statement concerns the relevant turns before the player sends a packet
for the open event. For intentional withholding,
`Vegas.LedgerSpec.preserves_omissions_to_onePacket` supplies the first step.
It allows disqualifications on supported play and uses the same audit step.

### What could limit it

For equilibria that include withholding, the late-message step needs independent private
inputs, a fixed payoff after a failure, and payoffs that do not depend on the inputs of a player
that has failed. Where a program or its ledger does not provide these, the tower covers only play
that follows the rules.

## The steps

"Programs" are source programs, and "one packet" is their one-packet game on the ledger.

| Step adds | Condition | What it keeps | Programs | One packet |
| --- | --- | --- | --- | --- |
| omitting and withholding | nobody prefers to fail | results, and decisions and beliefs as long as nobody has failed | checked, with a forfeit as large as the payoff range or a fixed payoff after a failure | included in the next row |
| late messages that can be lost, and seeing pending messages | independent private inputs, a fixed payoff after a failure, and inputs of a failed player that no other payoff depends on; none of these if everyone follows the rules | results, decisions, and beliefs about what still matters | not needed | checked |
| forbidden packets | a funded audit | play, up to renamed packets | not needed | checked, from any equilibrium of the game above it |

The checked entries for programs are
`Vegas.SourceProgram.Setup.withholding_sequentialEquilibrium_preserved` and
`Vegas.Paper.abstract_forfeit_sequentialEquilibrium_preserved`. Those for the one-packet game are
`Vegas.offered_onePacket_sequentialEquilibrium_preserved`,
`Vegas.Paper.abstract_onePacket_preservation` and `Vegas.Paper.funded_onePacket_lift`.

The game above the last step is the paper's one-packet game, so the last two rows compose
(`Vegas.offered_raw_sequentialEquilibrium_preserved`).

With a fixed payoff after a failure, the first row ends at the game with which the second one
starts, so all three rows compose. Odds–Evens is an instance
(`Vegas.Examples.OddsEvensRaw.fair_withholding_equilibrium_exists`). In this game a player commits
to a value that its guard accepts, or omits the commitment. If a guard accepts nothing, the player
can only omit, also in the game in which everyone follows the rules. This does not happen in a
well-formed program. So the smaller game's choices are always among the larger one's, and every
failure is public at once.

The version with a forfeit ends at a larger game, in which a player may also commit to a value that
its guard rejects. Such a failure stays hidden until the value is opened. The second row does not
start from that game.

Seeing pending messages adds information and no new actions. On its own it changes
nothing, because it matters only for a message that is lost later. So it is one step
with late messages.

## What is settled

These results restrict the design of every later step.

* **Late messages can cost decisions and results** if the conditions on private information do not
  hold. A program whose private inputs are independent loses decisions if a payoff depends on what
  a failed player knew (`Vegas.Examples.DroppedOpening.not_preserved`). An abstract game that
  violates both conditions loses results (`Vegas.LateDrop.exists_result_lost`).
* **Under these conditions they cost neither.** Decisions and beliefs are kept at every turn, also
  after a failure (`Vegas.delivery_fidelity`). The belief about what a failed player kept to itself
  can change, and no payoff that is still open depends on it.
* **A forfeit is not a fixed payoff.** A forfeit is deducted from what the player
  would have received. The late-message step assumes that a failed player's whole
  payoff is fixed, which is what the paper calls a disqualification utility. The difference matters on the ledger with visible
  pending messages. In one program, every forfeit is defeated by some reward and
  inclusion probability, for all large enough deposits
  (`Vegas.Examples.LateOpeningLedger.no_uniform_ledger_forfeit`).

## Route

The order is by risk first and then by dependency. Each item says when it is done.

### 1. Late and pending messages for play that follows the rules (done)

These two operations have to be added together. The points below are hand
arguments, except where a theorem is named.

* The events of a program are totally ordered
  (`Vegas.SourceProgram.Setup.programOrderGraph_total`), so nothing else is ready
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
nobody prefers to fail and that a message sent at the first turn arrives. The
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

[`GameTheory.Protocol.InformationModel.Delivery.Laws.preserves`](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery/Implementation.lean)
combines `Delivery.Laws.exists_sequentialEquilibrium` and `Delivery.Laws.terminal_map`
using one target assessment. [The client proof](../Vegas/Game/Client/Implementation.lean)
composes that implementation with the funded extension to the raw menu.
It covers any finite number of late chances. The one-packet game of a program is a
delivered game (`Vegas.delivery_laws`), and a failure costs what the theorem asks
(`Vegas.delivery_stakes`). The preservation theorem follows
(`Vegas.abstract_onePacket_sequentialEquilibrium_preserved`).

The theorem also covers programs in which players may omit their choices, which item 2 uses.

### 2. Late and pending messages for equilibria with withholding (done)

This step adds equilibria in which players omit actions on purpose. It uses the theorem of item 1.

**The class.** The private inputs satisfy the conditions of item 3, there are finitely many values,
and a player that failed gets a fixed payoff. The guards are arbitrary, and so is the rule for who sees pending
messages. The builder may read them.

**The argument.**

1. *What a failure does.* In item 1 a history stands for nothing once somebody has failed.
   Here the program goes on: a message that is lost has the effect of an omission. The
   player that failed has a fixed payoff, so it may as well be silent from then on.
2. *Late actions look like actions on time.* A player first draws its choice as in the program and
   then a time to send. At each chance it sends with the probability that this gives, if it has
   kept silent so far (`GameTheory.Protocol.InformationModel.Delivery.decision`). So a late
   action tells the others the same as one on time.
3. *What changes after a failure.* The others may believe something else than in the program
   about the player that failed, for example because they saw the lost message. This
   concerns only private data of a player that is out of the game. Beliefs are compared only in
   *what matters* of a program history, which leaves these data out
   (`GameTheory.Protocol.InformationModel.Delivery.Outline`). Because the inputs are independent,
   it does not change what they believe about anyone else, so they decide as in the program.
4. *Late actions are optimal.* An action sent late gives a mixture of its value and of the
   payoff after a failure, with weights that do not depend on the choice: a commitment
   hides its value, and at a disclosure there is only one value to send.

**One theorem for both.** The delivery theorem has one proof, and the program decides what a
failure does. If the program offers an omission, a lost message becomes that omission. If not, a
failure ends the comparison.

* Independence is one law, `mixes`. When a passage forgets something, the histories that still
  matter must keep their proportions. A delivery that forgets nothing satisfies it without
  independence, so the paper's theorem has no such condition.
* No law says that a choice that is sent never looks like an omission. So nothing is asked of
  guards. A rejected disclosure happens only after a player has left the rules.
* One step of the delivered game may cover several steps of the program. When a player has
  failed, the ledger completes the rest of its events at once, while the program still has a
  step for each of them, in which nobody decides anything
  (`GameTheory.Protocol.InformationModel.Outline.settle`).
* A player without a turn may still be asked to act, and it may be able to send something. The
  rules tell it to keep silent. This is optimal, because whoever could send something has a fixed
  payoff.

**The ledger.** The one-packet game delivers both programs, the one in which players may
omit actions and the one in which they may not (`Vegas.delivery_laws`). It is one instance with
one proof. What the two programs do differently is in `Vegas.ProgramOutline`.

* *The program that is delivered* (`Vegas.SourceProgram.Setup.offeredModel`). A player at each
  decision does what the program asks or, if this is allowed, omits it. A player can commit only
  to values that its guards accept. On the ledger it can still send other values. Then it has left
  the rules and ends with the payoff after a failure.
* *Where a history of the ledger stands* (`Vegas.place`). A state of a program determines its
  history (`Vegas.SourceProgram.Setup.state_injective`), so this is read from the ledger's state.
* *What the contract shows after a completion*
  (`Vegas.Ledger.State.Renewed.publicView`). The record of a delivery adds one
  hidden value to what the network shows, the one that the open event discloses
  (`Vegas.DeliveryRecord`).
* *What matters of a history*: what everyone sees, and what the players that have not failed know
  (`Vegas.RecordForm.Omissions.outline`). Leaving keeps the proportions that the law `mixes` asks for
  (`Vegas.RecordForm.Omissions.exists_share`).
* *Expiry.* An event that expires completes with a failure, and then the rest of that player's
  events do. The program reaches the same state by the omission and the forced steps after it.
* *Payoffs* (`Vegas.delivery_stakes`). A player that has failed, or that has left the rules and
  still owes an event, gets the disqualification utility whatever happens. If players may omit, nothing is
  assumed about how this compares with the payoffs of the program.

**The theorems.** Every sequential equilibrium of the program in which players may omit actions is
played with one packet per event, with the same decisions, beliefs, results and payoffs
(`Vegas.offered_onePacket_sequentialEquilibrium_preserved`). The audit deters every other packet,
so it is played on the raw ledger too (`Vegas.offered_raw_sequentialEquilibrium_preserved`). What
the ledger has to provide is stated apart from any comparison of payoffs (`Vegas.LedgerSpec`),
because only the theorem about rule-following play needs that nobody prefers to be excluded
(`Vegas.ClientSpec`). Odds–Evens is an instance
(`Vegas.Examples.OddsEvensRaw.withholding_equilibrium_preserved`).

*Limit:* the payoff after a failure has to be fixed, and the ledger pays a forfeit. The
theorem is about the disqualification payoff `Vegas.disqualificationBase`.

### 3. Independent private inputs (done)

Item 2 first asked for a known initial state. Now the inputs of the players may be drawn, under two
conditions. A known initial state satisfies both.

* *The inputs are independent, given the public ones*
  (`Vegas.SourceProgram.Setup.IndependentInputs`). Take two initial states with the same public
  part and exchange the private variables of one player. The two states that result are together as
  likely as the two before. Plays then have the same property
  (`Vegas.RecordForm.historyReachWeight_exchange`), and the rest of the argument uses only this.
* *The inputs of a player that has failed are irrelevant*
  (`Vegas.SourceProgram.Setup.FailedInputsIrrelevant`): no other payoff depends on them. This is
  exactly what the argument needs, because these inputs are left out of what matters. Private
  values are enough (`Vegas.SourceProgram.Setup.failedInputsIrrelevant_of_own`). A common value of
  which every player knows a part can violate it.

An auction with independent private values is an instance on the raw ledger
(`Vegas.Examples.BoundedAuctionLedger.withholding_equilibrium_preserved`).

*Are both conditions needed?* For decisions, the second one is. In a program that violates only this
condition, no sequential equilibrium of the one-packet game keeps the decisions
(`Vegas.Examples.DroppedOpening.not_preserved`). Alice publishes a committed bit, then Bob commits to
a bet and publishes it. Alice also has a private label, which is 0, 1 or 2 with equal probability.

* Alice gets 0 if she leaves. If she publishes, she loses 1 with label 0 and gains 1 otherwise. So in
  the program she leaves exactly with label 0 (`Vegas.Examples.DroppedOpening.alice_opens`).
* Bob can bet that the label is 0, or that it is not, or make no bet. A right bet pays 1, a wrong one
  -2, and no bet 0. If he fails, he gets -2. So in the program he bets on a good label after a
  publication, and on label 0 after a failure (`Vegas.Examples.DroppedOpening.bob_bets`).
* On the ledger, let Bob see a late opening while it is pending, and let it be included with a
  probability strictly between 0 and 1. Whether it is included says nothing about the label. So Bob
  believes the same about the label if it is included and if it is dropped
  (`Vegas.Examples.DroppedOpening.label_belief_eq`). The two bets together lose 1 with every label.
  So one of them loses in expectation, and Bob prefers not to bet.

Only Alice has private inputs, so they are independent. The ledger provides everything that the
theorem asks for.

If the label is also given to a third player without instructions, and Bob's payoff reads that copy,
then only the first condition fails. The argument is the same, but this variant is not checked in
Lean.

*Open:* whether results can be lost in a program, and whether they can be lost if only one condition
fails. The step loses results in an abstract game that violates both
(`Vegas.LateDrop.exists_result_lost`): the insider's private information is correlated with the
sender's, and the listener's payoff after a failure depends on the sender's type.

### 4. Removal (done)

The paper describes the new proof, and what served only the old one is deleted: the direct first
stage, the exchange of hidden values between histories, and the theorems about shared signals with
their example. The latter got around a condition on private information that the paper's theorem no
longer has. The tag `paper-2026-12-24` has all of it.

The paper also states what item 2 adds (`Vegas.Paper.withholding_sequentialEquilibrium_preserved`)
and what late messages can cost (`Vegas.Paper.droppedOpening_decisions_lost`,
`Vegas.Paper.lateDrop_result_lost`).

## Clients

A client language should descend the same steps. The question at each step is
which decisions of a client survive unchanged.

| Step adds | What happens to a client's decisions | Theorem |
| --- | --- | --- |
| omitting and withholding | kept, with their beliefs, at every turn at which nobody has failed; only the answers to a failure are new | `Vegas.SourceProgram.Setup.withholding_sequentialEquilibrium_preserved` |
| late and pending messages | kept, with their beliefs, at every turn; only when to speak after a missed chance is new | `Vegas.delivery_fidelity` |
| forbidden packets | kept, with their beliefs, up to renamed packets | `Vegas.AssessmentFidelity.raw` |

The first row says what a client of the smaller game lacks. A turn at which nobody has failed is a
turn of the smaller game (`Vegas.SourceProgram.Setup.exists_abstractSite`), because every failure is
public at once. So a client can be compiled by adding answers to failures and changing nothing
else. The theorem does not construct these answers: it shows that some exist.

For Nash equilibrium the clients compiled from a profile work all the way down if
nobody prefers to fail (`Vegas.Paper.audited_ledger_nash_iff`). For sequential equilibrium no countable client
language covers every audit (`Vegas.Paper.offPath_audit_outside_client_code`), so
the client side needs either a restricted class of audits or an approximate
statement.

**One statement for the last two rows.** `Vegas.AssessmentFidelity` says that a client on the
ledger keeps the decisions and beliefs of the program:

* Every decision of the program, also off the path, has a first turn on the ledger.
* At every turn for the decision, the client either keeps silent or says what the program's strategy
  says, with the same probabilities. At a first turn it surely speaks. What a packet says is read
  from the packet and the value submitted with it (`Vegas.spoken`). An omission is silence.
* At every turn for the decision, the client believes about the program what the player believes. If
  somebody has failed, this leaves out what the failed player kept to itself.

A turn for a decision is information at which the player is asked to act, has not yet sent a packet
for the open event, and sees what it sees at the decision (`Vegas.ProgramTurn`).

The statement holds for both programs. The clients compiled from an equilibrium of the program in
which everyone follows the rules satisfy it on the raw ledger
(`Vegas.ClientCompilation.keeps_decisions_and_beliefs`). So does an equilibrium of the raw ledger
that plays a given equilibrium of the program in which players may omit actions
(`Vegas.offered_raw_sequentialEquilibrium_preserved`). So the ledger adds to a client only when to
speak after a missed chance, how its packets look, and what to do after somebody has broken the
rules. If everyone has to act in the program, it also adds what to do after a failure. This may depend on
everything the player has seen, and not only on the program
(`Vegas.Examples.DroppedOpening.answer_reads_expired_opening`).

If a payoff depends on what a failed player knew, then a program can have decisions that no
equilibrium of the one-packet game keeps (`Vegas.Examples.DroppedOpening.not_preserved`). So a client
that is compiled decision by decision needs the second condition of item 3.

*One definition of a client.* All of these are [clients with a filling](client-language.md). The definition says what each action of
the program becomes at each step, and it names the choices that the compiler cannot compute. It is a function of the
strategy and of the filling, for the one-packet game
(`GameTheory.Protocol.InformationModel.Delivery.client`) and for the bounded raw ledger (`Vegas.rawClient`). The
sequential equilibria of the ledger consist of such clients (`Vegas.ClientCompilation.strategy_eq_client`), with a
filling that the proof chooses. Every filling gives the results and payoffs of the program
(`Vegas.LedgerSetup.rawClient_settlement`). For Nash equilibrium every filling works as well, if failures have a fixed payoff
(`Vegas.LedgerSetup.isεNash_client_iff_abstract`, `Vegas.LedgerSetup.isεNash_rawClient`; the
[guide](client-language.md) says what is needed if players may omit actions). The client of the Nash theorem is the
one that gives up after a missed chance (`Vegas.restrict_compiledClient_eq_client`).

## Beside the route

* **Concurrency.** Running independent events out of program order preserves Nash
  equilibrium (`Vegas.Paper.concurrent_ledger_nash_iff`). Sequential equilibrium
  is lost for some timely builders ([why](concurrent-sequential-equilibrium.md)). Of three
  small games that show it, two are checked on the ledger
  (`Vegas.Paper.waitingGame_results_lost`,
  `Vegas.Paper.guessingGame_results_apart`), and the third is argued by hand. In the second game a
  builder that leaves out one late packet with a small probability moves every sequential
  equilibrium at least one half away from the program.
  Which builders keep sequential equilibrium is open. The tower stays in program order until it
  reaches the ledger.
* **New equilibria.** No step says whether the added operation creates results
  that the smaller game did not have.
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
