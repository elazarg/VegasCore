# A language of clients with holes

The client of the one-packet game is defined in Lean
(`GameTheory.Protocol.InformationModel.Delivery.client`). The rest is a design, and nothing in it is formalized
unless a theorem is named. "By hand" marks an argument that is not checked in Lean, and "guess" marks a
claim without a complete argument.

A client is the strategy that a player runs on the ledger. The design describes one kind of client
for the whole [tower](tower-roadmap.md). It says what each action of the program becomes at each
step, and it keeps the choices that the compiler cannot compute in a few named holes.

## The behaviour of a player

The behaviour of a player is the program as this player sees it.

| Instruction of the program | Behaviour of its owner | Behaviour of the others |
| --- | --- | --- |
| sample `x` | | `see x` |
| commit `x` | `choose x` | `wait x` |
| reveal `x` | `open x` | `see x` |

In [the program whose decisions late messages change](../VegasExamples/DroppedOpening.lean),
Alice has committed to a bit before the first instruction:

```
Alice:  open bit . wait bet . see bet . done
Bob:    see bit . choose bet . open bet . done
```

A client of the program puts a decision rule at each `choose` and `open`. A rule maps what the player
sees to a distribution over its choices. This level exists: `Vegas.SourceProgram.BehavioralPolicy` is
a type that is computed from the program, with one rule for each instruction of the player.

## Where the rules apply

A rule answers what the program shows. On the ledger a player also sees situations that the program does not
have, so the client first needs to know whether its rules are made for what it sees. It can test only
this: everything it has seen and done, called its *input*. It cannot test whether somebody has broken the
rules, because a forbidden packet may still be invisible to it.

| Input of the player | What the client does |
| --- | --- |
| It also arises in a play in which everyone follows the program, though perhaps late (`GameTheory.Protocol.InformationModel.Delivery.Asked`). | the rule of the program, sent as described below |
| Otherwise, it arises in the one-packet game. | `?unplanned` |
| It does not arise there, even if the player's own submissions are normalized. | `?violation` |

This is how the ledger equilibrium is built. The rules hold exactly at the inputs of the first row
(`GameTheory.Protocol.InformationModel.Delivery.Plays`), and the equilibrium of the one-packet game is
extended to the other inputs of the raw ledger
(`Vegas.Ledger.MessageBounds.ExtendsOnePacketAssessment.decodeProfile_eq`).

**The third row does not prove an offence.** The one-packet game is bounded: it has finitely many handle numbers,
for example. If the others keep to these bounds, an input of the third row arises only after a packet
that the count audit forbids. Without the bounds, a player can commit with a handle number that the
one-packet game does not have. The count audit permits this packet, and the others see an input of the third row.

What counts as following the program depends on the program. If players may omit actions, a failure is an
omission, and the rules cover it. If everyone has to act, then every input that shows a failure is unplanned.

**The view of the program is not enough there.** Bob gets a reward if his answer says Alice's bit. Alice
opens late, Bob sees the opening while it is pending, and it expires. For the program Alice has failed,
and Bob's view of it is the same for both bits. But in every sequential equilibrium his answer says the
bit (`Vegas.Examples.DroppedOpening.answer_reads_expired_opening`). Nobody has sent a forbidden
packet, and Bob has missed no chance. So `?unplanned` has to read everything the player sees. For
programs with omissions, the preservation theorem excludes such payoffs: what a failed player
knew must not matter to the others.

## What an action becomes

At an input of the first row, the client does the same thing whenever it is activated:

```
if it is not my turn, or I have sent:  silence
else:
    draw when to send                  now at a first chance, ?late after that
    if now: draw the choice by the rule of the program
            omission: silence for the rest of the turn
            choice:   send the packet that carries it
```

Each step of the tower adds one hole.

| Step adds | `choose` and `open` become | Hole | What the hole may read |
| --- | --- | --- | --- |
| late messages | at each chance, send now or wait | `?late`: when and how to send after a missed chance | the traffic it has seen, its own earlier turns, and the value it is about to open |
| failures the program does not have | | `?unplanned`: everything after such a failure | everything the player sees |
| raw ledger | a packet with a handle, and a certificate if it opens | `?violation`: everything at an input that the one-packet game does not have | everything the player sees |

The last column is the type of the hole. For `?late` it says something: the hole does not read the
other private values of the player (`GameTheory.Protocol.InformationModel.Delivery.Follows`, where the
hole is called `lottery` and its argument is `Vegas.TurnKey`).

A client that omits an action remembers this for the rest of the turn. A behavioral strategy has no
such memory, so in Lean it draws from the conditional distribution instead
(`GameTheory.Protocol.InformationModel.Delivery.decide`).

## Following a behaviour

A client of the one-packet game sends at most one packet for each of its own actions. The raw ledger
allows every client. Within the bounds of the one-packet game, the audit punishes exactly the difference: a
response that the bounded raw ledger offers and the one-packet game does not, up to renamed handles, sends a
packet that the count audit forbids (`Vegas.Ledger.MessageBounds.onePacket_extra`). So the audit checks the
shape of a client at run time. It does not check the rules: a commitment that cannot be opened is permitted.
It does not check the bounds either.

## The clients we have

The three kinds of client in the paper are this client with different fillings.

| Client | First chance | `?late` | `?unplanned` and `?violation` |
| --- | --- | --- | --- |
| prompt, for Nash equilibrium | now | silence | go on with the program |
| deferring | a lottery | a lottery | go on with the program |
| for sequential equilibrium | now | some filling exists | some filling exists |

To go on with the program means to apply its rules, with any answers to failures, wherever it is the player's
turn. This client does not have to know in which row of the first table its input is.

For two of them this is checked, in program order. The two theorems do not say equally much.

* **For sequential equilibrium.** The whole strategy of the one-packet game is this client
  (`GameTheory.Protocol.InformationModel.Delivery.Follows.eq_client`). The strategy itself fills `?unplanned`. So
  the theorem says that the equilibrium which the proof constructs has this form. It does not compute the
  filling, and it does not say that another filling works.
* **Prompt.** The policy that decides at its first turn for an event sends what this client sends, with silence for
  `?late`, at every input of the first row (`Vegas.compiledTurnPolicy_eq_client`). This holds whether or not
  players may omit actions. The input need not be reached by the given strategies, so it also holds
  after another player has deviated. The theorem says nothing about the other rows. To replace the policy by
  the client, one also has to give a filling there and compare the runs in which one player deviates.

The present definition (`Vegas.Ledger.clientPolicy`) has two more clauses.

* The client is silent after it has itself done something that it would not do. Until then it sends what this
  client sends (`Vegas.compiledClient_eq_client`). After that the two differ: this client goes on with the
  program at its next action. The results are the same without the clause
  (`Vegas.Ledger.clientPolicy_roundsFrom`), also if another player deviates
  (`Vegas.compiledClient_deviation_roundsFrom`).
* The client is silent if its packet could miss the deadline. At a first turn under a timely builder
  this never happens (`Vegas.Ledger.inclusionFitsDeadline_of_unrecalled_turn`). For a deferring client it
  can happen, so there the clause has to stay.

## Theorems to aim for

1. **Sequential equilibrium.** For every sequential equilibrium of the program, some filling of the
   holes makes the clients a sequential equilibrium of the ledger that keeps decisions and beliefs.
   Under the hypotheses of the present theorems, this is what their proofs construct. New in the
   statement: the clients are written out, and `?late` reads only what the table says.
2. **The holes do not matter if everyone runs a prompt client.** By hand, for a timely builder: everyone sends or
   omits at a first chance, nobody breaks the rules, and a player that has omitted an action stays silent.
   For play that follows the rules, `Vegas.Paper.firstTurn_history_laws` already gives the
   distribution of histories. For deferring clients this is false: they use `?late` although nobody deviates.
3. **Nash equilibrium.** Suppose that a player who fails gets a fixed payoff, and that nobody prefers it. Then the
   prompt clients of a Nash equilibrium of the program form a Nash equilibrium of the one-packet game for
   *every* filling of `?late` and `?unplanned`. Checked (`Vegas.LedgerSetup.isεNash_client`), and if everyone has
   to act in the program, the converse as well (`Vegas.LedgerSetup.isεNash_client_iff_intended`). If one player
   deviates, the others still send at their first chance, so `?late` makes no difference. They reach
   `?unplanned` only after the deviator has failed, and then its payoff is fixed
   (`GameTheory.Protocol.InformationModel.Delivery.Laws.deviation_value`). The theorem holds for ε-equilibria too.
4. **Nash equilibrium on the bounded raw ledger.** Under a funded count audit, the same for every filling of
   `?violation`. Checked (`Vegas.LedgerSetup.isεNash_rawClient`). Within the bounds, a player leaves the one-packet
   game only with a forbidden packet. The packet stays in the traffic, so its sender is charged whatever the others
   do then, and the expected charge is at least what it can gain
   (`Vegas.Ledger.MessageBounds.onePacket_raw_isεNash`). In Lean, `?violation` reads everything the player sees,
   except which of several submissions with the same effect it has made.

**Without the bounds, the fourth claim is false.** By hand, in Odds–Evens with the fair equilibrium: let `?violation` be
silence. Even commits with a handle number that the one-packet game does not have. The ledger accepts the packet,
and the count audit permits it. Odd is now at an input of the third row, keeps silent and times out. Even opens and
wins 200 for certain, instead of 100 on average. Nobody is charged, so no deposit helps. The Nash theorem
of the paper is not affected (`Vegas.Paper.audited_ledger_nash_iff`): its clients go on with the program, and its
audit is another one, which forbids this handle. So against arbitrary deviations the clients keep going on with the
program.

So the two notions of equilibrium differ only in the holes. For Nash equilibrium every filling works within the
bounds. For sequential equilibrium one has to exist, and here the hypotheses about private inputs and late messages
are used. Going on with the program is then not always right. After a violation this can depend on the audit, as the
[Odds–Evens client](ledger-client-correctness.md) shows by hand.

## What can be executed

The clients that go on with the program can be executed if the rules of the given strategy can. For the others
there are four questions.

* **Which row applies?** The rows are defined by the histories of the game, so they depend on the builder
  and on what leaks. A finite game has a finite table of its inputs. A better test is not known.
* **Omissions.** A private flag for an omitted action is enough for play. The behavioral strategy in Lean needs
  more: after a prompt first chance it has to decide whether the rule omits with probability exactly
  zero (`GameTheory.Protocol.InformationModel.Delivery.ready`). A program that can only draw from the rule
  cannot decide this, but it can be read from a finite table with exact entries. The flag also does not say what to do
  after a past that the client itself would never have produced.
* **`?late`** is open. Guess: for a builder and a leak rule with finite rational tables, a
  program can fill it. Sending is worth the probability of success times a gain that is not
  negative, so the player only looks for the best time to send. What is missing: its belief about
  hidden traffic could depend on when the others sent late packets.
* **`?unplanned` and `?violation`** have to be chosen together with the beliefs. No countable set of programs is
  enough for every audit (`Vegas.Paper.offPath_audit_outside_client_code`). That example uses forbidden packets.

## What it would replace

A client definition that stands next to the present ones is not worth having. Done means, in program order:

* `Vegas.Ledger.turnPolicy` and `Vegas.Ledger.clientPolicy` are instances of the
  one client, or are gone;
* `Vegas.honestChoice` is the client at a first chance;
* the callers of the old definitions meet the hypotheses of the new ones, for example
  `Vegas.Ledger.MessageBounds.CoversOutputValues`, where the Nash theorems ask only for the values of bindings
  and of initial states;
* for prompt clients, the speech clause of `Vegas.AssessmentFidelity` follows from the client's definition;
* the paper has one definition of a client in place of two;
* the parts of the [compiler note](semantic-client-compiler.md) and the [note on a handwritten
  client](ledger-client-correctness.md) that describe clients are merged into this page.

There is an obstacle. The theorems about concurrent events use `Vegas.Ledger.turnPolicy` too, and the first table
above is defined only for games in which one player moves at a time. So what the definitions
share has to be the behaviour at a turn, and not the table.

## Order of work

1. *Done.* Define the client for the one-packet game: the rule where it applies, and a hole for everything else.
   Show that the equilibrium that the present proof constructs is an instance.
2. *Done.* Show that the prompt Nash client is an instance as well. Equal play is not enough: it has to agree for
   every deviation of one player. It does, wherever the rules apply. The present definition also falls silent
   after the player's own mistake, but this never changes what happens when another player deviates.
3. *Done.* Prove theorems 3 and 4. Beyond the message bounds the clients go on with the program, as now.
4. Restate the two theorems about sequential equilibrium with the client.
5. Delete the old definitions. Until then they stay as they are.
6. Change the paper.
