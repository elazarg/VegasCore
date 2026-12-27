# Clients with a filling

A client is the strategy that a player runs on the ledger. There is one definition of a client for the
whole [tower](tower-roadmap.md). It says what each action of the program becomes at each
step. The choices that the compiler cannot compute are a parameter of the client, its *filling*. The results differ
only in the filling.

"By hand" marks an argument that is not checked in Lean, and "guess" marks a
claim without a complete argument.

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

A strategy of the program puts a decision rule at each `choose` and `open`. A rule maps what the player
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

Each step of the tower adds one part to the filling.

| Step adds | `choose` and `open` become | Part of the filling | What this part may read |
| --- | --- | --- | --- |
| late messages | at each chance, send now or wait | `?late`: when and how to send after a missed chance | the traffic it has seen, its own earlier turns, and the value it is about to open |
| failures the program does not have | | `?unplanned`: everything after such a failure | everything the player sees |
| raw ledger | a packet with a handle, and a certificate if it opens | `?violation`: everything at an input that the one-packet game does not have | everything the player sees |

The last column is the type of the part. For `?late` it says something: this part does not read the
other private values of the player (`GameTheory.Protocol.InformationModel.Delivery.Follows`, where it
is called `lottery` and its argument is `Vegas.TurnKey`).

A client that omits an action remembers this for the rest of the turn. A behavioral strategy has no
such memory, so in Lean it draws from the conditional distribution instead
(`GameTheory.Protocol.InformationModel.Delivery.decide`).

## The definition in Lean

| Game | Definition |
| --- | --- |
| one-packet game | `GameTheory.Protocol.InformationModel.Delivery.client`, a function of the strategy, `?late` and `?unplanned` |
| bounded raw ledger | `Vegas.rawClient`, a function of the strategy and of the whole filling (`Vegas.ClientFilling`) |
| ledger with every possible packet | `Vegas.compiledClient`, with a fixed filling: silence for `?late`, and go on with the program for the other two |

To go on with the program means to apply its rules, with any answers to failures, wherever it is the player's
turn. This client does not have to know in which row of the first table its input is, so it can be defined
without a bound on the packets. In the one-packet game it is a client with these fillings
(`Vegas.restrict_compiledClient_eq_client`), also after another player has deviated.

The rules are the same for concurrent events, but there the first table is not defined, because it needs a game
in which one player moves at a time. What the definitions share is the behaviour at a turn
(`Vegas.Ledger.turnPolicy`), and the clients of the concurrent theorems use it with the prefix
translation of the strategy (`Vegas.prefixClients`).

## Following a behaviour

A client of the one-packet game sends at most one packet for each of its own actions. The raw ledger
allows every client. Within the bounds of the one-packet game, the audit punishes exactly the difference: a
response that the bounded raw ledger offers and the one-packet game does not, after normalizing private submission aliases, sends a
packet that the count audit forbids (`Vegas.Ledger.MessageBounds.onePacket_extra`). So the audit checks the
shape of a client at run time. It does not check the rules: a commitment that cannot be opened is permitted.
It does not check the bounds either.

## The clients we have

| Client | First chance | `?late` | `?unplanned` and `?violation` |
| --- | --- | --- | --- |
| for Nash equilibrium (`Vegas.compiledClient`) | now | silence | go on with the program |
| for sequential equilibrium | now | some filling exists | some filling exists |
| deferring | a lottery | a lottery | go on with the program |

A deferring client is the only one that breaks a rule, since it may let its first chance pass. It has one more
clause: it is silent if its packet could miss the deadline. At a first turn under a timely builder
this never happens (`Vegas.Ledger.inclusionFitsDeadline_of_unrecalled_turn`).

## Which fillings work

| Claim | Filling | Theorem |
| --- | --- | --- |
| the clients have the results and payoffs of the program | every | `Vegas.Paper.every_filling_faithful` |
| a Nash equilibrium of the program stays one | every, on the bounded raw ledger with a funded count audit | `Vegas.Paper.nash_every_filling` |
| a sequential equilibrium of the program stays one | some, chosen together with the beliefs | `Vegas.Paper.clients_keep_decisions_and_beliefs` |

1. **Sequential equilibrium: some filling works.** For every sequential equilibrium of the program, the ledger has
   a sequential equilibrium that consists of clients of its strategies and keeps its beliefs
   (`Vegas.ClientCompilation.strategy_eq_client`,
   `Vegas.ClientCompilation.keeps_decisions_and_beliefs`). If players may omit actions, the same holds under the
   hypotheses about private inputs (`Vegas.offered_raw_sequentialEquilibrium_preserved`). The proof does not
   compute the filling, and it does not say that another one works.
2. **If nobody deviates, the filling does not matter.** Everyone sends or omits at a first chance, nobody breaks the
   rules, and a player that has omitted an action stays silent
   (`GameTheory.Protocol.InformationModel.Delivery.Laws.runBehavioral_client`). So on the bounded raw ledger the
   results and settled payoffs are those of the program for every filling, and the audit charges nobody
   (`Vegas.LedgerSetup.rawClient_settlement`). If players may omit actions, the private inputs have to be
   independent for this. The clients of a sequential
   equilibrium and those of the Nash theorem have the same distribution of histories
   (`Vegas.Paper.firstTurn_history_laws`). For deferring clients this is false: they use `?late` although nobody
   deviates.
3. **Nash equilibrium: every filling works**, if a player who fails gets a fixed payoff. If one player
   deviates, the others still send at their first chance, so `?late` makes no difference. They reach
   `?unplanned` only after the deviator has failed, and then its payoff is fixed
   (`GameTheory.Protocol.InformationModel.Delivery.Laws.deviation_value`). The theorem depends on the program.
   * *Everyone has to act, and nobody prefers to fail.* A profile is a Nash equilibrium of the program if and only if
     its clients are one of the one-packet game (`Vegas.LedgerSetup.isεNash_client_iff_abstract`).
   * *Players may omit actions.* The theorem (`Vegas.LedgerSetup.isεNash_client`) does not start from an arbitrary Nash
     equilibrium of this program. The profile has to extend to a Nash equilibrium of the larger game with disqualification, in which players
     may also bind values that must fail. In addition, private inputs have to be independent, and those of a failed
     player irrelevant to the payoffs of the others.
4. **The same on the bounded raw ledger**, under a funded count audit
   (`Vegas.LedgerSetup.isεNash_rawClient`, `Vegas.Paper.nash_every_filling`). Within the bounds, a player leaves
   the one-packet game only with a forbidden packet. The packet stays in the traffic, so whatever the others do then,
   the audit collects with at least the guaranteed probability. It may miss the packet, but the expected charge is at least what
   the sender can gain
   (`Vegas.Ledger.MessageBounds.onePacket_raw_isεNash`). In Lean, `?violation` reads everything the player sees,
   except which of several submissions with the same effect it has made.

**Without the bounds, the fourth claim is false.** By hand, in Odds–Evens with the fair equilibrium: let `?violation` be
silence. Even commits with a handle number that the one-packet game does not have. The ledger accepts the packet,
and the count audit permits it. Odd is now at an input of the third row, keeps silent and times out. Even opens and
wins 200 for certain, instead of 100 on average. Nobody is charged, so no deposit helps. The Nash theorem
of the paper is not affected (`Vegas.Paper.audited_ledger_nash_iff`): its clients go on with the program, and its
audit is another one, which forbids this handle.

So for Nash equilibrium the filling is free within the bounds, and beyond them the clients should go on with the
program. For sequential equilibrium the filling has to be chosen well, and here the hypotheses about private inputs
and late messages are used. Going on with the program is then not always right. After a violation this can depend on
the audit, as the [Odds–Evens client](ledger-client-correctness.md) shows by hand.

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
