# A language of clients with holes

This is a design. Nothing in it is formalized unless a theorem is named. "By hand" marks an
argument that is not checked in Lean, and "guess" marks a claim without a complete argument.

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

In [the program whose decisions late messages change](../Vegas/Examples/DroppedOpening.lean),
Alice has committed to a bit before the first instruction:

```
Alice:  open bit . wait bet . see bet . done
Bob:    see bit . choose bet . open bet . done
```

A client of the program puts a decision rule at each `choose` and `open`. A rule maps what the player
sees to a distribution over its choices. This level exists: `Vegas.SourceProgram.BehavioralPolicy` is
a type that is computed from the program, with one rule for each instruction of the player.

## What an action becomes

On the ledger, a client does the same thing whenever it is activated:

```
if somebody has broken the rules:        ?violation
else if it is not my turn, or I have sent:  silence
else:
    draw when to send                    now at a first chance, ?late after that
    if now: draw the choice by the rule of the program
            omission: silence for the rest of the turn
            choice:   send the packet that carries it
```

Each step of the tower adds one part of this.

| Step adds | `choose` and `open` become | Hole | What the hole may read |
| --- | --- | --- | --- |
| omission | choose, or leave | `?failed`: the rules after somebody has failed | what the player sees of the program |
| late messages | at each chance, send now or wait | `?late`: when and how to send after a missed chance | the traffic it has seen, its own earlier turns, and the value it is about to open |
| raw ledger | a packet with a handle, and a certificate if it opens | `?violation`: everything after a forbidden packet | everything the player sees |

`?failed` is a hole only if the given strategy is one for play in which everyone follows the rules. A
strategy for the program with omissions already says what to do after a failure.

The last column is the type of the hole. For `?late` it says something: the hole does not read the
other private values of the player. This is how the ledger equilibrium is built
(`GameTheory.Protocol.InformationModel.Delivery.Follows`, where the hole is called `lottery` and its
argument is `Vegas.TurnKey`).

A client that omits an action remembers this for the rest of the turn. A behavioral strategy has no
such memory, so in Lean it draws from the conditional distribution instead
(`GameTheory.Protocol.InformationModel.Delivery.decide`).

## Following a behaviour

A client of the one-packet game follows its behaviour: it sends at most one packet for each of its
own actions. The raw ledger allows every client. The audit punishes exactly the difference: a
response that the raw ledger offers and the one-packet game does not, up to renamed handles, sends a
packet that the count audit forbids (`Vegas.EventGraphRuntime.MessageBounds.onePacket_extra`). So the
last step goes from typed to untyped clients, and the audit is a type check at run time.

## The clients we have

The three kinds of client in the paper are this client with different fillings.

| Client | First chance | `?late` | `?violation` | `?failed` |
| --- | --- | --- | --- | --- |
| for Nash equilibrium | now | silence | go on with the program | anything |
| deferring | a lottery | a lottery | go on with the program | anything |
| for sequential equilibrium | now | some filling exists | some filling exists | some filling exists |

Two details of the present definition (`Vegas.EventGraphRuntime.clientPolicy`) do not fit the
table, and neither matters for play.

* The client is silent after it has itself done something that it would not do. The results are the
  same without this clause (`Vegas.EventGraphRuntime.clientPolicy_roundsFrom`), also if another
  player deviates (`Vegas.sourceServiceClientPolicy_deviation_roundsFrom`).
* The client is silent if its packet could miss the deadline. At a first turn under a timely builder
  this never happens (`Vegas.EventGraphRuntime.inclusionFitsDeadline_of_unrecalled_turn`).

## Theorems to aim for

1. **Sequential equilibrium.** For every sequential equilibrium of the program, some filling of the
   holes makes the clients a sequential equilibrium of the ledger that keeps decisions and beliefs.
   Under the hypotheses of the present theorems, this is what their proofs construct. New in the
   statement: the clients are written out, and `?late` reads only what the table says.
2. **The holes do not matter if everyone runs a compiled client.** By hand: everyone sends or omits
   at a first chance, nobody breaks the rules, and a player that has omitted an action stays silent.
   For play that follows the rules, `Vegas.Paper.firstTurn_history_laws` already gives the
   distribution of histories.
3. **Nash equilibrium.** If nobody prefers to fail, the clients of a Nash equilibrium form a Nash
   equilibrium for *every* filling of `?late` and `?failed`. By hand: if one player deviates, the
   others still send at their first chance, so they never reach `?late`. For `?failed` this is the
   present theorem. `?violation` has to go on with the program if there is no audit. By hand: under
   a funded audit it can be anything, because a forbidden packet costs more than it can gain.

So the two notions of equilibrium differ only in the holes. For Nash equilibrium nearly every filling
works. For sequential equilibrium one has to exist, and here the hypotheses about private inputs and
late messages are used.

## What can be executed

Everything outside the holes can be executed if the rules of the given strategy can.

* **`?violation` cannot always be filled by a program.** No countable set of programs is enough for
  every audit (`Vegas.Paper.offPath_audit_outside_client_code`). That example uses forbidden packets.
* **`?late`** is an open question. Guess: for a builder and a leak rule with finite rational tables, a
  program can fill it. Sending is worth the probability of success times a gain that is not
  negative, so the player only looks for the best time to send. What is missing: its belief about
  hidden traffic could depend on when the others sent late packets.
* **`?failed`** is part of an equilibrium of the program with omissions. It is as hard as finding one.

## What it would replace

A client definition that stands next to the present ones is not worth having. Done means:

* `Vegas.EventGraphRuntime.turnPolicy` and `Vegas.EventGraphRuntime.clientPolicy` are instances of the
  one client, or are gone;
* `Vegas.honestChoice` is the client at a first chance;
* the speech clause of `Vegas.AssessmentFidelity` follows from the client's definition;
* the paper has one definition of a client in place of two;
* the parts of the [compiler note](semantic-client-compiler.md), the [note on ledger-reading
  clients](ledger-client-correctness.md) and the [scenarios](sequential-client-scenarios.md) that
  describe clients are merged into this page.

## Order of work

1. Define the client and its holes for the one-packet game, and prove that the present Nash client is
   an instance for play. If this fails, stop: the language would then be one more layer.
2. Restate the two theorems about sequential equilibrium with it.
3. Prove theorem 3, and delete the old definitions.
4. Change the paper.
