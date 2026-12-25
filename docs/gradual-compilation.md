# Adding ledger operations one at a time

The compiler correctness proof goes from the program to the ledger in two steps. The
ledger [delivers](../GameTheoryExtensions/Analysis/Protocol/Delivery.lean) the choices
of the program in packets, and an [audit](../Vegas/Game/OnePacket/Raw/Extension.lean)
deters all other packets. The first step assumes that everyone follows the rules. This
note considers finer steps, which also cover players who break them. Every intermediate
game would run on the same states, histories and observations, and only the menus would
grow: one more kind of ledger operation at each step, down to the ledger's full menu. An
operation that a game does not offer stays expressible, so a strategy of a smaller game
is a strategy of a larger one.

| Added to the menu | What it can cost | Status |
| --- | --- | --- |
| omit, bind an unopenable value, withhold | disqualification | checked for programs |
| wait and send late, where a message can be dropped | a failure nobody can attribute | checked for programs if everyone follows the rules, and for a class of programs in which players may withhold on purpose, see below |
| send forbidden packets | the funded audit | checked for programs |
| repeat a packet under another name | nothing | checked for programs |

The [road map](tower-roadmap.md) lists the steps that are still missing.

What the network shows to a player is a parameter of every game in the list. It
is not an operation that one step adds.

## The step that adds late messages

This step cannot preserve every sequential equilibrium. The reason is a belief,
and it does not need anyone to see a pending or dropped message.

Suppose nobody is supposed to open late. In the smaller game a failure and a
late success are unrelated events, and a late success is impossible. A
sequential equilibrium may pick any belief about who caused an unexplained
failure. In the larger game a player who waited by mistake and wants to open
sends the opening late. The ledger includes it with probability $q$ whoever sent
it. So the odds between two types of sender are the same after a dropped opening
as after a late success. The belief after the success decides whether waiting
pays, so it is constrained, and the same constraint now applies after the
failure. A threat that rests on blaming one type for a failure can stop being
credible.

[LateDrop](../Vegas/Examples/LateDrop/Game.lean) is a three-player game with
this structure. It is an abstract game with one late turn, not a compiled
program. Here a failure pays the sender zero, opening pays 1, and a guess after a
success pays it 3. The following is checked in Lean for $1/3<q<1$.

* The odds are equal in every consistent assessment of the larger game
  (`Vegas.LateDrop.dropped_odds`).
* If the types that want to open do so on time and get the safe answer, the
  listener never punishes a failure in an equilibrium of the larger game
  (`Vegas.LateDrop.IsEquilibrium.review_excused`).
* The smaller game has a sequential equilibrium in which it always would
  (`Vegas.LateDrop.exists_punishing`).

There are two consequences.

* **The decisions can be lost even when nobody fails.** Suppose every type wants
  to open. No sequential equilibrium of the larger game keeps the punishing
  equilibrium's decisions at the information sets of the smaller game. Another
  equilibrium of the larger game has the same law of results
  (`Vegas.LateDrop.exists_decisions_lost`).
* **The law of results can be lost when someone fails on purpose.** Suppose one
  type prefers to withhold, and the insider's private information reveals this
  type. Then no sequential equilibrium of the larger game has the punishing
  equilibrium's law of results (`Vegas.LateDrop.exists_result_lost`).

The second example does not contradict the preservation theorem of the paper.
That theorem allows correlated private inputs, but it starts from an equilibrium in
which every player follows the rules. In the example a player withholds in play.

## When the step does preserve results

The step preserves every law of results if two conditions hold. Private records
are independent given public information, and a failure gives its owner a fixed
payoff. The equilibrium of the smaller game may include intentional failures.

A [record game](../Vegas/Game/RecordGame/Basic.lean) builds in the first
condition. Play moves through a finite public tree, and each player also has a
private record. A move can change the public node and the mover's own record. Its
probabilities depend only on the node, that record and the action. Private
draws, commitments, openings, silence and public draws all have this form.
Showing something to some of the other players only does not.

In a [record game with deadlines](../Vegas/Game/RecordGame/Deadlines.lean) a player
may fail at some of its turns. Everyone sees the failure. The player then never moves
again, and its payoff depends on its own record only.

A [network](../Vegas/Game/RecordGame/Network/Basic.lean) turns such a game into another
record game. In the first game an action takes effect at once. In the second a player
sends it as a message:

* At each turn with a deadline the player has several chances to send, as many as the
  network allows. If nothing was included by the last chance, the player has failed.
* At each chance a pending message is included with some probability. It can depend on the
  public history, on the time of sending and on the current time. The one assumption is
  that a message sent at the first chance surely arrives by the deadline.
* The time of sending is private. Everyone sees when a message is included.
* The others may see something of a pending message, up to everything that its
  inclusion will show. A lost message may have been seen.

**Theorem** (`Vegas.RecordGame.Network.exists_same_outcome`). For every sequential
equilibrium of a record game with deadlines, the game over any network has a sequential
equilibrium with the same law over final states.

The proof makes late play a vanishing copy of timely play. Every record delays every
action with the same small probability, so sending late says nothing about the action or
the record. A player that finds itself late with an action waits for the best of the
remaining chances. Sending late is a lottery between the value of the action and the exit
payoff, so it is never better than sending at once. If the smaller game expected some
silence, a loss does not change the belief that silence carries. If it did not, or if the
others saw a message that was then lost, play after the failure is chosen again. This is
where decisions can change. The owner does not mind, because its exit payoff is fixed. The
others do not mind, because they give the failure probability zero.

So seeing pending messages costs nothing here. What a pending message shows is tied to
its action: the others learn at most what they would learn from its inclusion. An
opening may be seen early. A binding must not show its bit, and in these games it does
not, because its action does not either.

### Programs as record games

A state of a program has a part that everyone sees: the next instruction, the public
values and the record of failures. Everything else that a player knows follows from what it
did itself. An instruction changes the public part and the history of its owner, by a law
that depends on these two only. So the game of the program is a record game, with the
public parts as nodes and the players' own histories as records.

This holds for any protocol in [record form](../Vegas/Game/RecordGame/RecordForm/Basic.lean),
that is, whose states split into a public part and private parts in this way.

**Theorem** (`Vegas.RecordForm.results_eq`). A protocol in record form and its record game
have the same laws of final states in sequential equilibrium.

The two games are not the same. In the record game an additional player makes the moves
that belong to nobody, such as public draws. All the extra moves have one option only, and
such moves do not matter.

**Theorem** (`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`).
Suppose that every step of one game either has one possible outcome and only one
option for whoever moves, or corresponds to one step of a second game, with the
same options and the same information for the player who decides. Both games are
finite, one player moves at a time, players remember their play, and a state
determines its history. The payoffs at corresponding final states are equal. Then
the two games have the same laws of final states in sequential equilibrium.

This is an equality, so the record game adds no equilibrium results. The proof goes
through a stronger statement, which carries whole equilibria with their strategies and
beliefs (`GameTheory.Protocol.InformationModel.SharedDecisions.exists_right` and
`GameTheory.Protocol.InformationModel.SharedDecisions.exists_left`).

In a program a player fails by omitting a commitment or a disclosure. The program goes on
without it, and everyone sees that it failed. The result about networks needs three more
things (`Vegas.SourceProgram.Setup.Elementary`, `Vegas.SourceProgram.Setup.Settles`):

* The initial state is known. Then the records are independent, because each holds only what
  its player did.
* The guards accept every value. Then a disclosure never fails, so a player fails only if it
  chooses to.
* The payoff of a player that failed depends only on what it did.

**Theorem** (`Vegas.SourceProgram.Setup.Settles.results_subset`). For such a program, every
law of final states of a sequential equilibrium is one of the program over any network.

An example of a network is `Vegas.SourceProgram.Setup.Settles.mempool`, on which everyone
sees what a pending message will publish.

### Withholding as the step before

Withholding has the same form. At the top everyone follows the rules. In the next game a
player may omit its actions, and in the third its actions travel over a network.

| Game | What the step from the game above keeps |
| --- | --- |
| everyone follows the rules | |
| withholding is possible | results, and decisions and beliefs before a failure |
| messages can be late, lost and seen while pending | results |

The first step holds if the payoff after a failure is fixed and at most what a player gets if
everyone follows the rules
(`Vegas.SourceProgram.Setup.intended_sequentialEquilibrium_preserved`). It needs no
condition on private information. The contrast with late messages is in what the smaller game
already decided. Here nobody can fail in the smaller game, so it has no reachable play after a
failure that the new equilibrium could contradict. In the late-message step the smaller game
already has such play, and a lost message can contradict the beliefs behind it.

**Theorem** (`Vegas.SourceProgram.Setup.intended_results_kept`). If the conditions of both
steps hold, then every law of results of a sequential equilibrium in which everyone follows the
rules is one of the program over any network.

In [Odds–Evens](../Vegas/Examples/OddsEvens/Network.lean) a failed player's whole payoff is
zero, so in the paper's terms it is a disqualification utility and not a deduction from the
player's winnings. Nobody ever receives less than zero. So both steps hold, for every network
(`Vegas.Examples.OddsEvens.intended_results_kept`).

### The ledger itself

An abstract network is not the ledger. On the ledger each player sees pending messages in its
own way, the scheduler may read them, and a commitment uses one of several slots. There the step
is proved directly.

**Theorem** (`Vegas.offered_onePacket_sequentialEquilibrium_preserved`). Take a program with a
known initial state and finitely many values, in which players may omit actions and then get a
fixed payoff. Every sequential equilibrium of it is played in the one-packet game on the ledger,
with the same results and payoffs.

The guards are arbitrary here, and so is the rule for who sees pending messages. It has the same
proof as the theorem for programs in which everyone follows the rules
(`Vegas.intended_onePacket_sequentialEquilibrium_preserved`): the one-packet game *delivers* the
program (`Vegas.delivery_laws`). A lost message has the effect of an omission. Then the ledger
completes the player's other events at once, and what the player still knows does not matter any
more.

### How the two conditions matter

In `Vegas.LateDrop.exists_result_lost` a failure pays the sender a fixed amount,
but the insider knows something about the sender's record. The insider then
expects a failure that others do not expect. So the first condition cannot
simply be dropped. No example here shows that the second one is needed.

The theorems do not say that withholding and late messages create no new
equilibria.

## What this means for the split

* The relation carried from step to step cannot be "the same decisions and
  beliefs". At this step it can only be the law of results, together with
  decisions and beliefs at information sets that no unexplained failure reaches.
* A step that starts from an arbitrary equilibrium of the game with
  disqualification needs a condition on private information. A step that starts from
  play that follows the rules needs none.
* Steps do not compose freely. The first step produces equilibria with
  withholding, and those are the ones that the second step can lose when private
  information is correlated. In the programs above it cannot lose their results, so
  the two steps compose.

Not checked, and argued only by hand:

* If failing costs the sender a forfeit $D$ in the example, waiting stops being
  tempting once $3q-(1-q)D\le 1$. The bound on $D$ grows without limit as $q$
  approaches 1.
