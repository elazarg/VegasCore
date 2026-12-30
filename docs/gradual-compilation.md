# Adding ledger operations one at a time

The compiler correctness proof goes from the program to the ledger in two steps. The
ledger [delivers](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery.lean) the choices
of the program in packets, and an [audit](../Vegas/Game/OnePacket/Raw/Extension.lean)
deters all other packets. This note looks at the kinds of operations that these steps add, and
at what each of them can cost. Every intermediate
game would run on the same states, histories and observations, and only the menus would
grow: one more kind of ledger operation at each step, down to the ledger's full menu. An
operation that a game does not offer stays expressible, so a strategy of a smaller game
is a strategy of a larger one.

| Added to the menu | What it can cost | Status |
| --- | --- | --- |
| omit, bind an unopenable value, withhold | disqualification | checked for programs |
| wait and send late, where a message can be dropped | a failure nobody can attribute | checked for programs if everyone follows the rules, and for programs with independent private inputs in which players may withhold on purpose, see below |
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

[LateDrop](../VegasExamples/LateDrop/Game.lean) is a three-player game with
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

So **the law of results can be lost when someone fails on purpose.** Suppose one type prefers to
withhold, and the insider's private information reveals this type. Then no sequential equilibrium
of the larger game has the punishing equilibrium's law of results
(`Vegas.LateDrop.exists_result_lost`).

This does not contradict the preservation theorem of the paper for play that follows the rules.
That theorem allows correlated private inputs, but it starts from an equilibrium in which nobody
withholds.

**Decisions can be lost in a program.** The same lottery makes a program lose decisions. In
[DroppedOpening](../VegasExamples/DroppedOpening.lean) Alice opens a bit exactly if her private
label is good, and then Bob bets on the label. In the program he bets on a good label if she has
opened and on a bad one if she has left. On the ledger he may see a late opening that is then
included or dropped. He believes the same about the label in both cases
(`Vegas.Examples.DroppedOpening.label_belief_eq`), so he cannot make both bets
(`Vegas.Examples.DroppedOpening.not_preserved`).

## When the step preserves equilibria

The step preserves the decisions, beliefs and results of every equilibrium if three conditions hold. The private inputs of the
players are independent. A player that omits an action gets a fixed payoff. The payoffs of the
others do not depend on what that player knew. The equilibrium of the smaller game may include
omissions on purpose.

**Theorem** (`Vegas.offered_onePacket_sequentialEquilibrium_preserved`). Take a program with
independent private inputs and finitely many values. At each decision a player follows the rules or
omits the action. A player that omits one gets a fixed payoff, and its private inputs do not matter
to the others from then on. Then every sequential equilibrium of the program is played in its
one-packet game on the ledger, with the same decisions, beliefs, results and payoffs. Beliefs are
compared in everything except what a failed player kept to itself.

On the ledger a player has several chances to send, and a message can be late or lost. Each
player sees pending messages in its own way, the builder may read them, and the guards of the
program are arbitrary. The theorem assumes that a message sent at the first chance is included in
time.

The conditions are used as follows.

* What a player knows and the others do not is what it was given at the start and what it did
  itself. If the inputs are independent (`Vegas.SourceProgram.Setup.IndependentInputs`), then the
  private data of different players stay independent, given what everyone sees: two plays that show
  the same can exchange what a player keeps, and together they are as likely as before
  (`Vegas.RecordForm.historyReachWeight_exchange`).
* A lost message has the effect of an omission. The ledger then completes the player's other
  events at once. The player's payoff is fixed, and nobody else's payoff depends on its inputs
  (`Vegas.SourceProgram.Setup.FailedInputsIrrelevant`). So what it still knows does not matter any
  more.

An auction with independent private values satisfies the last condition, because the payoff of a
bidder depends only on the bids and on its own value. If bidders have a common value and each knows
a part of it, then the condition can fail. It holds again if nobody's payoff depends on the value
once a bidder has failed. A known initial state satisfies both conditions on the inputs.

The proof makes late play a vanishing copy of timely play. A player first draws its choice as in
the program and then, separately, a time to send. So sending late says nothing about the choice,
and an omission is a choice for which no time comes. A player that finds itself late waits for
the best of the remaining chances. Sending late is a lottery between the value of the choice and
the disqualification utility, so it is never better than sending at once.

After a failure the others may believe something new about the player that failed. This does not
change their decisions. The inputs are independent, so what they believe about anyone else stays the
same, and no payoff that is still open depends on what the failed player knew. In
[DroppedOpening](../VegasExamples/DroppedOpening.lean) Bob's payoff after Alice has failed does
depend on it, and this is where decisions change.

So seeing pending messages costs nothing here. An opening may be seen early, but the player that
sent it either gets it included or is out of the game.

The theorem is one case of a theorem about [games that deliver other
games](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Compilation/Delivery.lean). The other case is the program in
which nobody may omit an action. There a failure ends the comparison, so nothing has to be
independent, and the initial law is arbitrary
(`Vegas.abstract_onePacket_sequentialEquilibrium_preserved`). One proof shows that the one-packet
game delivers both programs (`Vegas.delivery_laws`).

With the audit, the same holds on the raw ledger, where players can send any packet
(`Vegas.offered_raw_sequentialEquilibrium_preserved`). Odds–Evens
(`Vegas.Examples.OddsEvensRaw.withholding_equilibrium_preserved`) and an auction with independent
private values (`Vegas.Examples.BoundedAuctionLedger.withholding_equilibrium_preserved`) are
instances.

### Withholding as the step before

At the top everyone follows the rules. In the next game a player may break them.

| Game | What the step from the game above keeps |
| --- | --- |
| everyone follows the rules | |
| breaking the rules is possible | results, and decisions and beliefs before a failure |
| messages can be late, lost and seen while pending | results, decisions, and beliefs about what still matters |

The first step holds if the payoff after a failure is fixed and at most what a player gets if
everyone follows the rules
(`Vegas.SourceProgram.Setup.withholding_sequentialEquilibrium_preserved`). It needs no
condition on private information. The game it ends at is the one that the late-message step starts
from, so the two compose. In Odds–Evens they carry fair play through both steps to the raw ledger
(`Vegas.Examples.OddsEvensRaw.fair_withholding_equilibrium_exists`). The two steps need different
conditions because of what the smaller game already decided. Here nobody can fail in the smaller
game, so it has no play after a failure that the new equilibrium could contradict. In the
late-message step the smaller game already has such play. Without a condition on private
information, a lost message can contradict the beliefs behind it.

### How the two conditions matter

The second condition cannot be dropped. In [DroppedOpening](../VegasExamples/DroppedOpening.lean)
the private inputs are independent (`Vegas.Examples.DroppedOpening.independentInputs`), and Bob is
still paid according to Alice's label after she has left
(`Vegas.Examples.DroppedOpening.not_failedInputsIrrelevant`). This is enough to lose decisions.

By a hand argument the first condition cannot be dropped either. Give the label also to a third
player who does nothing, and let Bob's payoff read this copy. Then only the first condition fails,
and Bob faces the same choice.

For results less is known. In `Vegas.LateDrop.exists_result_lost` both conditions fail: the insider
knows something about the sender's private information, and the listener's payoff after a failure
depends on the sender's type. We know no program that loses results.

The theorems do not say that withholding and late messages create no new
equilibria.

## What this means for the split

* The relation carried from step to step can be "the same decisions and beliefs", if beliefs are
  compared in what still matters. Without the conditions a program can lose decisions, and in the
  abstract game above not even the law of results is kept.
* A step that starts from an arbitrary equilibrium of the game with
  disqualification needs a condition on private information. A step that starts from
  play that follows the rules needs none.
* Steps do not compose freely. The first step produces equilibria with
  withholding, and those are the ones that the second step can lose when private
  information is correlated. If the private inputs are independent, they are kept.

Not checked, and argued only by hand:

* If failing costs the sender a forfeit $D$ in the example, waiting stops being
  tempting once $3q-(1-q)D\le 1$. The bound on $D$ grows without limit as $q$
  approaches 1.
