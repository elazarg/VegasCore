# Adding ledger operations one at a time

The compiler correctness proof goes from the game with disqualification to the
ledger in one large step. This note considers splitting that step. Every
intermediate game would run on the same states, histories and observations, and
only the menus would grow: one more kind of ledger operation at each step, down
to the ledger's full menu. An operation that a game does not offer stays
expressible, so a strategy of a smaller game is a strategy of a larger one.

| Added to the menu | What it can cost | Status |
| --- | --- | --- |
| omit, bind an unopenable value, withhold | disqualification | checked at the source level |
| wait and send late, where a message can be dropped | a failure nobody can attribute | part of the ledger proof; see below |
| send forbidden packets | the funded audit | checked for the ledger |
| repeat a packet under another name | nothing | checked for the ledger |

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
That theorem starts from an equilibrium in which every player follows the rules,
and it restricts how private inputs are correlated. In the example a
player withholds in play, and the insider's information is correlated with the
sender's commitment.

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

A [late turn](../Vegas/Game/RecordGame/LateTurn/Basic.lean) adds one second
chance at one node. An action there is included with a positive probability and
then has the same consequences as a timely one. Otherwise it is lost. Silence
and loss end the owner's moves and pay it an amount that depends on its own
record only. Others may see that an action was late. The smaller game is the
same game with only silence allowed at the second turn.

**Theorem** (`Vegas.RecordGame.LateTurn.exists_same_outcome`). For every
sequential equilibrium of the smaller game, the larger game has a sequential
equilibrium with the same law over final states.

The proof makes late play a vanishing copy of timely play: every record delays
the same small share of every action. A late success then carries the same belief
as a timely one. Waiting is a lottery between the timely value and the exit
payoff, so it never pays. If the smaller game expected some silence, a loss does
not change the belief that silence carries. If it did not, a failure is
unexpected, and play after it is chosen again. This is where decisions can
change. The owner does not mind, because its exit payoff is fixed. The others do
not mind, because they give the failure probability zero.

The two conditions correspond to the two ways in which the example breaks. In
`Vegas.LateDrop.exists_result_lost`, the insider knows something about the
sender's record, so it can expect a failure that others do not expect.

The theorem covers one late turn. No instance with several late turns, and no
connection to compiled programs, is checked yet.

## What this means for the split

* The relation carried from step to step cannot be "the same decisions and
  beliefs". At this step it can only be the law of results, together with
  decisions and beliefs at information sets that no unexplained failure reaches.
* A step that starts from an arbitrary equilibrium of the game with
  disqualification needs a condition on private information. The condition that
  the paper places on the ledger already belongs to this step.
* Steps do not compose freely. The first step produces equilibria with
  withholding, and those are the ones that the second step can lose when private
  information is correlated. With independent records it cannot lose their
  results.

Not checked, and argued only by hand:

* If failing costs the sender a forfeit $D$ in the example, waiting stops being
  tempting once $3q-(1-q)D\le 1$. The bound on $D$ grows without limit as $q$
  approaches 1.
* Several late turns can be added one at a time, starting at the root. While the
  later ones are still forbidden, the play after a late success is a copy of the
  play after a timely one.
