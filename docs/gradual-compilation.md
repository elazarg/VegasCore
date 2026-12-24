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

## What this means for the split

* The relation carried from step to step cannot be "the same decisions and
  beliefs". At this step it can only be the law of results, together with
  decisions and beliefs at information sets that no unexplained failure reaches.
* A step that starts from an arbitrary equilibrium of the game with
  disqualification needs a condition on private information. The condition that
  the paper places on the ledger already belongs to this step.
* Steps do not compose freely. The first step produces equilibria with
  withholding, and those are the ones that the second step can lose.

Not checked, and argued only by hand:

* If failing costs the sender a forfeit $D$ in the example, waiting stops being
  tempting once $3q-(1-q)D\le 1$. The bound on $D$ grows without limit as $q$
  approaches 1.
* **Conjecture.** Suppose a failure gives its owner a fixed payoff, and private
  inputs are independent given public information. Then every sequential
  equilibrium of the smaller game, including one with withholding, has a
  sequential equilibrium of the larger game with the same law of results. The
  idea is to make late play a vanishing scaled copy of timely play, so that a
  late success carries the same belief as a timely one.
