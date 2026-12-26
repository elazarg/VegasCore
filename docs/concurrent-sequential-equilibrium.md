# Why concurrency breaks sequential equilibrium

Everything here is argued by hand. The two games below were also solved in exact
arithmetic as small game trees, not as programs on the formal ledger. The checked results are
for Nash equilibrium ([concurrent commitments](concurrent-commitment-preservation.md))
and for sequential equilibrium in program order
(`Vegas.Paper.intended_raw_sequentialEquilibrium_preserved`).

## What program order gives

In program order at most one player is awaited at any time. If it misses its first
turn and sends later, its packet is included with some probability $\gamma$, and
sending is worth

$$a+\gamma\,(V-a),$$

where $a$ is its disqualification utility and $V$ is what the action is worth in the
game. The time of sending changes $\gamma$ and nothing else. So the best time is the
same whatever the player privately knows, all its types can wait or send alike, and
the time says nothing about them. This is why the theorem holds for every timely
builder, whatever that builder does with late packets.

With concurrent events several players can be late together. The time at which one of
them sends can then also change

1. whether another player is included, and
2. what another player knows when it decides.

The value of sending is no longer the formula above. Late play is a new game between the
players who are late. A sequential equilibrium must play it rationally, although nobody
is late on its path, and its answer can make being late attractive in the first place.
A Nash equilibrium need not play it rationally, which is why the Nash theorem survives.

## Waiting together (concurrent reveals)

Two players each hold a committed value and must open it. There is no private information.
Each receives 0 if both openings succeed, $-1$ if it is disqualified, and 3 if only the
other is disqualified. In a second-price auction, for example, a bidder gains when its
rival is disqualified.

Each player has a turn before block 1 and a turn before block 2; Alice acts first each
time, and each sees what the other has sent. Every block has room for one opening. If
both open at their first turn, one opening goes into each block, so the builder is
timely. If both wait, they compete for block 2 and a fair coin decides.

* If Alice has waited, Bob gets 0 by opening now, since both openings then fit. By
  waiting he gets $\tfrac12\cdot3-\tfrac12\cdot1=1$. He waits.
* Alice foresees this. Opening at once gives her 0 and waiting gives her 1. She waits.

In every sequential equilibrium both wait, and exactly one player is disqualified. In
the game nobody ever is. The strategies that open at once form a Nash equilibrium. They
rest on Bob opening at once even after Alice has waited, which he would not do.

A fine for sending late would be a fine for being slow. The count audit does not charge
these packets, and their owners broke no rule.

## Learning from the time of sending (concurrent commitments)

Bob privately knows a fair bit $b$. Alice commits to a guess and Bob to an irrelevant
value; then both open. Alice receives 1 if her guess is right, 0 if it is wrong and $-1$
if she is disqualified. Bob receives 0, except that when Alice is disqualified he receives
$+1$ if $b=0$ and $-1$ if $b=1$. If he is disqualified he receives $-2$.

Alice has a turn, then a block, Bob has a turn, then a block, then Alice and Bob each
have a second turn before the last block. First turns are always included in time. In
the last block Alice is included for certain if Bob has already committed. If both of them
are late, she is left out with probability $e$, for instance because Bob pays a higher fee
and the block is occasionally too small for both.

Suppose Alice waits. Bob sees this.

* If $b=1$ he does not want her disqualified, so he commits at once.
* If $b=0$ he does, so he waits.

Both preferences are strict for every $e>0$. Alice therefore reads $b$ from whether Bob has
committed, guesses right, and earns $1-e$. In the game she can earn only $\tfrac12$. For
$e<\tfrac12$ no sequential equilibrium of the ledger has the outcomes of the game.

Neither game uses an omission that is seen before a decision, so hiding omissions until
all concurrent commitments are complete does not help. Neither uses a forbidden packet, so
no deposit helps.

## Is the failure brittle?

The question can be made precise. Let $e$ measure how much one player's packet can affect
the inclusion of another's, and let $\delta(e)$ be the distance between the outcomes of the
game and the nearest outcome of a sequential equilibrium on the ledger.

| Setting | $\delta(0)$ | $\delta(e)$ for small $e>0$ |
| --- | --- | --- |
| Program order | 0 | 0 |
| Waiting together, with competition for the last block only with probability $e$ | 0 | $e$ |
| Learning from the time of sending | 0 | at least $\tfrac12-e$ |

In the last row the distance jumps. A builder that is ideal except with probability
$e$ gives sequential equilibria far from those of the game, however small $e$ is. The reason is that
sequential equilibrium lets a player act on any strict preference, however weak, and
others can learn from it. An assumption that excludes this must therefore hold exactly, and it
concerns how the network treats late packets, where a timely builder promises nothing.

Under approximate sequential equilibrium the jump disappears in this example. If Bob
commits at once whatever $b$ is, he gives up at most $e$. Whether the prompt clients always
form an approximate sequential equilibrium, with an error proportional to $e$ and the range
of the payoffs, is open. The error has to be small at every information set, not only on
average.

## What a positive theorem has to assume

The [archived developments](archives.md) contain two positive arguments, for a contract that
removes a failed player and repeats the round.

| Assumption | What it prevents |
| --- | --- |
| A packet's inclusion does not depend on the packets of others. | Both games above, where it fails. |
| Other traffic says nothing about the fate of one's own packet. | A player can time its packet to influence what another learns about the network, and reveals its type. An archived hand argument builds such a program and builder, and no penalty repairs it. |
| Pending packets are seen by everyone, or their visibility is unrelated to anything a player knows. | A player can choose who sees a packet by choosing when to send it. |
| Enough room is reserved for all packets that players may send. | Players compete for room, as in the first game. |

One argument is checked, for concurrent commitments with reveals in program order. It
assumes that every player sees every pending packet, which makes the pool a second ledger. The
other, by hand, assumes a separate independent delay for each packet. We do not
know that each assumption is necessary. The games show that the first cannot be dropped, or
weakened to "almost", for exact preservation.

## Open questions

* Is there one natural condition on the builder that is sufficient? A candidate is that the
  inclusion of a packet depends on its own time of sending only, together with a pool that tells a
  late player nothing about its own chances. A late player could still learn that another has been
  disqualified before it decides, and no argument covers that.
* Does approximate preservation hold with an error proportional to $e$?
* For two players whose payoffs always add up to at most the same total, each can secure its value with
  its client, if the two-player guarantee extends to concurrent execution. The *payoffs* of such games
  would then survive concurrency even where the outcomes do not.
