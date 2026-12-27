# Why concurrency breaks sequential equilibrium

Everything here is argued by hand, except where a checked theorem is named. The three
games below were also solved in exact arithmetic as small game trees. The first two are also
programs on the formal ledger, and their conclusions are checked there
([first](#the-same-game-on-the-ledger), [second](#the-guessing-game-on-the-ledger)) and stated in the paper
(`Vegas.Paper.waitingGame_results_lost`, `Vegas.Paper.waitingGame_results_kept`,
`Vegas.Paper.guessingGame_results_apart`). The third is
not yet; a [later section](#from-the-small-games-to-the-ledger) says what is missing. The other
checked results are for Nash equilibrium
([concurrent commitments](concurrent-commitment-preservation.md)) and for sequential
equilibrium in program order
(`Vegas.Paper.intended_raw_sequentialEquilibrium_preserved`).

## What program order gives

In program order at most one player is awaited at any time. If it misses its first
turn and sends later, its packet is included with some probability $\gamma$, and
sending is worth

$$a+\gamma\,(V-a),$$

where $a$ is its disqualification utility and $V$ is what the action is worth in the
game. A time of sending with the largest $\gamma$ is then best whatever the player
privately knows. The proof uses this to construct an equilibrium in which all types of
a player use the same lottery over times, so that the time reveals nothing. It does not
say that timing cannot signal in other equilibria. It also needs that $a$ is constant and at
most every payoff of the game, and that beliefs about the game and about the traffic separate.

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

### The same game on the ledger

The [formal version](../VegasExamples/WaitingGame.lean) has a loss and a reward with
0 < loss < reward, any nonnegative deposits and any rule for who sees which pending packets. Both
players may send any packet at each of their turns, including malformed ones. A sequential
equilibrium exists (`Vegas.Examples.WaitingGame.equilibrium_exists`), and in every one of them
the contract disqualifies a player with probability one
(`Vegas.Examples.WaitingGame.equilibrium_disqualifies`). The same holds for every subgame-perfect
equilibrium (`Vegas.Examples.WaitingGame.perfect_disqualifies`), so beliefs play no part in this
failure: it is enough that late play is rational.

The builder is timely after every history, whatever the players sent
(`Vegas.Examples.WaitingGame.timely`), so the Nash theorem applies to this very ledger. For the
same payoffs, without deposits, the compiled clients are a Nash equilibrium in which nobody is
disqualified, while every sequential equilibrium disqualifies a player
(`Vegas.Examples.WaitingGame.nash_but_not_sequential`).

The proof does not solve the ledger game. It uses four deviations, each a client that sends one
opening at a chosen turn, and it compares them with whatever the equilibrium does.

### When a larger loss helps

A larger loss repairs this game: waiting pays only while the reward for the other's
disqualification exceeds the loss from one's own. If the loss exceeds the reward, then on the same ledger no
subgame-perfect equilibrium disqualifies anybody
(`Vegas.Examples.WaitingGame.perfect_disqualifies_nobody`), and so no sequential equilibrium does
(`Vegas.Examples.WaitingGame.equilibrium_disqualifies_nobody`). The payoffs then add up to at most 0, and
they add up to less if somebody is disqualified, while each player secures 0 by opening at its first turn.
More generally, suppose that a player that is not
disqualified gets at most $R_i$ for each other player that is, that a disqualified player loses
more than $(n-1)R_i$, and that every player can secure 0. Then no equilibrium
disqualifies anyone. The payoff comparison is checked in the
[research tree](https://github.com/elazarg/VegasCore/blob/research-tree/GameTheoryExtensions/Analysis/FailureRewardDeterrence.lean).

## Learning from the time of sending (concurrent commitments)

Bob privately knows a fair bit $b$. Alice commits to a guess and Bob to an irrelevant
value; then both open. Alice receives 1 if her guess is right, 0 if it is wrong and $-1$
if she is disqualified. Bob receives 0, except that when Alice is disqualified he receives
$+1$ if $b=0$ and $-1$ if $b=1$. If he is disqualified himself he receives a negative amount: $-2$ in
the small tree and $-1$ in the formal version.

Alice has a turn, then a block, Bob has a turn, then a block, then Alice and Bob each
have a second turn before the last block. First turns are always included in time. In
the last block Alice is included for certain if Bob has already committed. If both of them
are late, she is left out with probability $e$, for instance because Bob pays a higher fee
and the block is occasionally too small for both.

Suppose Alice waits. Bob sees this. Whatever Alice believes, she then sends at her second turn, because
staying silent disqualifies her. So Bob can compute her chance of being left out.

* If $b=1$ he does not want her disqualified, so he commits at once.
* If $b=0$ he does, so he waits.

Both preferences are strict for every $e>0$. Alice therefore reads $b$ from whether Bob has
committed, and guesses right. She wins with probability $1-e/2$, is disqualified with
probability $e/2$, and earns $1-e$. Committing at once would earn her $\tfrac12$, so for
$0<e<\tfrac12$ she waits in every sequential equilibrium.

**The outcomes jump.** Compare the joint distributions of final configurations and payoffs. In the game
Alice ends with a wrong guess with probability $\tfrac12$, in every profile. In every sequential
equilibrium of the ledger with $0<e<\tfrac12$ she never does. The distance is therefore at least $\tfrac12$,
and a uniform guess in the game attains it:

$$\delta(e)=\begin{cases}0 & e=0,\\ \tfrac12 & 0<e<\tfrac12.\end{cases}$$

For a fixed profile, on the other hand, replacing the ideal builder ($e=0$) by this one changes the
distribution of outcomes by at most $e$. A change of the network that is negligible for every
fixed behavior moves the nearest equilibrium outcome by $\tfrac12$.

At $e=0$ the equilibrium of the game survives only because Bob is indifferent about when to
commit. The equilibria in which his timing reveals $b$ exist there too, and they are the only ones that
remain when $e>0$.

### The guessing game on the ledger

The [formal version](../VegasExamples/GuessingGame.lean) has the payoffs above, except that Alice loses any
positive amount $C$ when she is disqualified. It has no deposits, and any rule for who sees which pending packets. Both players may send any packet at each of their turns. The
builder leaves out the packet of Alice's second turn with probability $e$ if Bob's commitment is not
complete by then; every other packet gets into the next block. For every $e>0$ with $e(1+C)<1$, which is
$e<\tfrac12$ for $C=1$, the following is checked.

* A sequential equilibrium exists, and in every one of them each guess that Alice publishes is right
  (`Vegas.Examples.GuessingGame.equilibrium_right`). In the program the guess is independent of the bit
  and wrong with probability $\tfrac12$, in every profile
  (`Vegas.Examples.GuessingGame.program_missed`). So the joint laws of the bit and of what Alice publishes
  are at least $\tfrac12$ apart (`Vegas.Examples.GuessingGame.equilibrium_apart`).
* For fixed clients, which may send anything, the law of the executions is within $e$ of the one with
  $e=0$ (`Vegas.Examples.GuessingGame.lottery_close`).
* The builder is timely after every history (`Vegas.Examples.GuessingGame.timely`). The compiled clients
  of every profile are a Nash equilibrium (`Vegas.Examples.GuessingGame.clients_nash`), and their guess
  has the law that it has in the program (`Vegas.Examples.GuessingGame.clients_report`).

`Vegas.Examples.GuessingGame.small_risk` puts these together.

The last two items hold for every $e$ from 0 to 1.

At $e=0$ some sequential equilibrium has the results of a play of the program
(`Vegas.Examples.GuessingGame.safe_equilibrium`). So $\delta(0)=0$ is checked, and $\delta(e)\ge\tfrac12$ for
small $e>0$. Not checked is that the distance $\tfrac12$ is attained.

For $e=0$ the proof lets Bob pay a small fee unless his first packet commits him to `true`. Without a risk
Alice always publishes a guess, so he can only lose by not doing so, and in every sequential equilibrium
with the fee he sends this packet (`Vegas.Examples.GuessingGame.fee_prompt`). Alice then sees the same for
both bits (`Vegas.Examples.GuessingGame.prompt_traffic`). When the fee goes to 0, a limit of these
equilibria is a sequential equilibrium without the fee. That a vanishing fee can select an equilibrium
in this way holds for every finite game
(`GameTheory.Protocol.InformationModel.exists_sequentialEquilibrium_of_fees`).

For $e>0$ the proof compares the equilibrium with a few deviations. Alice does better by opening what she has
committed to, and by committing once she sees that Bob has. Then Bob's two types strictly prefer
different times, as above. So Alice can earn $1-\tfrac12e(1+C)$ by waiting and reading the bit, and a wrong
guess with positive probability would leave her with less.

### A larger loss does not help

No fixed loss repairs this. If Alice loses $C$ when she is disqualified, the conclusion holds
whenever $0<e<1/(1+C)$, and the builder can be chosen after $C$. This is part of the checked result.

## Learning about the network

The influence of one player on another's inclusion is not the only channel. Change the last game as follows.
Alice has two late turns, and a hidden draw of the network decides which of them works: the first with
probability $1-r$, the second with probability $r<\tfrac12$. If Bob commits at once, Alice sees whether his packet is
still pending, and this tells her the draw. If he waits, she learns nothing before her late turns, and he can still commit
safely after them.

At either late turn, Alice's chance of inclusion is the same whatever Bob does. But if he
commits at once she sends at the turn that works, and otherwise she is left out with probability $r$.
So Bob's types separate as before. With $r=\tfrac14$ Alice earns $\tfrac34$ by waiting. If Bob did not let his
timing depend on $b$, he would lose $r$ in one of the two cases, although his packet never affects hers.

## Is the failure brittle?

Exact preservation is. In program order it holds for every timely builder. With concurrent commitments it
can fail for builders arbitrarily close to an ideal one, and the failure is then not small. An exact theorem
for all programs therefore needs either assumptions about late packets that hold perfectly, where a timely builder
promises nothing, or other restrictions, for instance on the payoffs.

Approximate preservation may be more robust. In the second game, Bob gives up at most $e$ if he
commits at once whatever $b$ is. The third game shows that the error cannot be bounded by the
effect of one packet on another's inclusion, which is zero there. It has to count two things:

* how much a player's packet changes the chance that another is included; and
* how much it changes what another player learns about its own chance.

Whether the prompt clients form an approximate sequential equilibrium with an error proportional to
the two together and to the range of the payoffs is open. The error has to be small at every information set, not only on
average.

## What the known positive arguments assume

The [archived developments](archives.md) contain two positive arguments, for a contract that
removes a failed player and repeats the round.

| Assumption | What it prevents |
| --- | --- |
| A packet's inclusion does not depend on the packets of others. | The first two games. |
| Other traffic says nothing about the fate of one's own packet. | The third game. |
| Pending packets are seen by everyone, or their visibility is unrelated to anything a player knows. | A player choosing who sees a packet by choosing when to send it. |
| Enough room is reserved for all packets that players may send. | Competition for room, as in the first game. |

One argument is checked, for concurrent commitments with reveals in program order. It
assumes that every player sees every pending packet, which makes the pool a second ledger. The
other, by hand, assumes a separate independent delay for each packet.

These assumptions are sufficient, not necessary. The games show that timeliness alone is not enough, and that a
theorem for all programs and payoffs cannot replace the first assumption by an approximate version without
adding something else. The bound on losses in the first game is an example of a different restriction that
helps.

## Omissions seen before a decision

There is a separate obstacle to translating strategies. If a later player's commitment is omitted first, an earlier
player learns of it before its own decision, which program order never shows it. The translation used
for Nash equilibrium is therefore faithful only for profiles that never omit. The three games do not use this. They fail even if
omissions stay hidden until all concurrent commitments are complete.

## From the small games to the ledger

The first two games have made this step. For the third:

* The builder must be timely after every raw history, including histories with malformed and competing packets, so
  the game needs an explicit builder that handles them.
* The raw menu has more actions than the small trees. `Vegas.Paper.funded_onePacket_lift` extends an equilibrium of the
  one-packet game to the raw ledger; it does not say that every equilibrium of the raw ledger comes from one, which is what an
  impossibility needs. With deposits strictly above the payoff spread, a player with a clean record never sends
  a forbidden packet in equilibrium ([strict count deterrence](../Vegas/Game/OnePacket/Raw/CountDeterrence.lean)), as used for the
  [late-opening ledger](sequential-se-open-problems.md#checked-starting-points).
* None of the three games uses a forbidden packet, so we expect that no size of the deposits changes the conclusion.
  In the first game this is checked. The second is checked without deposits. Neither needed the lifting: the
  deviations are compared directly on the raw ledger.

## Open questions

* Is there one natural condition on the builder that is sufficient? A candidate is that the
  inclusion of a packet depends on its own time of sending only, together with a pool that tells a
  late player nothing about its own chances. A late player could still learn that another has been
  disqualified before it decides, and no argument covers that.
* Does approximate preservation hold with the two-part error above?
* For two players whose payoffs always add up to at most the same total, each can secure its value with
  its client, if the two-player guarantee extends to concurrent execution. The *payoffs* of such games
  would then survive concurrency even where the outcomes do not.
