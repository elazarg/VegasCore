# Commitment and distance

A commitment lets two players move without seeing each other's move. Distance
does the same when a move is a signal that has not arrived yet. This note
compares the two. It is a discussion: nothing here is checked in Lean, and no
result of the development depends on it.

The comparison is with the
[physical-memory notes](https://github.com/elazarg/fresh/tree/main/observation/physical-memory),
which ask which results a program of reads and writes can have when threads and
memory cells are at different places.

## The correspondence

| Source program or ledger | Reads and writes at a distance |
| --- | --- |
| commit | issue a write |
| hidden value | write in flight |
| the owner knows its own commitment | a thread reads its own pending write |
| reveal | the write lands and its news spreads |
| two players commit before either reveals | store buffering, where each thread misses the other's write |

It fails in three places.

* A write in flight always lands. An owner can withhold a reveal, which is why
  the ledger needs disqualifications and forfeits.
* A commitment is seen to exist. A write in flight is not.
* Reads and writes are asked what is *possible*, which one run can show. An
  equilibrium also depends on the runs that do not happen.

The third point matters for control flow. For possibility a branch adds nothing:
keep the branch that was taken and replace each read by the value it returned. No such
argument removes a branch from a game. A branch on public data
needs an encoding that preserves strategies. A branch on private data also
discloses it, if others can see which instructions exist or become ready.

## Which moves can be hidden

Say that a decision *knows* another if the value of the other is public
before it is made. Consider straight-line programs with public reveals, no
private inputs, and one commitment for each player. Decision `i` occupies the interval from its commit to its reveal, and
`j` knows `i` exactly when the interval of `i` ends before that of `j` begins.
So the relations that arise are the finite **interval orders**, all of them and
no others.

Now let each player move once, at some place and time, and let its move be
broadcast at a limited speed, with no commitments. Then `j` knows `i` exactly
when the signal from `i` has reached `j`.

* **In a plane, distance can hide whatever these programs hide.** The relations
  that arise in a plane are the circle orders, and every finite interval order is
  a circle order ([Fishburn 1988](https://portal.mardi4nfdi.de/wiki/Publication:1114720)).
* **On a line it cannot.** There the relations are the orders of dimension at most two,
  and interval orders can have any dimension
  ([Bogart, Rabinovitch and Trotter 1976](https://portal.mardi4nfdi.de/wiki/Item:Q1235194)).
* **Distance can also hide more.** Let `B` answer `A`, and let `D` answer `C`, with
  neither pair seeing the other. Two distant pairs do this, already on a line. A program with
  public reveals cannot: `A` or `C` is revealed first, say `A`, and then `D`, who
  waits for `C`, has also seen `A`. Reveals addressed to one player would be needed.

## What only a commitment does

With several decisions for one player, let a decision also know the earlier ones
of its owner. Suppose a player commits to `x`, then commits to `y` and
reveals it, and a second player moves before `x` is revealed. The second player knows `y`, and `y`
knows `x`, but the second player does not know `x`. Knowledge carried by broadcast signals is
transitive, so no placement of the moves gives this. A commitment is needed to
keep one move hidden while a later one is shown. Fourny gives a three-player
game that fails for the same reason (cited below, Figure 22).

These statements compare what players know when everyone moves as prescribed. They
do not say that an equilibrium carries over. A player at a distance may
wait for the other's signal before it moves, so a strategic version needs
deadlines that the others can check, as the ledger does.

## Related work

* G. Fourny, [Games in Minkowski Spacetime](https://arxiv.org/abs/2004.11217),
  2020. Decisions are points of spacetime and each knows those in its past light
  cone. These games embed in extensive form with imperfect information, strictly.
  Characterizing the image is left open there. Locations are fixed, so waiting is
  not a move.
* A. Kent, [Unconditionally Secure Bit Commitment](https://arxiv.org/abs/quant-ph/9810068),
  1999, and T. Lunghi et al.,
  [Experimental bit commitment based on quantum communication and special relativity](https://arxiv.org/abs/1306.4801),
  2013. The limit on signalling speed can replace computational assumptions. In
  the second, the distance between the agents bounds how long the commitment lasts.
