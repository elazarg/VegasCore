# Correlated private information

The sequential compiler accepts every law of the initial draw. Private inputs of
different players may be correlated in any way, for any number of players and any
number of opportunities to send
(`Vegas.abstract_raw_sequentialEquilibrium_preserved`). This page explains why
correlation is harmless there and where it is not.

## Why the compiler needs no condition

The one-packet game *delivers* the program: a ledger history stands for a history of
the program together with a delivery record. The record has everything but the hidden
values, and it moves by a law that depends on the record only
(`Vegas.delivery_laws`). So if everyone follows the rules, the probability of a ledger
history is the probability of the program history times a weight of the record. At a
turn, a player knows its view of the program and a part of the record. Its belief about
the program is therefore the one it has in the program, whatever the law of the initial
draw (`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`).

Late decisions are the delicate case. The compiled client uses one lottery at all
late decisions with the same key: the same packets sent and seen, and the same
value to deliver. The key leaves out the player's other private information, so
players with different private information share this lottery, although they may
predict the others differently.

They still agree on what the lottery is about. Its options differ only in the
probability that the message is included in time. For a fixed option, the expected
payoff is

$$ e + (1-f)(v-e), $$

where $e$ is the payoff after a disqualification, $f$ the probability of failure, and $v$
the expected payoff from the program's continuation. Private information changes
$v$, but $v\ge e$, so it does not change which option is best. The probability $f$
depends only on the record, and the law of the record is the same at all decisions
with one key.

This uses that commitments hide their values, and that the player prefers finishing
to a disqualification.

## Where correlation matters

The theorem starts from an equilibrium in which every player follows the rules. If
a player withholds on purpose in the equilibrium, correlated private information can
make a law of results disappear once late messages are possible
(`Vegas.LateDrop.exists_result_lost`). There $v\ge e$ fails for some type, so the
types disagree about the best option. If the private inputs are independent and those of a player
that has failed do not matter to the payoffs of the others, the law of results is kept
(`Vegas.offered_raw_sequentialEquilibrium_preserved`). The example violates both conditions.
[Adding ledger operations one at a time](gradual-compilation.md) discusses the
example.

In general, players with different beliefs cannot share a decision for free. For any
two conditional laws $p$ and $q$, choose an event $E$ attaining their total variation
distance. Compare the option paying $1_E$ with a constant paying $(p(E)+q(E))/2$. The
advantage under either belief is $TV(p,q)/2$, with opposite choices favored when the
laws differ. A fair lottery minimizes the worst regret, at exactly $TV(p,q)/4$
([exists_binary_reward_pooled_regret](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/SignalRefinement.lean)).
The [pooled decision criterion](archives.md#results-that-nothing-used), in an archived module,
covers any finite family of sites and shared options. A lottery over pairs of sites
and legal pure alternatives refutes pooling if every shared option loses too much on
average. This also tests sites with zero probability under initialized play.

A ledger counterexample would still have to realize such options by legal decisions,
meet the other source and ledger hypotheses, and rule out every
[preserving implementation](strategic-implementation.md) of the required kind.
