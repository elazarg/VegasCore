# Road map to the compilation tower

The goal is to go from a program's game to its ledger game in small steps, where
each step adds one kind of ledger operation and says what it preserves and why.
[Adding ledger operations one at a time](gradual-compilation.md) explains the
steps that are checked. This page tracks the whole route.

## Destination

For a stated class of programs, every law of results of a sequential equilibrium
of the program's game is one of the ledger game. The proof is a composition of
one theorem per step, and each condition appears at the step that needs it.

The paper already has an end-to-end theorem for equilibria in which everyone
follows the rules (`Vegas.Paper.intended_raw_sequentialEquilibrium_preserved`).
**The tower is meant to replace its proof, not to stand next to it.** It should
also explain which ledger operation needs which condition, and cover equilibria
in which players withhold on purpose. The paper leaves those open for sequential
equilibrium.

### What gets replaced

The paper's proof has two stages. The second, from the one-packet game to the raw
ledger, is already one step of the tower and stays. The first,
`Vegas.intended_onePacket_sequentialEquilibrium_preserved`, goes from the program
to the one-packet game at once. It handles withholding, late messages and pending
messages together, and it is the part to replace.

The transition is finished when

1. the paper's theorem is proved through the steps of the tower;
2. no result of the paper uses the direct first stage;
3. the code that only the direct stage needed is deleted.

Counting whole files, the third point covers at most about 63,000 of the 253,000
lines behind the paper's results. The rest of what the direct stage uses also
serves other results.

No module of the tower occurs in the proof of the paper's theorem yet. But the
direct stage is being taken apart from its own side. Its longest argument showed
that hidden deviations of other players do not disturb a player's beliefs, by
repairing each such history into a regular one. One estimate replaces it
(`Vegas.exists_irregularReachBound`): the trembles that allow hidden deviations are
made rarer than any regular history. The estimate needs no condition on private
information, and the repair code is deleted.

The comparison of late decisions that look alike has been replaced too. It used to
exchange one player's private information between two histories, so the initial draw
had to satisfy a condition. Now it exchanges all hidden values between two histories
of the program (`Vegas.fiber_sum_eq_between`,
`Vegas.baseExpectationAgrees_of_late`). The paper's theorem therefore holds for every
law of the initial draw, and the code for the condition is deleted.

### What could prevent it

* For equilibria that include withholding, late messages together with visible
  pending messages may lose results. Then the tower covers only play that follows
  the rules there.
* The paper's theorem keeps the decisions and beliefs of the original
  equilibrium. The late-message step keeps results only. For play that follows the
  rules, the tower needs the stronger form described in item 2.

## The steps

"Deadline games" are the abstract model of the tower. "Programs" are compiled
source programs.

| Step adds | Condition | What it keeps | Deadline games | Programs |
| --- | --- | --- | --- | --- |
| omitting and withholding | nobody prefers to fail | results, and play before a failure | checked | checked, with a forfeit as large as the payoff range |
| late messages that can be lost | independent private information, a fixed payoff after a failure | results | checked, one late chance per event | checked for Odds–Evens through its deadline game; otherwise only together with the next step, and only for play that follows the rules |
| seeing pending messages | no step of its own, see item 2 | with the step before | not expressible | only together with the step before |
| forbidden packets | a funded audit | play, up to renamed packets | not needed | checked, from any equilibrium of the game above it |

The checked entries are `Vegas.DeadlineGame.Deterrent.results_withhold`,
`Vegas.DeadlineGame.results_subset`,
`Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved`,
`Vegas.Paper.intended_onePacket_preservation` and
`Vegas.Paper.funded_onePacket_lift`.

The game above the last step is the paper's one-packet game. So the missing part
of the tower lies between the game with disqualification and the one-packet
game, for equilibria that may include withholding.

Seeing pending messages adds information and no new actions. On its own it changes
nothing, because it matters only for a message that is lost later.

## What is settled

These results restrict the design of every later step.

* **Forced moves do not matter.** Turns with one option can be added or removed
  without changing the results in sequential equilibrium
  (`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`). So the two
  levels of a step may differ in such turns.
* **Decisions and beliefs cannot be carried through the late-message step.** Only
  results can (`Vegas.LateDrop.exists_decisions_lost`).
* **Results can be lost there too** if private information is correlated and
  someone withholds on purpose (`Vegas.LateDrop.exists_result_lost`).
* **A forfeit is not a fixed payoff.** A forfeit is deducted from what the player
  would have received. The late-message step assumes that a failed player's whole
  payoff is fixed by its own completed actions, which is what the paper calls a
  disqualification utility. The difference matters on the ledger with visible
  pending messages. In one program, every forfeit is defeated by some reward and
  inclusion probability, for all large enough deposits
  (`Vegas.Examples.LateOpeningLedger.no_uniform_native_forfeit`).

## Route

The order is by risk first and then by dependency. Each item says when it is done.

### 1. One program as a deadline game (done)

The Odds–Evens program, in which a player may fail at each instruction, and
[its deadline game](../Vegas/Examples/DeadlineOddsEvens/Game.lean) without late
messages have the same laws of results in sequential equilibrium
(`Vegas.DeadlineOddsEvens.program_results`). So each of these laws is also one of
the deadline game with late messages
(`Vegas.DeadlineOddsEvens.program_results_subset`).

The definitions disagreed in these places:

| Difference | How it is resolved |
| --- | --- |
| A deadline game lets a player wait first and fail in a second turn | the second turn is forced, and forced moves do not change results |
| The program completes the events of a failed player by itself; a deadline game gives them to a third player | a skipped event now offers one action, so this move is forced too |
| The program starts with a silent draw of the initial state | the deadline game starts after it, which is allowed if only one initial state is possible |
| The program can offer a binding that cannot be opened | excluded by the admission rule |

Two facts proved for this hold in general: the theorem about forced moves
(`GameTheory.Protocol.InformationModel.Reading.Pads.results_eq`), and the fact
that a state of any source program determines its history
(`Vegas.SourceProgram.Setup.protocol_state_injective`).

### 2. Late and pending messages for play that follows the rules (next)

The plan was to add pending messages as a step of its own, after late messages.
That order does not work. The points below are hand arguments, except where a
theorem is named.

* The events of a program are totally ordered
  (`Vegas.SourceProgram.Setup.informationGraph_total`), so nothing else is ready
  while a message is pending. Seeing it early matters only if it is lost later. So
  this step has no content without late messages.
* If late messages come first and are invisible, players can use them to correlate
  their play. Showing pending messages then changes that game. So the two have to
  be added together.
* If everyone follows the rules, a ledger history is a history of the program
  together with a history of deliveries: when messages are sent, seen and included.
  Deliveries depend only on public data and on the value being opened. Sending at
  once is optimal in the delivery part.

So for this kind of play one theorem should cover late messages, repeated chances
and pending messages, and it should keep decisions and beliefs. It needs no
independence of private information.

**The theorem.** A *delivered game* is a game together with a *delivery process*. At
a history in which everyone followed the rules, the state is a pair: a history of the
program and a delivery record. An automatic step moves the record by a law that
depends on the record only. It may fail, or let the program make its next random
draw. A player whose turn it is picks a delivery option, and also a program action if
the option sends something. Whatever else a player can do makes it fail for sure.

The theorem says that every sequential equilibrium of the program is played by one of
the delivered game, with the same decisions, beliefs and results. It assumes that
nobody prefers to fail and that a message sent at the first opportunity arrives. The
argument has three parts:

1. *Beliefs factor.* The probability of a pair is the probability of the program
   history times a weight of the record. So at a player's turn, the belief about the
   program is the one the program's equilibrium has.
2. *Values factor.* An option is worth $e+(1-f)(v-e)$: $e$ is the payoff after a
   failure, $v\ge e$ the program's continuation value, and $f$ the probability that
   the option fails, which depends on the record only.
3. *One lottery serves all.* Players who see the same deliveries share one lottery
   over options, whatever else they know. If the lottery is best on average, it is
   best for each of them, because $f$ is the same for all and $v\ge e$.

Then a ledger only has to be shown to be such a game, one step at a time. The direct
stage proves these three parts as well, but on the ledger itself, with estimates
along the way and by exchanging hidden values between histories.

*Done when* the direct stage is an instance of this theorem and the code it covers is
deleted.

*Replaces* the direct stage: most of the
[beliefs](../Vegas/Game/OnePacket/Beliefs.lean) and
[incentives](../Vegas/Game/OnePacket/Incentives.lean) of the one-packet game, and the
exchange of hidden values in packets, states and histories.

*Status:* the theorem about delivered games is proved
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_sequentialEquilibrium`,
and `GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_law` for the results),
in about 3,200 lines that mention no ledger. It covers any finite number of late
chances. The one-packet game of a program is proved to be a delivered game
(`Vegas.delivery_laws`) in which a failure costs what the theorem asks
(`Vegas.delivery_stakes`). What is left is to derive the statement of the direct stage
from the two, and then to delete the direct stage. So far these modules only add code.

*Open:* the same step for equilibria in which players withhold on purpose. There
only results can be kept, and correlated information is known to break it
(`Vegas.LateDrop.exists_result_lost`).

### 3. Several late chances

For play that follows the rules this is part of item 2. It remains a separate item
for equilibria that include withholding.

The ledger activates a player repeatedly before a deadline. Deadline games give
one late chance per event, with an inclusion probability that depends only on
public history.

*Done when* the late-message theorem covers finitely many chances per event, and
the resulting game of a program is its one-packet game with no pending message
shown.

*Risk:* the time of a late message can carry information. In the late-opening
ledger, types separate by when they send
([timing](../Vegas/Examples/LateOpeningLedger/TimingChoice.lean)). That game has a
forfeit and visible pending messages, so it does not refute this step.

### 4. A class of programs

Turn every program of a class into a deadline game. The first class to try has
program order, private inputs that are independent given the public ones, guards
that the owner can check from public results and its own record, and a fixed
payoff after a failure.

*Done when* the first two steps of the table hold for these programs, as
corollaries of the deadline-game theorems.

Odds–Evens leaves these questions open, because it has no private inputs, no
public randomness, and guards that accept everything:

* The source draws private inputs together at the start. A deadline game starts
  with empty private logs, so each input has to become a first event of its
  owner. That splits one draw into several steps, which the theorem about forced
  moves does not cover.
* A guard can reject an opening, and then the player fails although it acted. A
  deadline game has no such event.
* The proof for Odds–Evens lists the stages of play. For a class it has to go by
  recursion on the program.

It is best to start with programs that have neither private inputs nor rejecting
guards. That tests the recursion alone.

*Replaces* the hand-written stages of Odds–Evens. The files of
[that example](../Vegas/Examples/DeadlineOddsEvens.lean) other than the game and
its results are deleted when the general theorem covers it.

### 5. Composition

Join the result with the checked step for forbidden packets.

*Done when* the paper's theorem follows from the tower with its present statement,
or the statement is changed on purpose.

### 6. Removal

*Done when* the direct first stage and the code that only it used are gone, and
the paper describes the new proof.

The theorems about [shared signals](../Vegas/Game/SharedSignalImplementation.lean)
and the [example with correlated bits](../Vegas/Examples/CorrelatedInitialBits.lean)
go in this step too. They served to get around a condition on private information
that the paper's theorem no longer has.

## Clients

A client language should descend the same steps. The question at each step is
which decisions of a client survive unchanged.

| Step adds | What happens to a client's decisions |
| --- | --- |
| omitting and withholding | kept before any failure; only play after a failure is new |
| late messages | may have to change where nobody expected a failure |
| seeing pending messages | not known |
| forbidden packets | kept, up to renamed packets |

For Nash equilibrium the clients compiled from a profile work all the way down if
nobody prefers to fail (`Vegas.Paper.audited_ledger_nash_iff`). For sequential equilibrium no countable client
language covers every audit (`Vegas.Paper.offPath_audit_outside_client_code`), so
the client side needs either a restricted class of audits or an approximate
statement.

*Next:* state the first row as a theorem about clients of deadline games. It
should follow from `Vegas.RecordGame.Exit.exists_same_play`. Not started.

## Beside the route

* **Concurrency.** Running independent events out of program order preserves Nash
  equilibrium (`Vegas.Paper.concurrent_ledger_nash_iff`). Sequential equilibrium
  is open. The tower stays in program order until it reaches the ledger.
* **New equilibria.** No step says whether the added operation creates results
  that the smaller game did not have. The passage from the Odds–Evens program to
  its deadline game creates none.
* **Necessity.** It is open whether the first step needs that nobody prefers to
  fail, and whether the late-message step needs the fixed payoff when no pending
  message is shown.

## Keeping this page current

A commit that checks, refutes or reorders a step updates this page as well. "Checked"
means a Lean theorem that is named here. Anything else is marked as open, as a
hand argument or as a guess. A refuted item moves to "What is settled" with the
theorem that refutes it.

New code for the tower names what it will replace. If it replaces nothing, this
page says why it is needed. An item that has a replacement is not done until the
old code is deleted.
