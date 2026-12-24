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
The tower should add two things to it:

* an explanation of which ledger operation needs which condition;
* equilibria in which players withhold on purpose. The paper leaves these open
  for sequential equilibrium.

## The steps

"Deadline games" are the abstract model of the tower. "Programs" are compiled
source programs.

| Step adds | Condition | What it keeps | Deadline games | Programs |
| --- | --- | --- | --- | --- |
| omitting and withholding | nobody prefers to fail | results, and play before a failure | checked | checked, with a forfeit as large as the payoff range |
| late messages that can be lost | independent private information, a fixed payoff after a failure | results | checked, one late chance per event | only together with the next step, and only for play that follows the rules |
| seeing pending messages | not known separately | not known separately | not expressible | only together with the step before |
| forbidden packets | a funded audit | play, up to renamed packets | not needed | checked, from any equilibrium of the game above it |

The checked entries are `Vegas.DeadlineGame.Deterrent.results_withhold`,
`Vegas.DeadlineGame.results_subset`,
`Vegas.Paper.intended_forfeit_sequentialEquilibrium_preserved`,
`Vegas.Paper.intended_onePacket_preservation` and
`Vegas.Paper.funded_onePacket_lift`.

The game above the last step is the paper's one-packet game. So the missing part
of the tower lies between the game with disqualification and the one-packet
game, for equilibria that may include withholding.

Seeing pending messages is a different kind of step. It adds information and no
new actions.

## What is settled

These results restrict the design of every later step.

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

The order is by dependency. Each item says when it is done.

### 1. One program as a deadline game (next)

Relate the Odds–Evens source program to
[Odds–Evens with deadlines](../Vegas/Examples/DeadlineOddsEvens.lean).

*Done when* the game with disqualification of the program and the deadline game
without late messages have the same laws of results in sequential equilibrium.

The point is to find where the two definitions disagree. Differences known so
far:

* The source draws private inputs together at the start. A deadline game starts
  with empty private logs, so each input has to become a first event of its owner.
* The source completes the events of a failed player as failures. A deadline game
  gives them a fixed result.
* The source can offer an unopenable binding. A deadline game cannot, so the
  comparison should use the admission rule without it.

### 2. A class of programs

Turn every program of a class into a deadline game. The first class to try has
program order, private inputs that are independent given the public ones, guards
that the owner can check from public results and its own record, and a fixed
payoff after a failure.

*Done when* the first two steps of the table hold for these programs, as
corollaries of the deadline-game theorems.

### 3. Several late chances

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

### 4. Seeing pending messages

Let some players see a message before it is included or lost. A record game
cannot express this, because one move would then change several private records.

*Done when* there is either a theorem with a stated condition or a small
counterexample. Start with a counterexample search on one late event with one
observer. This is the most uncertain item, and the shape of the final theorem
depends on it.

### 5. Composition

Join the result with the checked step for forbidden packets.

*Done when* the destination theorem is checked, and a comparison with the paper's
theorem says which programs and equilibria each one covers.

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
  that the smaller game did not have.
* **Necessity.** It is open whether the first step needs that nobody prefers to
  fail, and whether the late-message step needs the fixed payoff when no pending
  message is shown.

## Keeping this page current

A commit that checks, refutes or reorders a step updates this page as well. "Checked"
means a Lean theorem that is named here. Anything else is marked as open, as a
hand argument or as a guess. A refuted item moves to "What is settled" with the
theorem that refutes it.
