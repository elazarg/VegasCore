# Rational source strategies and off-path client decisions

**Question.** If every row of the supplied source equilibrium is an explicit finite rational distribution, does every funded count-audited service admit a sequential-equilibrium client completion with finite rational rows at every native callback?

**No.** A deterministic source suffices. In the service below, one legal off-path continuation forces two clients to transmit with probability $1/\sqrt{2}$. The initial distribution, source sample, packet-delivery rule, roster, audit probabilities, gross payoffs and deposits all have rational data. The conclusion concerns exact bounded-ticket callbacks and sequential equilibrium with consistent beliefs.

## Source and service

There are four clients, $X,Y,C,D$. The source samples the constant Boolean false, then returns. Its unique menu choice at every view is the inactive choice, represented by a single ticket. All source and exit utilities are zero. The public roster calls $X,Y,C,D$ twice in that order before servicing the sample. Each callback can send one packet or stay silent. Put one prepared slot in the raw menu and give it an empty catalogue of opening values. These bounds cover the source because it has no binding, publication or initial input.

A marker from $i$ is a commitment naming the chance event and $i$'s own prepared slot zero. This is available in the raw menu at every callback. No player owns the chance event, so the count verdict rejects the marker regardless of token, earlier traffic or subsequent traffic.

The transport discloses nothing during the first pass. At the start of the second pass it tests whether the four first-pass calls sent their respective markers. The transport reads the signed calls and the admissions count at the fifth command's entry. That snapshot prevents later packets from changing the test. When it succeeds, each second-pass callback learns the other three first-pass envelopes. Later envelopes stay private. All eight callbacks occur for every response profile. Sampling, the clock step and expiry after the roster introduce no further player decisions.

For settlement, set $b_i=1$ exactly when the authenticated evidence contains a packet from $i$ with serial one. On the marked branch this is exactly the decision to send a second packet, irrespective of its contents. Define the integer score of a silent player to be zero. The score of a sender is given in the table.

| Sender | Score for sending, on a pure profile |
| --- | --- |
| $X$ | $1-2b_C$ |
| $Y$ | $1-2b_D$ |
| $C$ | $2b_X b_Y-1$ |
| $D$ | $b_Y-b_X$ |

For each run the audit draws one uniform ticket from $0,1,2,3$. For a player with score $s$, retain that player's actual evidence on the first $2-s$ tickets and deliver every retained report on time. Ticket zero retains all evidence, so every violation has observation coverage at least $1/4$ and conditional delivery coverage one. Deposits are one. Gross payoffs are identically zero on both menus, which verifies funding. On the marked branch each player already has a forbidden packet, so the expected settled payoff on a pure continuation is exactly $(s-2)/4$. The common ticket can correlate players' bills. It is drawn at settlement and the individual expected-utility comparisons use only each player's own collection probability.

## Why the continuation has independent play

Consider the history just after the fourth marker. Each marker is legally available even if its sender would have preferred silence. The initial state, activation commands and first-pass delivery are deterministic. The first-pass actor has no previous callback, ledger packet or leaked packet. The empty value catalogue precludes an auxiliary opening and an owned evidence request. With no known packets, forwarding is unavailable. Therefore the public marker determines the entire raw response, and the four markers determine a single legal history $h$. This history has positive probability under every completely mixed perturbation.

At each subsequent decision below $h$, the actor remembers its first response and learns the other three fixed marker envelopes. That observation can only occur below $h$. Earlier second-pass submissions have no effect on this actor's application view, receipts or recall. Delivery still selects the same marker identifiers and the earlier submissions have fresh serials. Thus there is one second-pass information site per player below $h$ and every continuation from $h$ visits each site exactly once. All remaining decisions are hidden from subsequent actors. Conditional on entry, the four responses are independent draws from these four behavioral rows. Mapping a raw action to its send bit commutes with these independent draws, even when a row splits its send probability among several packet or evidence choices.

This also determines beliefs **at zero equilibrium reach**. In any fully mixed approximating profile, the reach weight of a history at one of the four sites factors as the reach of $h$ times its conditional continuation weight from $h$. The weights of the site's histories conditional on $h$ sum to one because the roster always visits that site. The common, positive factor cancels from Bayes' rule. The remaining weights are finite products of callback probabilities and are continuous, so the same equality holds in the limiting assessment. Consequently every player evaluates a switch to silence or to the fixed marker against exactly the other three behavioral rows. These are legal whole-policy deviations, obtained by changing the response at that player's second-pass site alone. There is no later decision by that player. This gives the two pure best-response comparisons in the table game for *every* native sequential equilibrium.

## The forced probabilities

Write $x,y,c,d$ for the four send probabilities. After removing the positive affine payoff transformation, the gains from sending are $1-2c$, $1-2d$, $2xy-1$ and $y-x$. A positive gain forces transmission with probability one. A negative gain forces silence.

If $y>x$, then $D$ sends, so $Y$ stays silent and $y=0$, a contradiction. If $y<x$, then $D$ stays silent and $Y$ sends, giving $y=1$, also a contradiction. Hence $y=x$. If $2x^2>1$, then $C$ sends and $X$ stays silent. If $2x^2<1$, then $C$ stays silent and $X$ sends. Both contradict the corresponding inequality. Therefore $2x^2=1$ and $x=y=1/\sqrt{2}$. The profile with those probabilities and $c=d=1/2$ makes every player indifferent, so the stage has an equilibrium. Native equilibrium existence also follows from the checked source preservation theorem for this funded specification.

In a bounded-ticket row the total probability of sending is the number of tickets producing any transmission divided by the ticket bound. It is rational. In particular, no choices of raw packet aliases can realize the two required irrational probabilities. Silence everywhere suffices to reproduce the clean source run. The obstruction comes from requiring sequential incentives at the four off-path callbacks. It does not establish an obstruction to clients with almost-surely terminating adaptive randomness, or to a service that fixes collection after the first violation.

## Lean coverage

Every certified completion of the supplied deterministic source assessment fails the bounded-ticket representation premise. `no_rational_completion` quantifies over every `ClientCompilation auditedSpec assessment`. The type is inhabited by `native_equilibrium_exists`. [End-to-end theorem](../Vegas/Examples/OffPathAudit/Equilibrium.lean) · [Existence](../Vegas/Examples/OffPathAudit/Callbacks.lean)

The reusable theorem `belief_map_eq_runFrom_public_prefix` identifies the entire posterior history distribution at a decision reached surely at a fixed time from a common ancestor. In this service, `marked_ancestor` identifies that ancestor from every relevant observation, and `posterior_control` computes its four projected control laws. The proof of `marked_best_response` uses sequential consistency and sequential rationality from the actual native equilibrium. It works for every evidence service on the same roster and zero-gross-payoff source. [Posterior theorem](../GameTheoryExtensions/Analysis/Protocol/PublicPrefixBelief.lean) · [History recognition](../Vegas/Examples/OffPathAudit/History.lean) · [Physical control laws](../Vegas/Examples/OffPathAudit/DecisionLaw.lean)

For the four-ticket audit, `irrational_compiled_sendRate` proves the first compiled client's transmission probability is irrational. `profitable_native_deviation` also gives a strict physical deviation from the marked control for every rational profile, including profiles presented independently of any assessment. [Native settlement](../Vegas/Examples/OffPathAudit/Settlement.lean) · [Source and funding](../Vegas/Examples/OffPathAudit/Service.lean) · [Audit](../Vegas/Examples/OffPathAudit/Audit.lean)
