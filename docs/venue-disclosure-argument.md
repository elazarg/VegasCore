# Certified disclosure on the periodic venue ledger

The argument gives a deposit lower bound for the periodic raw game. The
initialized receipt, binding knowledge, saturation of Alice's charge, and
fixed-client payoff identities have Lean proofs. Lean also checks settlement of a timely acceptable call and identifies the
response that must have succeeded if its owner survived the final callback.
At the final openable callback after a certified commitment, sequential
rationality excludes every response that misses the sender’s opening, on the
entire information set. Extending this local result through expiry and proving
the receiver’s matching incentive are separate obligations.
[Receipt and binding knowledge](../Vegas/Examples/Coordination/BindingReceipt.lean) ·
[Fixed-client payoffs](../Vegas/Examples/Coordination/MatchingClient.lean).

## Sequential rationality and irreversible transitions

Let an information site be visited by a policy profile that uses the assessed
local law for player i. The other players may use arbitrary policies, and the
actual history may have zero probability in i's assessment. If the protocol has
decision recall, then conditioning the assessed continuation on any supported
current choice attains the site's assessed value. Therefore, a choice whose
whole assessed continuation pays at most L at **every** compatible history
has zero assessed mass whenever one legal replacement policy pays at least
H > L at every compatible history. The replacement may be a continuation
policy that plays several later decisions. It must be the same policy for the
whole site.

Consequently, a region of histories that contains the starting history and has
the intended terminal property is an invariant if its environment and other
players' steps cannot leave it, and every choice by i that can leave the region
is excluded by such a uniform comparison. Both claims are support statements.
This uses local optimality even on paths reached only after the other player's
deviation. The second application, for Bob, uses the first invariant, for
Alice, under every Bob continuation.
[Generic support invariant](../GameTheoryExtensions/Analysis/Protocol/SequentialSupportInvariant.lean).

## Periodic service geometry

At a callback in cycle k, every packet from earlier cycles has been processed.
An activation creates at most one submission. The horizon has a capacity of
at most 64 submissions and 64 processing slots per block, so every current
packet is handled in cycle k+1 before the expiration checks and before any
new callback. A ready event with activation clock c accepts a packet from
this callback when k+1 < c+6. The last useful callback is the greatest odd
k ≤ c+4. No callback after that can produce timely inclusion. An earlier
packet with no readiness token cannot be promoted by later readiness.
[Callback calendar](../Vegas/Pending/PeriodicServiceOpportunity.lean) ·
[Pending-packet age](../Vegas/Pending/PeriodicServicePending.lean).

In this four-event serial graph, an event can be completed before its owner
transmits a usable call only by expiry or automatic completion of a defaulted
owner. An event newly activated at clock c has a useful callback after c,
even if it became ready after that cycle's callbacks. The horizon suffices
by the completion contract. For bindings, native acceptance can fix an
unopenable candidate, but a matching openable candidate yields the matching
bit. For either reveal, a valid opening of the associated Boolean candidate
succeeds because the guard is true. A wrong or unauthenticated attempt
cannot change the successful binding, and cannot produce a failure
publication by acceptance. It can consume its callback.

For the history invariants, include a timely pending packet that will accept in
the next block as a feasible completion. This covers the interval between
transmission and receipt. When waiting is still feasible, the remaining
option is a later timely callback. This makes feasibility a property at
every transition, including expiry and intermediate queue processing.

At a useful callback the owner knows the clock, readiness, accepted handle,
the values and availability of their candidates, and their emitted packets.
For the four-event program these observations decide whether a raw action
finishes the event at the next block, whether it spends a prepared slot,
and whether another useful callback remains. An already pending packet
from the other player in the same cycle is immaterial to the current event. Its sender cannot complete the ready
owned event, and no other owned event is ready. This point must be proved on all histories of the site.

## Alice opens after disclosure

The deviation replaces only Alice's first response, with the certified opera
binding. Her actions thereafter use the assessment. Bob's first callback can
send one unsolicited packet, but it cannot interfere with this binding.
The receipt fixes Alice's opera handle and puts its certificate on the public
ledger. From then on her candidates retain the authentic opening. Her only
remaining owned event is her reveal. Bob can choose when to commit or default
within his commitment window. Either way Alice's reveal becomes ready.

After the receipt Alice's charge is exactly dA/4 at any terminal extension.
If her reveal is still unfinished at its last useful callback, an authentic
opera opening now guarantees a gross payment of at least 1, irrespective of
Bob's present and later policies. Any action that misses the opening there
causes her default and has gross payoff 0 at every compatible history. The
uniform gap excludes all those actions. Earlier own actions either succeed or
leave the same authentic handle for later. In particular the argument applies
at histories reached against arbitrary Bob continuations, including histories
that were off path under both clients.

## Bob matches and opens

His binding becomes ready at clock 2. His first useful callback after the
receipt is in cycle 3, with at least one fresh prepared slot since the only
earlier callback was in cycle 1 and one submission can register at most one
candidate. His last useful binding callback is in cycle 5.
[Candidate recall and fresh slots](../Vegas/Pending/ReactiveCandidateBudget.lean).

Maintain that Bob has either fixed opera or can still fix it. In an unfinished
binding at a useful callback, feasible opera means an unused fresh or matching
openable prepared handle. Every action that irrevocably loses this option
binds a mismatching or opaque candidate, spends the last feasible candidate
on another call, or reaches the last callback without a matching accepted
commitment. The first two may happen before the
last callback. Once opera is accepted, maintain the corresponding feasible
opening until the last useful reveal callback, exactly as for Alice.

A legal replacement binds opera immediately with a feasible candidate and
opens that candidate at the next useful reveal opportunity, or just opens it
if already bound. It stays silent at every other callback through termination. The policy selects the handle from the player's own view
and own recall. Every Alice continuation using her assessed law after the certified binding publishes
opera by the first argument. At a Bob binding site her reveal is still
not yet ready. At a Bob reveal site reached in the argument,
her successful publication is already public. These facts also apply to every
hidden history compatible with the corresponding site. The replacement
therefore guarantees Bob's gross payoff 4. Any choice that irrevocably loses
coordination gives at most 1 against those same Alice continuations. This
includes the possibility that Bob never publishes and receives zero on exit.

For the audit comparison, if Bob already has a forbidden packet, his expected
charge is sunk at dB/4 in either continuation. Its existence is determined by
his own recall and the count verdict on earlier packets by the same sender.
[Charge from recall](../Vegas/Pending/ThinnedCountCollection.lean) ·
[Sunk charge](../Vegas/Pending/PersistentCountCharge.lean).
Otherwise, no earlier permitted Bob binding can have failed at a useful
callback while the binding remains ready now. Such a packet's token,
ownership, unused handle and timely inclusion suffice for receipt with
acceptance, even if the handle is opaque. With a clean prefix the first
matching binding uses a fresh slot and no evidence on the binding. For the
reveal, the only earlier permitted Bob commitment names the accepted handle.
A prior permitted reveal would therefore have used that handle and have
succeeded if the reveal is still ready at the current useful callback.
Thus the replacement's binding and opening, or just opening, add no count
violation on a clean prefix. The alternative has net payoff at least
4 minus the known sunk charge, while a losing action has net payoff at most
1 minus that charge for $d_B\ge 0$. Both bounds hold on the whole information
set. With the uniform gap, Bob retains feasibility up to each deadline,
and both publications succeed with opera.

## Contradiction and scope

Alice's certified deviation matches opera under every raw sequential
assessment. It pays $16-d_A/4$. A raw equilibrium preserving the chosen mixed
typed outcome law gives Alice at most 7/2, since her gross expectation on that
law is 7/2 and charges are nonnegative. Sequential equilibrium implies root
Nash here, so no raw sequential equilibrium preserves that law for
$0\le d_A<50$ and $d_B\ge0$. This establishes a lower bound. The uniform
funding result at 80 is the existing sufficient condition.

The same argument works whenever the sender's successful publication strictly
beats exit whenever the receiver deviates, after successful sender publication the receiver strictly prefers a coordinated
publication to every result with coordination lost, and the continuation repair
can keep the same sunk charge. If the certified coordinated outcome pays the
sender $U$, the intended net payoff is at most $V$, and one saturated violation
is collected with probability $\theta$, preservation requires $\theta d_A\ge U-V$.
For $\theta>0$ this is $d_A\ge(U-V)/\theta$. When $\theta=0$ and $U>V$, no finite
deposit satisfies the comparison. The venue's numerical constraints follow
by taking $U=16$, $V=7/2$, and $\theta=1/4$.

The argument separates three reusable claims. A finite sequential assessment
preserves a support invariant when every boundary-crossing own action admits
a uniform continuation gap. A periodic service has a last timely callback and
receipts every packet at the next processing block. A capped count audit is
sunk once an own violation occurs and otherwise stays zero under count-permitted
traffic. The venue example supplies the four-event graph, viable candidate
invariants, outcome payoffs and the initialized certificate.

## Lean application

At an owner's callback every earlier submission from that owner has left the
queue. A processing block therefore contains at most one packet per sender.
At a solitary event, foreign packets ahead of the owner's call leave its
handler result unchanged. An acceptable call for an unfinished event that
is still within its deadline at the start of the block receives a positive
receipt and produces the native update at its queue position.
[Callback recall](../Vegas/Pending/PeriodicCallbackRecall.lean) and
[block acceptance](../Vegas/Pending/PeriodicServiceAcceptance.lean).

The [settlement theorem](../Vegas/Pending/PeriodicCallSettlement.lean) covers
retries after arbitrary earlier traffic. A due event has a recorded final
timely response, and survival identifies its applied envelope. For either
venue reveal that envelope must open the retained handle to the bound Boolean.
At cycle 3 the least fresh serial is at most one.
[Final callback](../Vegas/Pending/PeriodicLastCallback.lean) ·
[Venue openings](../Vegas/Examples/Coordination/Opening.lean) ·
[Fresh serial bound](../Vegas/Pending/PeriodicCandidateSupply.lean).

The [native payoff identity](../Vegas/Examples/Coordination/Settlement.lean)
applies on every terminal raw history. The [final decision theorem](../Vegas/Examples/Coordination/FinalDecision.lean)
uses the exact sunk charge and the actual accepted private opening to exclude
all missed responses, including at sites with zero assessment probability.

The [sender continuation theorem](../Vegas/Examples/Coordination/SenderContinuation.lean)
proves that Alice publishes her certified bit on every supported execution when
she resumes her assessed policy. Bob may use any admissible raw policy. The
proof works from any represented prefix carrying the certificate and the
accepted handle while Bob's binding is incomplete. An expired event leaves a
record of its last timely callback, where the local decision theorem excludes
a missed opening. [Expiry recall](../Vegas/Pending/PeriodicExpiryRecall.lean).

For a preserving native sequential equilibrium, after Alice's opera
certificate Bob must publish the contrary venue with probability at least
$(50-d_A)/60$. On a contrary publication Alice earns one. Every other
outcome gives her at least sixteen, including twenty if Bob defaults. The
expectation gap and the exact charge give the stated bound. At zero deposit
this requires a mismatch probability of at least $5/6$.
[Native mismatch bound](../Vegas/Examples/Coordination/MismatchIncentive.lean).

The receiver obligation is to prove matching under Bob's assessed policy,
including when he transmitted before Alice received her binding receipt.
His fixed client recovers to silence after such a transmission. At cycle 3 a fresh serial is at most one. On
any solitary binding event the least fresh slot secures the chosen typed
value at completion, even after earlier raw transmissions.
[Binding repair](../Vegas/Pending/PeriodicBinding.lean). The admitted repair then waits
for the final useful reveal and publishes that value on every supported
terminal execution. This holds from any represented timely binding callback
with room in the raw menu, against every admissible opponent and after
arbitrary earlier own submissions. [Native repair](../Vegas/Examples/Coordination/BindingRepair.lean).
If the owner enters with empty outgoing traffic, the repair pays zero audit
charge. Its only possible messages are a permitted binding and its matching,
certified opening. At another callback where the reveal is still ready, a prior
successful opening would already have settled. At the receiver's binding window, the repair attains the maximum payoff less
his sunk audit charge. Sequential rationality therefore forces him to publish
opera on every continuation of every positive-belief history at that site.
[Receiver optimality](../Vegas/Examples/Coordination/ReceiverOptimality.lean).

At cycle three, a posted certificate identifies the sender's entire first
action. Every receiver history reached with positive probability after forcing
that action has positive assessed belief. The proof cancels the likelihood of
the common first action in fully mixed perturbations, even when its limiting
probability is zero. [Observed first actions](../GameTheoryExtensions/Analysis/Protocol/ObservedFirstAction.lean).
[Native certificate exposure](../Vegas/Examples/Coordination/CertificateExposure.lean).

To obtain the deposit bound from these implications, the native calendar
must put every forced execution in the receiver window. The root deviation
law must also be connected to the continuation from the corresponding
positive-belief history.
[Root incentive comparison](../Vegas/Examples/Coordination/MismatchIncentive.lean).
