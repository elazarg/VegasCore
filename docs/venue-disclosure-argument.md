# Certified disclosure on the periodic venue ledger

Every raw sequential equilibrium that preserves the selected mixed source
outcome law requires Alice's nominal deposit to be at least 50. The result
holds for every nonnegative Bob deposit. At zero deposits, the compiled
clients are Nash against arbitrary ledger packet policies. The separation
concerns the full typed outcome distribution of the selected equilibrium.
[Ledger deposit theorem](../VegasExamples/Coordination/DepositBound.lean) ·
[Unaudited Nash theorem](../VegasExamples/Coordination/DisclosureIncentive.lean).

## The incentive comparison

Alice binds to opera and attaches her opening certificate to the binding.
She then follows her assessed strategy. This disclosure incurs exactly one
quarter of her nominal deposit on every continuation. If Bob matches, Alice
receives 16 before the audit. The selected source distribution gives her
expected gross payoff 7/2. Nonnegative charges bound her equilibrium net
payoff by the same amount. Root optimality therefore requires
$16-d_A/4 \le 7/2$, or $d_A \ge 50$.
[Certificate and audit charge](../VegasExamples/Coordination/CertifiedBinding.lean) ·
[Root comparison](../VegasExamples/Coordination/DisclosureIncentive.lean).

The proof also quantifies how often a continuation would have to mismatch
to deter this deviation. Alice earns one if Bob publishes the contrary
venue, sixteen if he matches, and twenty if he is disqualified. Consequently a
preserving assessment would need a contrary publication with probability
at least $(50-d_A)/60$. At zero deposit this would require five mismatches
in six. Sequential rationality instead gives matching with probability one.
[Ledger mismatch bound](../VegasExamples/Coordination/MismatchIncentive.lean) ·
[Induced matching](../VegasExamples/Coordination/DepositBound.lean).

## Why Bob matches off path

1. **Alice opens.** After the certified binding, Alice can open the
   retained handle. At her last useful opportunity successful publication
   beats default, even allowing Bob any admissible continuation. The audit
   is already sunk. The strict payoff comparison excludes a missed opening
   throughout her information set, and the periodic ledger includes the
   timely matching opening.
   [Final decision](../VegasExamples/Coordination/FinalDecision.lean) ·
   [Sender continuation](../VegasExamples/Coordination/SenderContinuation.lean).
2. **Bob can respond.** The first processing slot accepts Alice's binding.
   Bob may already have sent a packet in cycle one. It lacked the
   prerequisites for any of his own events and is rejected even if it waits
   in the queue. At his cycle-three activation Bob sees Alice's certificate,
   has an available candidate slot, and has time to bind and open opera.
   [Receipt](../VegasExamples/Coordination/BindingReceipt.lean) ·
   [Receiver activation](../VegasExamples/Coordination/ReceiverActivation.lean).
3. **Matching is optimal.** Bob's repair binds opera at a fresh slot and
   opens it at his last useful activation. It adds zero audit charge when he
   previously stayed silent. If he sent an early packet, his whole-batch
   charge is already fixed. Matching therefore achieves the maximum possible
   net payoff on his information set. Any contrary publication or disqualification
   earns strictly less. Every continuation from a history he gives positive
   belief must match.
   [Binding and opening repair](../VegasExamples/Coordination/BindingRepair.lean) ·
   [Receiver optimality](../VegasExamples/Coordination/ReceiverOptimality.lean).
4. **The forced histories have positive belief.** Every history consistent
   with the posted certificate at clock three contains the same first Alice
   action at the same information set. Its likelihood cancels from Bayes'
   rule in the fully mixed perturbations. Histories reached with positive
   probability when forcing that action retain positive assessed belief,
   even if Alice never discloses in equilibrium. The ledger deviation
   agrees in law with this single behavioral change.
   [General belief lemma](https://github.com/elazarg/GameTheory/blob/c797e9bc296a7c7f7e8b956e8db07b4ad706d802/GameTheory/Analysis/Protocol/Beliefs/ObservedFirstAction.lean) ·
   [Ledger certificate identification](../VegasExamples/Coordination/CertificateExposure.lean) ·
   [Equality of prefix laws](../VegasExamples/Coordination/ForcedDisclosure.lean).

## Scope of the bound

The general comparison requires $\theta d_A \ge U-V$ when a deviation earns
gross payoff $U$, the selected equilibrium earns at most $V$ net, and the
deviation incurs a charge of $\theta d_A$. Here $(U,V,\theta)=(16,7/2,1/4)$.
The necessity theorem leaves open whether the endpoint 50 suffices. The
existing uniform funding construction gives a sufficient deposit of 80.
[Venue ledger](../VegasExamples/Coordination/Ledger.lean).

Varying Alice's payoff and Bob's source mixing probability gives a family
requiring at least $80(1-t)^2$ out of the certified 80. Ratios arbitrarily
close to one suffice to rule out every uniform discount. The exact threshold
for the original 50-to-80 example remains a separate question.
[Rare-opera family](../VegasExamples/Coordination/RareOperaDeposit.lean) ·
[Sharp compiler theorem](semantic-client-compiler.md#necessary-funding-for-the-compiler).
