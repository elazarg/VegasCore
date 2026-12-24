# Strategic implementation

To compare preservation and impossibility, fix the target game, the observed
law, and the requirements on the implementing strategy or assessment. For
example, the [off-path audit](../Vegas/Examples/OffPathAudit/Implementation.lean)
admits a faithful sequential equilibrium. Requiring its entire raw strategy
to use rational menu rows makes implementation impossible. The game and the
intended joint law are identical in both statements.

## One question per intended equilibrium

An [ImplementationProblem](../GameTheoryExtensions/Analysis/Implementation.lean)
assigns each candidate an observable distribution and an equilibrium predicate.
The latter fixes the allowed deviations, payoffs and incentive tolerance.
For target problem `T`, intended law `μ` and fidelity predicate `F`,

| Statement | Meaning |
| --- | --- |
| `T.Implements μ F` | One candidate satisfies `F`, realizes `μ` and is an equilibrium. |
| `¬ T.Implements μ F` | Every candidate satisfying `F` and realizing `μ` fails equilibrium. |
| `T.Approximates μ F δ` | The same candidate satisfies fidelity and equilibrium and comes within total variation distance δ of μ. |
| `S.Preserves T R` | Each source equilibrium `a` has an implementation of `S.law a` with fidelity `R a`. |

At zero observation error, approximation is equivalent to exact implementation.
`Preserves.trans` passes the same intermediate equilibrium through both
relations, including off-path choices. `Approximates.trans` adds observation
errors. `Implements.weaken` lets a stronger witness discharge a weaker claim.
In the opposite direction, ruling out even outcome-only implementation rules
out every more restrictive implementation of that law.

The [Nash and SE adapters](../GameTheoryExtensions/Analysis/Protocol/Implementation.lean)
allow stochastic observations and separate the payoff from the readout.
For a deterministic readout use a point mass at the observed value.
`GameForm.preserves_of_gain_coverage` uses a source response to bound each
target deviation. `InformationModel.preserves_of_rootOrUnreached` uses
consistent target beliefs and comparisons at the root and unreached sites.
The sequential law uses terminal play, so it also covers well-founded
protocols without a uniform horizon. Both the
[fair wager](../Vegas/Examples/ArrivalIncentives.lean) and
[informed disclosure](../GameTheoryExtensions/Analysis/Protocol/DisclosureObstruction.lean)
obstructions directly negate `Implements`.

## Choosing the target and fidelity

| Target | Equilibrium and fidelity | Checked result |
| --- | --- | --- |
| [Native forfeit game](../Vegas/Game/NashImplementation.lean) | ε-Nash against arbitrary raw policies, prescribed first-turn clients, clean completion | [`native_compileIntendedExtension_implements`](../Vegas/Game/PrefixClientCorrespondence.lean) preserves the joint configuration and forfeited-payoff law. |
| [Concurrent ledger](../Vegas/Game/PrefixClientCorrespondence.lean) | ε-Nash in both directions against arbitrary raw policies, for any bounded payoffs under which failed reveals are unprofitable | `Vegas.native_compileIntendedExtension_isεNash_iff`, and up to 2δW for deferring clients in `Vegas.native_compileIntendedExtension_isεNash_approximate`. |
| Same native game with deferral | Prescribed clients, payoff width W and deferral error δ | [`native_compileIntendedExtension_approximates`](../Vegas/Game/PrefixClientDeferral.lean) gives observation error δ and Nash tolerance ε + 2δW. |
| [Program-order ledger](../Vegas/Game/IntendedLedgerNash.lean) | ε-Nash in both directions, for any payoffs under which defaults are unprofitable | `Vegas.AsyncServiceSpec.intended_firstTurnClientProfile_isεNash_iff`, against every physical policy with or without an audit, and up to 2δW for deferring clients. |
| [Audited ledger](../Vegas/Game/ClientImplementation.lean) | Bounded raw-menu SE, native assessment refinement, native SE, settled continuation correctness and clean supported play | `ClientSpec.preserves` implements every intended SE with `AssessmentFaithful`. |
| [Shared initial signal](../Vegas/Game/SharedSignalImplementation.lean) | Global bounded raw-menu SE and clean supported play | `SharesInitialSignal.preservesImplementation` combines component specifications with common evidence and deposits. It preserves the joint law without asserting global assessment refinement. |

A [ClientGame](../Vegas/Game/ClientSpecification.lean) fixes evidence and
deposits for the given runtime. Its observation samples settlement jointly
with the source configuration. Its incentive calculation uses expected
audited utility. One can therefore state an obstruction for a particular
game before proving anything about service or funding.

A `ClientSpec` contains this game and certifies its service and funding
conditions. `ClientSpec.implements_with_iff` turns faithful implementation with any
additional predicate on the assessment into existence of a
`ClientCompilation` whose assessment satisfies that predicate. This is how
the rational-row obstruction applies to **all** faithful witnesses.
Failure of a sufficient compiler hypothesis alone gives no obstruction.

## When impossibility implies a positive distance

[CompactLaws](../GameTheoryExtensions/Analysis/Protocol/ImplementationDistance.lean)
requires each sequence of eligible equilibrium laws to have a subsequence
converging to another eligible equilibrium law. If any eligible equilibrium
exists, `CompactLaws.exists_nearest` produces one whose distance to μ is the
smallest feasible error. With compactness, exact impossibility is equivalent
to exclusion of some positive error radius. If no candidate qualifies, every
radius is excluded and there is no nearest candidate.

For a well-founded sequential game with finite players and histories, closedness
of fidelity under convergence at decision sites suffices. The terminal
observation kernel may have an arbitrary discrete output type.
`ClientGame.not_implements_iff` applies this to outcome-only implementation
with finite nature. A restriction such as rationality needs its own analysis
because limits of rational rows can be irrational.

The [physical readout theorem](../Interaction/ReactiveImplementationDistance.lean)
uses the decoded clients' actual execution. In the
[late-opening ledger](../Vegas/Examples/LateOpeningLedger/ReadoutDistance.lean),
for every fixed nonnegative forfeit there is a reward in {2, 1/2} and a
builder probability strictly between zero and one that work for **all**
strictly funded deposits. For each such deposit a nearest physical SE exists
and has strictly positive distance from the intended typed readout. The
distance may depend on the deposit.

## When a single choice must meet many comparisons

[Finite minimax](../GameTheoryExtensions/Analysis/SimultaneousComparison.lean)
gives a common lottery meeting every comparison exactly when every lottery
of comparisons admits a pure response meeting the threshold on average.
Two applications identify what can go wrong with a proposed construction.

* [Observable charges](../GameTheoryExtensions/Analysis/CommonCharge.lean).
  Let Pᵢ and Qᵢ be the prescribed and deviating observation laws and gᵢ the
  base gain. One charge taking values in [0,D] covers every gain exactly when
  every lottery λ on comparisons satisfies
  **Eλ[g] ≤ D · TV(Σ λᵢQᵢ, Σ λᵢPᵢ)**.
  Mixing comes before taking distance. In the
  [opposing binary tests](../GameTheoryExtensionsTests/CommonCharge.lean),
  each deviation can be deterred separately, yet their fair mixture has
  positive gain and identical aggregate laws. When some observations are
  exempt, replace TV by the sum of positive probability increases outside
  that set. The same tests show that exempting a single observation can make
  a gain impossible to deter at any deposit.
* [Pooled decisions](../GameTheoryExtensions/Analysis/Protocol/PooledDecision.lean).
  At fixed beliefs and continuations, one lottery over shared options must
  be within the allowed regret of every pure response at each listed site.
  The dual test mixes pairs of sites and pure responses. A single failed
  test rules out every pooled lottery for those comparisons.

With finite histories and observations and decision recall,
[BehavioralAssessment.exists_charges_iff](../GameTheoryExtensions/Analysis/Protocol/CommonCharge.lean)
characterizes enforcement of a fixed assessment by one bounded terminal
charge per player. It requires consistency and
`BehavioralAssessment.SwitchGainsCovered`, the aggregate test for each
player's conditional pure switches, including at unreached sites.
Each player can have a different set of exempt observations. Taking every
exemption set empty gives the unrestricted total variation test.
In the [single-observation test](../GameTheoryExtensionsTests/SequentialIncentiveTransfer.lean),
both assessments exit immediately. Their root comparisons agree. Exempting
the only observation leaves no way to deter a profitable switch at the
unreached decision, so only the assessment prescribing reward passes.

For a given intended law, `exists_clean_implementation_iff` eliminates the
unknown charge from the implementation question. A faithful, consistent
assessment must realize the joint readout and base-payoff law and pass the
aggregate tests after exempting every observation on its initialized
support. These conditions are also sufficient. The exemption depends on
the same assessment used to compute the gains. Observations at an unreached
site can still be exempt if they also arise on supported play. This result
allows any bounded charge on the specified terminal observation. Realizing
one through the ledger's count audit requires separate evidence.

For the one-packet compiler,
[intended_onePacket_assessment_with_unreached_optimality](../Vegas/Game/OnePacket/Incentives/EquilibriumPreservation.lean)
retains a single consistent assessment and isolates pure comparisons at
zero-mass sites. The
[analysis of correlated private information](sequential-correlated-prior-analysis.md)
explains why a failure to pool across particular sites still leaves open
the possibility of other preserving equilibria.
