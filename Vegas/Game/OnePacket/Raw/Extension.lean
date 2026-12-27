module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Protocol.ContinuationHorizon
public import Interaction.Audit.Continuation
public import Interaction.Menu.LocalContinuation
public import Vegas.Ledger.Menu.AliasEquilibrium
public import Vegas.Ledger.Audit.OnePacketMenu

@[expose] public section

/-! # Sequential equilibria of the one-packet game under the count audit

The one-packet game restricts the bounded effective ledger to silence and to packets that the
count rule permits. Both have the same application, builder, observations, horizon and initial
law. The payoff is a state utility minus the deposit for each collected count charge.

The audit charges nobody in the one-packet game. An excluded response transmits a packet that the
rule forbids, and the packet stays forbidden. So coverage bounds from below the probability that
its sender is charged, whatever follows. If the rate times the deposit is at least what a player
can gain, then every sequential equilibrium of the one-packet game extends to the bounded
effective ledger and to the bounded raw ledger, with the same law of play and no charge on its
paths (`Vegas.Ledger.MessageBounds.onePacket_raw_sequentialEquilibrium`). A missed
binding is not charged. The utility can treat it as a disqualification.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}

omit [Fintype Player] in
open Classical in
/-- Committing, at an actual decision history, a response whose local
envelope the count verdict forbids gives the coverage product as a lower bound
on the expected collection, under arbitrary later behavioral policies of any
response menu. -/
theorem countForbidden_collection_committed [Finite Player]
    (menu : (reactiveApplication deadlines leaks).ResponseMenu)
    (initial : PMF (reactiveApplication deadlines leaks).State) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder)
    (certificate : (menu.protocol initial horizon builder).WellFoundedHistories)
    (collector : EvidenceCollector (CountEvidence graph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (profile : ∀ player, (menu.information initial horizon builder).BehavioralPolicy player)
    (history : (menu.protocol initial horizon builder).History)
    (who : Player) (remaining : Nat) (execution : (reactiveApplication deadlines leaks).Execution)
    (current : history.state = some ⟨remaining, some who, execution⟩)
    (info : (menu.information initial horizon builder).InfoState who)
    (choice : (menu.information initial horizon builder).Choice who info)
    (observed : (menu.information initial horizon builder).infoOf who history.trace = info)
    (material : (reactiveApplication deadlines leaks).Submission)
    (selected : choice.1 = some ⟨some material⟩)
    (forbidden : countPermits ((reactiveApplication deadlines leaks).outputs (execution.logs who))
      (localEnvelope deadlines leaks who (execution.logs who)
        (execution.observe (reactiveApplication deadlines leaks) who) material) = false) :
    observationRate who * deliveryRate who ≤
      expect ((menu.information initial horizon builder).runBehavioralTerminalFrom certificate
        (Profile.update (sig := (menu.information initial horizon builder).behavioralSignature)
          profile who ((profile who).commit info choice)) history)
        (fun final => TerminalAudit.charge (reactiveApplication deadlines leaks).stateTraffic
          (countAudit deadlines leaks collector.sample) final.state who) := by
  classical
  let : Fintype Player := Fintype.ofFinite Player
  subst info
  let app := reactiveApplication deadlines leaks
  let model := menu.information initial horizon builder
  let protocol := menu.protocol initial horizon builder
  let updated := Profile.update (sig := model.behavioralSignature) profile who
    ((profile who).commit (model.infoOf who history.trace) choice)
  let observe := fun final : protocol.History => app.stateTraffic final.state
  change observationRate who * deliveryRate who ≤
    expect (model.runBehavioralTerminalFrom certificate updated history)
      (fun final => TerminalAudit.charge observe (countAudit deadlines leaks collector.sample)
        final who)
  let rawTrace := menu.toRawTrace initial horizon builder history.trace
  have traceBound := app.trace_bound initial horizon builder rawTrace
  have traceLength : rawTrace.length = history.trace.length :=
    menu.toRawTrace_length initial horizon builder history.trace
  have positive : 0 < app.rank horizon history.state := by
    rw [current]
    change 0 < 2 * remaining + 1
    omega
  let fuel := 2 * horizon + 1 - history.trace.length - 1
  have fuelEq : 1 + fuel = 2 * horizon + 1 - history.trace.length := by
    dsimp only [fuel]
    omega
  have committed := menu.run_commit_response initial horizon builder profile
    history who remaining execution current choice ⟨some material⟩ selected
  change (model.runBehavioralFrom updated 1 history).map History.state = _ at committed
  have activeTrace : (app.protocol initial horizon builder).Trace
      (some ⟨remaining, some who, execution⟩) := current ▸ rawTrace
  have recalled := countRecall_history deadlines leaks activeTrace
  obtain ⟨inputs, fresh, _⟩ := countPermits_respond deadlines leaks execution recalled who material
  rw [model.runBehavioralTerminalFrom_eq_remaining certificate updated
    (menu.bounded initial horizon builder) history, ← fuelEq,
    model.runBehavioralFrom_add]
  refine expect_bind_ge_constant_on_support _ _ _ _
    (TerminalAudit.payoffIntegrable_charge _ _ _ _) ?_
  intro next supported
  have nextState : next.state =
      some ⟨remaining, none, execution.respond app who ⟨some material⟩⟩ := by
    have member : next.state ∈
        ((model.runBehavioralFrom updated 1 history).map History.state).support := by
      rw [PMF.support_map]
      exact ⟨next, supported, rfl⟩
    rw [committed] at member
    exact (PMF.mem_support_pure_iff _ _).mp member
  exact app.audit_collection_continuation menu initial horizon builder countPermits
    (fun left right message same => countPermits_congr left right message same)
    (countAudit deadlines leaks collector.sample)
      (fun who => observationRate who * deliveryRate who)
    (countAudit_collection deadlines leaks collector observationRate deliveryRate
      delivery_nonnegative coverage) updated fuel next
    ⟨remaining, none, execution.respond app who ⟨some material⟩⟩ nextState _
    (by rw [inputs]; exact List.mem_append_right _ (List.mem_singleton_self _))
    (by rw [fresh]; exact forbidden)

namespace MessageBounds

variable (bounds : MessageBounds graph) (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (builder : (reactiveApplication deadlines leaks).Builder)

/-- The one-packet game as an action restriction of the bounded effective
game. It changes no application state, observation, response or builder
step. -/
def onePacketRestriction :
    ((bounds.onePacketMenu deadlines leaks).information initial horizon builder).ActionRestriction
      ((bounds.menu deadlines leaks).information initial horizon builder) :=
  ReactiveApplication.ResponseMenu.IncludedIn.actionRestriction
    (bounds.onePacketMenu_in_effective deadlines leaks) initial horizon builder

/-- An excluded choice is, at a decision input, a transmission whose local
envelope the count verdict forbids against own earlier packets. -/
theorem onePacketRestriction_extra (who : Player)
    (site : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).InformationSite who)
    (action : ((bounds.menu deadlines leaks).information initial horizon builder).Choice who
      ((bounds.onePacketRestriction deadlines leaks initial horizon builder).site who site).1)
    (extra : action ∉ Set.range
      ((bounds.onePacketRestriction deadlines leaks initial horizon builder).choice who site.1)) :
    ∃ past view material, site.1 = some (past, view) ∧ action.1 = some ⟨some material⟩ ∧
      countPermits ((reactiveApplication deadlines leaks).outputs past)
        (localEnvelope deadlines leaks who past view material) = false := by
  let effective := bounds.menu deadlines leaks
  let included := bounds.onePacketMenu_in_effective deadlines leaks
  rcases site with ⟨info, occurs⟩
  cases info with
  | none =>
      obtain ⟨_, _, response, member⟩ := occurs
      cases member
  | some data =>
      change (effective.information initial horizon builder).Choice who (some data) at action
      change action ∉ Set.range ((included.actionRestriction initial horizon builder).choice
        who (some data)) at extra
      obtain ⟨response, value, available, absent⟩ := included.extra_choice_response
        initial horizon builder who data.1 data.2 action extra
      obtain ⟨material, sent, rejected⟩ := bounds.onePacket_extra deadlines leaks who data.1 data.2
        response available absent
      refine ⟨data.1, data.2, material, rfl, ?_, rejected⟩
      rw [value]
      rcases response with ⟨transmission⟩
      change transmission = some material at sent
      rw [sent]

/-- Exact assessment correspondence through the count-audit extension and
private raw-response aliases. Every retained decision law and belief is kept,
including at information sites outside the equilibrium path. -/
def ExtendsOnePacketAssessment
    (source : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment)
    (target : ((bounds.rawMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment) : Prop :=
  ∃ effective : ((bounds.menu deadlines leaks).information initial horizon
      builder).BehavioralAssessment,
    (bounds.onePacketRestriction deadlines leaks initial horizon builder).ExtendsProfile
      source.strategy effective.strategy ∧
    (∀ who site, effective.belief who
        ((bounds.onePacketRestriction deadlines leaks initial horizon builder).site who site) =
      (source.belief who site).map
        ((bounds.onePacketRestriction deadlines leaks initial horizon builder).informationHistory
          who site)) ∧
    target.strategy = (fun who => bounds.canonicalRawPolicy deadlines leaks
      initial horizon builder who (effective.strategy who)) ∧
    ∀ who (site : ((bounds.rawMenu deadlines leaks).information initial horizon
        builder).InformationSite who),
      (target.belief who site).map
          ((reactiveNormalization deadlines leaks).informationHistory (bounds.rawMenu deadlines
            leaks) (bounds.rawMenu_recall deadlines leaks) initial horizon builder who site.1) =
        effective.belief who ((reactiveNormalization deadlines leaks).site
          (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks)
            initial horizon builder who site)

open Classical in
/-- **One-packet equilibria extend to the bounded effective ledger.** Under
coverage of forbidden count evidence, if the coverage rate times the deposit
covers every difference from terminal one-packet utility to terminal
utility of the effective ledger, every sequential
equilibrium of the one-packet game under the utility extends to a sequential
equilibrium of the bounded effective ledger under the utility minus the
deposit for each collected count charge. The extension keeps the strategies
and beliefs at every one-packet site, has the same terminal law and the same
joint law of terminal history and realized payoffs, and charges nobody on its
paths. -/
theorem onePacket_sequentialEquilibrium_extends
    [(reactiveApplication deadlines leaks).FiniteNature initial builder]
    (collector : EvidenceCollector (CountEvidence graph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (utility : (reactiveApplication deadlines leaks).ProtocolState → Player → ℝ)
    (deposit : Player → ℝ)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀
      (compliant : ((bounds.onePacketMenu deadlines leaks).protocol initial horizon
        builder).TerminalHistory)
      (raw : ((bounds.menu deadlines leaks).protocol initial horizon
        builder).TerminalHistory) who,
      utility raw.1.state who - utility compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who) :
    let onePacket := bounds.onePacketMenu deadlines leaks
    let effective := bounds.menu deadlines leaks
    let restriction := bounds.onePacketRestriction deadlines leaks initial horizon builder
    let sourceCertificate := (onePacket.bounded initial horizon builder).wellFoundedHistories
    let targetCertificate := (effective.bounded initial horizon builder).wellFoundedHistories
    let observe := (reactiveApplication deadlines leaks).stateTraffic
    let audit := countAudit deadlines leaks collector.sample
    let payoff := TerminalAudit.utility utility observe audit deposit
    let settle := TerminalAudit.settlement utility observe audit deposit
    ∀ source : (onePacket.information initial horizon builder).BehavioralAssessment,
      source.IsSequentialEquilibrium
        (onePacket.decisionInformationAntichain initial horizon builder) sourceCertificate
        (fun who final => utility final.state who) →
    ∃ target : (effective.information initial horizon builder).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (effective.decisionInformationAntichain initial horizon builder) targetCertificate
        (fun who final => payoff final.state who) ∧
      restriction.ExtendsProfile source.strategy target.strategy ∧
      (∀ who site, target.belief who (restriction.site who site) =
        (source.belief who site).map (restriction.informationHistory who site)) ∧
      ((onePacket.information initial horizon builder).runBehavioralTerminalFrom
          sourceCertificate source.strategy
          (onePacket.protocol initial horizon builder).initHistory).map restriction.history =
        (effective.information initial horizon builder).runBehavioralTerminalFrom
          targetCertificate target.strategy
          (effective.protocol initial horizon builder).initHistory ∧
      ((onePacket.information initial horizon builder).runBehavioralTerminalFrom
          sourceCertificate source.strategy
          (onePacket.protocol initial horizon builder).initHistory).map
          (fun final => (restriction.history final, utility final.state)) =
        ((effective.information initial horizon builder).runBehavioralTerminalFrom
          targetCertificate target.strategy
          (effective.protocol initial horizon builder).initHistory).bind
          (fun final => (settle final.state).map fun payoffs => (final, payoffs)) ∧
      ∀ final ∈ ((effective.information initial horizon builder).runBehavioralTerminalFrom
          targetCertificate target.strategy
          (effective.protocol initial horizon builder).initHistory).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0 := by
  classical
  intro onePacket effective restriction sourceCertificate targetCertificate observe audit payoff
    settle source equilibrium
  let app := reactiveApplication deadlines leaks
  obtain ⟨target, targetSE, agrees, beliefs, laws, settled, clean⟩ :=
    restriction.sequential_equilibrium_extends_of_terminal_audit
      (onePacket.decisionInformationAntichain initial horizon builder)
      sourceCertificate targetCertificate (effective.uniformAssessment initial horizon builder)
      (effective.uniform_fullyMixed initial horizon builder)
      (effective.decisionRecall initial horizon builder)
      (fun final who => utility final.state who) (fun final who => utility final.state who)
      (fun final => observe final.state) audit (fun _ _ => rfl)
      (fun final who => bounds.onePacketMenu_countCharge_zero deadlines leaks initial horizon
        builder collector final who)
      (fun who => observationRate who * deliveryRate who) deposit
      deposit_nonnegative sufficient
      (fun profile who site action extra history => by
        rw [TerminalAudit.collection_probability]
        obtain ⟨past, view, material, input, chosen, rejected⟩ :=
          bounds.onePacketRestriction_extra deadlines leaks initial horizon builder who site
            action extra
        have observed : (effective.information initial horizon builder).infoOf who
            (restriction.history history.1).trace = (restriction.site who site).1 :=
          (restriction.observed who history.1).trans history.2
        have observedState : app.observe who (restriction.history history.1).state =
            some (past, view) :=
          (effective.info initial horizon builder who
            (restriction.history history.1).trace).symm.trans (observed.trans input)
        cases current : (restriction.history history.1).state with
        | none =>
            rw [current] at observedState
            cases observedState
        | some control =>
            rcases control with ⟨remaining, actor, execution⟩
            rw [current] at observedState
            by_cases active : actor = some who
            · subst actor
              simp only [ReactiveApplication.observe, ↓reduceIte, Option.some.injEq,
                Prod.mk.injEq] at observedState
              obtain ⟨rfl, rfl⟩ := observedState
              exact countForbidden_collection_committed effective initial horizon builder
                targetCertificate collector observationRate deliveryRate delivery_nonnegative
                coverage profile (restriction.history history.1) who remaining execution current
                (restriction.site who site).1 action observed material chosen rejected
            · simp only [ReactiveApplication.observe, active, ↓reduceIte] at observedState
              cases observedState)
      source equilibrium
  exact ⟨target, targetSE, agrees, beliefs, laws, settled, clean⟩

open Classical in
/-- **One-packet equilibria extend to the bounded raw ledger.** Under the
hypotheses of `onePacket_sequentialEquilibrium_extends`, and a utility that
ignores private response representations, every sequential equilibrium of the
one-packet game extends to a sequential equilibrium of the bounded raw ledger
under the utility minus the deposit for each collected count charge. Its law of
normalized play is the one-packet law of play, its joint law of normalized
terminal state and realized payoffs is the one-packet law of terminal state and
utility, and it charges nobody on its paths. -/
theorem onePacket_raw_sequentialEquilibrium
    [(reactiveApplication deadlines leaks).FiniteNature initial builder]
    (collector : EvidenceCollector (CountEvidence graph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (utility : (reactiveApplication deadlines leaks).ProtocolState → Player → ℝ)
    (normalized : ∀ state,
      utility ((reactiveNormalization deadlines leaks).state state) = utility state)
    (deposit : Player → ℝ)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀
      (compliant : ((bounds.onePacketMenu deadlines leaks).protocol initial horizon
        builder).TerminalHistory)
      (raw : ((bounds.rawMenu deadlines leaks).protocol initial horizon
        builder).TerminalHistory) who,
      utility raw.1.state who - utility compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who) :
    let onePacket := bounds.onePacketMenu deadlines leaks
    let raw := bounds.rawMenu deadlines leaks
    let sourceCertificate := (onePacket.bounded initial horizon builder).wellFoundedHistories
    let normalize := (reactiveNormalization deadlines leaks).state
    let observe := (reactiveApplication deadlines leaks).stateTraffic
    let audit := countAudit deadlines leaks collector.sample
    let payoff := TerminalAudit.utility utility observe audit deposit
    let settle := TerminalAudit.settlement utility observe audit deposit
    ∀ source : (onePacket.information initial horizon builder).BehavioralAssessment,
      source.IsSequentialEquilibrium
        (onePacket.decisionInformationAntichain initial horizon builder) sourceCertificate
        (fun who final => utility final.state who) →
    ∃ target : (raw.information initial horizon builder).BehavioralAssessment,
      bounds.ExtendsOnePacketAssessment deadlines leaks initial horizon builder source target ∧
      target.IsSequentialEquilibriumFor
        (raw.decisionInformationAntichain initial horizon builder)
        (fun who site => target.truncatedContinuationContext site
          (fun history => payoff history.state who) (2 * horizon + 1)) ∧
      (∀ final ∈ ((raw.information initial horizon builder).runBehavioral target.strategy
          (2 * horizon + 1)).support,
        ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
      ((raw.information initial horizon builder).runBehavioral target.strategy
          (2 * horizon + 1)).map (fun final => normalize final.state) =
        ((onePacket.information initial horizon builder).runBehavioral source.strategy
          (2 * horizon + 1)).map History.state ∧
      ((raw.information initial horizon builder).runBehavioral target.strategy
          (2 * horizon + 1)).bind
          (fun final => (settle final.state).map fun payoffs => (normalize final.state, payoffs)) =
        ((onePacket.information initial horizon builder).runBehavioral source.strategy
          (2 * horizon + 1)).map (fun final => (final.state, utility final.state)) := by
  classical
  intro onePacket raw sourceCertificate normalize observe audit payoff settle source equilibrium
  let effective := bounds.menu deadlines leaks
  obtain ⟨effectiveTarget, effectiveSE, strategies, beliefs, laws, _, clean⟩ :=
    bounds.onePacket_sequentialEquilibrium_extends deadlines leaks initial horizon builder
      collector
      observationRate deliveryRate delivery_nonnegative coverage utility deposit
      deposit_nonnegative
      (fun compliant deviating who => sufficient compliant
        ⟨(bounds.menu_in_raw deadlines leaks).history initial horizon builder deviating.1,
          deviating.2⟩ who)
      source equilibrium
  have truncated := (effectiveTarget.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    (effective.bounded initial horizon builder).wellFoundedHistories
    (effective.bounded initial horizon builder) _).mp effectiveSE
  obtain ⟨target, canonical, targetSE, rawBeliefs, stateDistribution⟩ :=
    bounds.exists_canonicalRaw_sequentialEquilibrium deadlines leaks initial horizon builder
      effectiveTarget (fun who state => payoff state who) truncated
  have observation (state : (reactiveApplication deadlines leaks).ProtocolState) :
      observe ((reactiveNormalization deadlines leaks).state state) = observe state :=
    (reactiveApplication deadlines leaks).stateTraffic_normalization
      (reactiveNormalization deadlines leaks) state
  have payoffInvariant (state : (reactiveApplication deadlines leaks).ProtocolState) :
      payoff ((reactiveNormalization deadlines leaks).state state) = payoff state := by
    funext who
    simp only [payoff, TerminalAudit.utility, TerminalAudit.charge, normalized, observation]
  have effectiveLaw := InformationModel.runBehavioralTerminalFrom_initHistory
    (effective.information initial horizon builder)
    (effective.bounded initial horizon builder).wellFoundedHistories effectiveTarget.strategy
    (effective.bounded initial horizon builder)
  have sourceDistribution := InformationModel.runBehavioralTerminalFrom_initHistory
    (onePacket.information initial horizon builder)
    (onePacket.bounded initial horizon builder).wellFoundedHistories source.strategy
    (onePacket.bounded initial horizon builder)
  have effectiveStates : ((effective.information initial horizon builder).runBehavioral
      effectiveTarget.strategy (2 * horizon + 1)).map History.state =
      ((onePacket.information initial horizon builder).runBehavioral source.strategy
        (2 * horizon + 1)).map History.state := by
    rw [← effectiveLaw, ← laws, sourceDistribution, PMF.map_comp]
    rfl
  obtain ⟨rawClean, rawSettlement⟩ :=
    TerminalAudit.settlement_transport_of_normalized_distribution
      (((effective.information initial horizon builder).runBehavioral
        effectiveTarget.strategy (2 * horizon + 1)).map
          (fun final : (effective.protocol initial horizon builder).History => final.state))
      (((raw.information initial horizon builder).runBehavioral target.strategy
        (2 * horizon + 1)).map
          (fun final : (raw.protocol initial horizon builder).History => final.state))
      normalize (by simpa only [PMF.map_comp, Function.comp_def] using stateDistribution)
      utility observe audit deposit normalized observation
      (fun state supported who => by
        rw [PMF.support_map, ← effectiveLaw] at supported
        obtain ⟨original, reached, rfl⟩ := supported
        exact clean original reached who)
  refine ⟨target, ⟨effectiveTarget, strategies, beliefs, canonical, rawBeliefs⟩,
    ?_, ?_, stateDistribution.trans effectiveStates, ?_⟩
  · simpa only [payoffInvariant] using targetSE
  · intro final reached who
    exact rawClean final.state (by
      rw [PMF.support_map]
      exact ⟨final, reached, rfl⟩) who
  · have transported := rawSettlement.trans
      (congrArg (PMF.map fun state => (state, utility state)) effectiveStates)
    simpa only [PMF.bind_map, PMF.map_comp, Function.comp_def] using transported

end MessageBounds

end Vegas.Ledger
