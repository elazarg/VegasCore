module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Alias.Nash
public import Interaction.Menu.ExtraResponse
public import Vegas.Game.OnePacket.Raw.Extension

@[expose] public section

/-! # Nash equilibria of the one-packet game under a count audit

Within the message bounds, a player leaves the one-packet game only by sending a packet that the
count verdict forbids. The packet stays in the traffic, so at the end the audit collects the deposit
of its sender with at least the guaranteed probability, whatever happens in between. If the expected
charge covers what a player can gain, then a Nash equilibrium of the one-packet game stays one on
the bounded raw ledger, *for any behaviour* after such a packet
(`Vegas.Ledger.MessageBounds.onePacket_raw_isεNash`).
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- The traffic contains a packet of `who` that the count verdict forbids. -/
def CountViolated (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) (who : Player)
    (state : (reactiveApplication deadlines leaks).ProtocolState) : Prop :=
  ∃ control, state = some control ∧ ∃ message ∈ control.execution.network.inputs,
    message.sender = who ∧ countPermits control.execution.network.inputs message = false

variable {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}

omit [Fintype Player] in
/-- A forbidden packet stays forbidden. -/
theorem CountViolated.reaches {initial : PMF (reactiveApplication deadlines leaks).State}
    {horizon : Nat} {builder : (reactiveApplication deadlines leaks).Builder} {fuel : Nat}
    {first last : ((reactiveApplication deadlines leaks).protocol initial horizon builder).History}
    (path : ((reactiveApplication deadlines leaks).protocol initial horizon builder).ReachesWithin
      fuel first last) {who : Player} (violated : CountViolated deadlines leaks who first.state) :
    CountViolated deadlines leaks who last.state := by
  obtain ⟨before, current, message, present, owner, forbidden⟩ := violated
  have recorded := (reactiveApplication deadlines leaks).stateTraffic_reaches initial horizon
    builder path
  have inputs (history : ((reactiveApplication deadlines leaks).protocol initial horizon
      builder).History) := (reactiveApplication deadlines leaks).stateTraffic_inputs initial
    horizon builder history.trace
  have started := inputs first
  have ended := inputs last
  rw [current] at started recorded
  obtain ⟨record, member, _⟩ := List.mem_map.mp (started.symm ▸ present :
    message ∈ ((reactiveApplication deadlines leaks).stateTraffic (some before)).map
      ReactiveApplication.TrafficRecord.envelope)
  have kept := recorded.subset member
  cases final : last.state with
  | none =>
      rw [final] at kept
      exact (List.not_mem_nil kept).elim
  | some after =>
      have retained := (reactiveApplication deadlines leaks).earlier_inputs_reaches path before
        after current final message present
      exact ⟨after, rfl, message, retained.1, owner,
        (countPermits_congr _ _ message retained.2).trans forbidden⟩

omit [Fintype Player] in
/-- At every later state the audit collects from the sender of a forbidden packet with at least the
guaranteed probability. -/
theorem CountViolated.charge {initial : PMF (reactiveApplication deadlines leaks).State}
    {horizon : Nat} {builder : (reactiveApplication deadlines leaks).Builder}
    (collector : EvidenceCollector (CountEvidence graph))
    {observationRate deliveryRate : Player → ℝ} (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (history : ((reactiveApplication deadlines leaks).protocol initial horizon builder).History)
    {who : Player} (violated : CountViolated deadlines leaks who history.state) :
    observationRate who * deliveryRate who ≤
      TerminalAudit.charge (reactiveApplication deadlines leaks).stateTraffic
        (countAudit deadlines leaks collector.sample) history.state who := by
  obtain ⟨control, current, message, present, rfl, forbidden⟩ := violated
  have inputs := (reactiveApplication deadlines leaks).stateTraffic_inputs initial horizon builder
    history.trace
  rw [current] at inputs ⊢
  change ((reactiveApplication deadlines leaks).stateTraffic (some control)).map
    ReactiveApplication.TrafficRecord.envelope = control.execution.network.inputs at inputs
  obtain ⟨record, member, rfl⟩ := List.mem_map.mp (inputs.symm ▸ present)
  exact countAudit_collection deadlines leaks collector observationRate deliveryRate
    delivery_nonnegative coverage _ record member (by rw [inputs]; exact forbidden)

namespace MessageBounds

variable (bounds : MessageBounds graph) (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (builder : (reactiveApplication deadlines leaks).Builder)

local notation "app" => reactiveApplication deadlines leaks
local notation "one" => bounds.onePacketMenu deadlines leaks
local notation "effective" => bounds.menu deadlines leaks

/-- A player leaves the one-packet game only with a forbidden packet. -/
theorem countViolated_of_extra (who : Player)
    (original : ((one).protocol initial horizon builder).History)
    (choices : ∀ player, ((effective).information initial horizon builder).Choice player
      (((effective).information initial horizon builder).infoOf player
        ((bounds.onePacketRestriction deadlines leaks initial horizon builder).history
          original).trace))
    (next : ((effective).protocol initial horizon builder).History)
    (running : ¬ ((one).protocol initial horizon builder).terminal original.state)
    (extra : choices who ∉ Set.range ((bounds.onePacketRestriction deadlines leaks initial horizon
      builder).choiceAt who original))
    (reached : next ∈ (((effective).information initial horizon builder).localStep
      ((bounds.onePacketRestriction deadlines leaks initial horizon builder).history original)
        choices).support) :
    CountViolated deadlines leaks who next.state := by
  obtain ⟨remaining, execution, response, current, available, absent, moved⟩ :=
    (bounds.onePacketMenu_in_effective deadlines leaks).step_of_extra initial horizon builder who
      original choices next running extra reached
  obtain ⟨material, sent, forbidden⟩ :=
    bounds.onePacket_extra deadlines leaks who _ _ response available absent
  obtain rfl : response = ⟨some material⟩ := by
    cases response
    cases sent
    rfl
  obtain ⟨inputs, fresh, _⟩ := countPermits_respond deadlines leaks execution
    (countRecall_history deadlines leaks (current ▸ (one).toRawTrace initial horizon builder
      original.trace)) who material
  exact ⟨_, moved, _, inputs ▸ List.mem_append_right _ (List.mem_singleton_self _), rfl,
    fresh.trans forbidden⟩

/-- **Nash equilibria of the one-packet game extend to all responses within the bounds.** The
expected charge for a forbidden packet covers what a player can gain. The extension may do anything
at the inputs that the one-packet game does not have. -/
theorem onePacket_isεNash_extends [(app).FiniteNature initial builder]
    (collector : EvidenceCollector (CountEvidence graph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (utility : (app).ProtocolState → Player → ℝ) (deposit : Player → ℝ)
    (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀ (compliant : ((one).protocol initial horizon builder).TerminalHistory)
      (deviating : ((effective).protocol initial horizon builder).TerminalHistory) who,
      utility deviating.1.state who - utility compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who)
    {source : ∀ who, ((one).information initial horizon builder).BehavioralPolicy who}
    {target : ∀ who, ((effective).information initial horizon builder).BehavioralPolicy who}
    (agrees : (bounds.onePacketRestriction deadlines leaks initial horizon
      builder).ExtendsProfile source target) {ε : ℝ}
    (equilibrium : IsεNash ((one).gameForm initial horizon builder)
      (fun final => utility final.state) ε source) :
    IsεNash ((effective).gameForm initial horizon builder)
      (fun final => TerminalAudit.utility utility (app).stateTraffic
        (countAudit deadlines leaks collector.sample) deposit final.state) ε target := by
  have : Finite ((one).protocol initial horizon builder).History :=
    (one).finite_history initial horizon builder
  have : Finite ((effective).protocol initial horizon builder).History :=
    (effective).finite_history initial horizon builder
  refine (bounds.onePacketRestriction deadlines leaks initial horizon
    builder).isεNash_extends_of_debt ((effective).bounded initial horizon builder)
      ((bounds.onePacketMenu_in_effective deadlines leaks).reflecting initial horizon builder)
      source target agrees
      (CountViolated deadlines leaks) (fun who history choices next violated reached => ?_)
      (fun who original choices next running _ extra reached =>
        bounds.countViolated_of_extra deadlines leaks initial horizon builder who original choices
          next running extra reached)
      _ _ (fun _ _ => payoffIntegrable_of_finite _ _) (fun _ _ => payoffIntegrable_of_finite _ _)
      (fun history who => ?_) (fun who indebted history violated over over' => ?_) ε equilibrium
  · by_cases stopped : ((effective).protocol initial horizon builder).terminal history.state
    · simp only [InformationModel.localStep, dite_eq_left_of_eq_true (eq_true stopped),
        PMF.mem_support_pure_iff] at reached
      exact reached ▸ violated
    · simp only [InformationModel.localStep, dite_eq_right_of_eq_false (eq_false stopped),
        PMF.mem_support_bindOnSupport_iff, PMF.mem_support_pure_iff] at reached
      obtain ⟨_, realized, rfl⟩ := reached
      exact violated.reaches ((effective).reaches_raw initial horizon builder
        (.step _ _ realized (.refl 0 _)))
  · have free := bounds.onePacketMenu_countCharge_zero deadlines leaks initial horizon builder
      collector history who
    change utility history.state who - TerminalAudit.charge _ _ history.state who * deposit who = _
    rw [free, zero_mul, sub_zero]
  · have charged := violated.charge collector delivery_nonnegative coverage
      ((effective).toRawHistory initial horizon builder indebted)
    have covered := sufficient ⟨history, over'⟩ ⟨indebted, over⟩ who
    have paid := mul_le_mul_of_nonneg_right charged (deposit_nonnegative who)
    change utility indebted.state who -
      TerminalAudit.charge _ _ indebted.state who * deposit who ≤ _
    change _ ≤ TerminalAudit.charge _ _ indebted.state who * deposit who at paid
    linarith

/-- **Nash equilibria of the one-packet game extend to the bounded raw ledger**, for any behaviour
at the inputs that the one-packet game does not have. The payoff does not depend on how responses
are named. -/
theorem onePacket_raw_isεNash [(app).FiniteNature initial builder]
    (collector : EvidenceCollector (CountEvidence graph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (utility : (app).ProtocolState → Player → ℝ)
    (normalized : ∀ state, utility ((reactiveNormalization deadlines leaks).state state) =
      utility state)
    (deposit : Player → ℝ) (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (sufficient : ∀ (compliant : ((one).protocol initial horizon builder).TerminalHistory)
      (deviating : ((bounds.rawMenu deadlines leaks).protocol initial horizon
        builder).TerminalHistory) who,
      utility deviating.1.state who - utility compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who)
    {source : ∀ who, ((one).information initial horizon builder).BehavioralPolicy who}
    {target : ∀ who, ((effective).information initial horizon builder).BehavioralPolicy who}
    (agrees : (bounds.onePacketRestriction deadlines leaks initial horizon
      builder).ExtendsProfile source target) {ε : ℝ}
    (equilibrium : IsεNash ((one).gameForm initial horizon builder)
      (fun final => utility final.state) ε source) :
    IsεNash ((bounds.rawMenu deadlines leaks).gameForm initial horizon builder)
      (fun final => TerminalAudit.utility utility (app).stateTraffic
        (countAudit deadlines leaks collector.sample) deposit final.state) ε
      (fun who => bounds.canonicalRawPolicy deadlines leaks initial horizon builder who
        (target who)) :=
  (reactiveNormalization deadlines leaks).canonical_isεNash (bounds.rawMenu deadlines leaks)
    (bounds.rawMenu_recall deadlines leaks) (bounds.rawMenu_closed deadlines leaks) initial horizon
    builder _ (fun state => by
      funext who
      simp only [TerminalAudit.utility, TerminalAudit.charge, normalized,
        (app).stateTraffic_normalization (reactiveNormalization deadlines leaks) state])
    (bounds.onePacket_isεNash_extends deadlines leaks initial horizon builder collector
      observationRate deliveryRate delivery_nonnegative coverage utility deposit
      deposit_nonnegative (fun compliant deviating who => sufficient compliant
        ⟨(bounds.menu_in_raw deadlines leaks).history initial horizon builder deviating.1,
          deviating.2⟩ who) agrees equilibrium)

end MessageBounds

end Vegas.Ledger
