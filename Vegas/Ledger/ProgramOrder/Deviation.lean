module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.ProgramOrder.ForeignEvent
public import Vegas.Ledger.ProgramOrder.SeenEvent

@[expose] public section

/-! # Unilateral graph simulation under safe publications -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph.sequentialize)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize))

local notation "G" => graph.sequentialize
local notation "app" => reactiveApplication timeouts leaks

/-- From a supported input, no player other than `focal` opens a value that will be rejected. It may
still refuse to open a value that would be accepted. -/
def SafeForeignPublications {g : Vegas.EventGraph Player L} (inputs : PMF g.Inputs)
    (reference : g.BehavioralProfile) (focal : Player) : Prop :=
  ∀ (event : g.EventId) (owner : Player), owner ≠ focal → g.actor? event = some owner →
    ∀ initial ∈ inputs.support, ∀ config : g.Config, config.Reachable initial →
      config.cut.Ready event → owner ∉ config.disqualified →
      ∀ action ∈ (actionDistribution reference config event).support,
        AcceptedAction config event action

/-- If the other players disclose only accepted openings, every raw unilateral
ledger deviation has one behavioral graph policy with the same configuration
law at all canonical prefixes and at the terminal stop. -/
theorem safePublication_deviation_config_distribution {horizon turns : Nat}
    (scheduler : (app).Scheduler) (delay bound : (G).EventId → Nat)
    (inputs : PMF (G).Inputs) (reference : (G).BehavioralProfile)
    (contract : AsyncContract timeouts leaks (inputs.map State.initial) horizon scheduler
      delay bound)
    (timely : AsyncTimely timeouts delay bound)
    (focal : Player) (deviation : (app).Policy)
    (safe : SafeForeignPublications inputs reference focal) :
    let players := Function.update (turnPolicy timeouts leaks bound turns
      firstTurnTiming reference) focal deviation
    let boundary := physicalPrefix timeouts leaks scheduler players inputs horizon
    ∃ policy : (G).BehavioralPolicy focal,
      (∀ rank, rank ≤ (G).order.eventCount →
        (boundary rank).map (fun execution => Config.rankPrefix rank execution.application.config) =
          inputs.bind fun seed => (G).runPlan
            ((G).policyPlan (Function.update reference focal policy) (G).canonicalScheduler)
            rank (Config.initial seed)) ∧
      ((app).roundsFrom (inputs.map State.initial) scheduler players horizon).map
        (fun final => final.application.config) =
        inputs.bind ((G).runPolicies (G).canonicalScheduler
          (Function.update reference focal policy))
    := by
  intro players boundary
  apply physicalPrefix_policy_of_steps scheduler players inputs horizon reference focal
    contract.completes
  intro event
  by_cases sees : ∀ owner, (G).actor? event = some owner → owner = focal
  · exact physicalPrefix_seen_policyStep scheduler bound inputs reference contract.completes focal
      deviation event sees
  · push Not at sees
    obtain ⟨owner, owned, other⟩ := sees
    exact physicalPrefix_foreign_policyStep scheduler delay bound inputs reference contract timely
      focal owner deviation other event owned (safe event owner other owned)

end Vegas.EventGraphRuntime
