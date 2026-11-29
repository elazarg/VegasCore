module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerSourceSafety
public import Vegas.Pending.ReactiveCandidateBudget
public import Vegas.Pending.ReactiveCanonicalDecision

@[expose] public section

/-! # Fresh prepared handles on raw tick-ledger histories -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

private def finitelyPrepared (state : EventGraphRuntime.State graph) : Prop :=
  ∃ bound : Nat, ∀ who serial, bound ≤ serial →
    state.candidates.lookup (who, .prepared serial) = .fresh

private theorem finitelyPrepared_submit (state : EventGraphRuntime.State graph)
    (who : Player) (material : WitnessedSubmission graph) (valid : finitelyPrepared state) :
    finitelyPrepared (submitStep (material.call.register state who) who material.call.packet) := by
  obtain ⟨prior, unused⟩ := valid
  let chosen := material.call.packet.preparedCommitment?
  refine ⟨max prior (chosen.getD 0 + 1), ?_⟩
  intro observer serial above
  have different : chosen ≠ some serial := by
    intro selected
    have large := (le_max_right prior (chosen.getD 0 + 1)).trans above
    rw [selected, Option.getD_some] at large
    omega
  rw [submission_candidate_other state who observer serial material.call (.inr different)]
  exact unused _ _ ((le_max_left _ _).trans above)

private theorem finitelyPrepared_handle (timeouts : EventTimeouts graph)
    (state next : EventGraphRuntime.State graph)
    (message : Message Player (WitnessedPacket graph)) (valid : finitelyPrepared state)
    (accepted : (eventApplication timeouts).handle state message = some next) :
    finitelyPrepared next := by
  obtain ⟨prior, unused⟩ := valid
  rcases reactiveHandle_tables_cases timeouts (fun _ _ => PMF.pure ∅)
    state next message accepted with ⟨_, candidate, _, frozen, _, _⟩ | ⟨_, kept⟩
  · obtain ⟨owner, slot⟩ := candidate
    cases slot with
    | initial input =>
        refine ⟨prior, ?_⟩
        intro observer serial above
        rw [frozen, CommitmentCandidates.lookup_freeze_other]
        · exact unused _ _ above
        · intro same
          cases congrArg Prod.snd same
    | prepared chosen =>
        refine ⟨max prior (chosen + 1), ?_⟩
        intro observer serial above
        rw [frozen, CommitmentCandidates.lookup_freeze_other]
        · exact unused _ _ ((le_max_left _ _).trans above)
        · intro same
          have serialEq := Slot.prepared.inj (congrArg Prod.snd same)
          have tooLarge := (le_max_right prior (chosen + 1)).trans above
          omega
  · exact ⟨prior, fun observer serial above => kept ▸ unused observer serial above⟩

variable {Watcher : Type}

private theorem candidateInvariant (timeouts : EventTimeouts graph) (initial : PMF graph.Inputs) :
    (contract (Watcher := Watcher) (initial.map State.initial) timeouts).Invariant
      finitelyPrepared :=
  contractInvariant_of_reactive timeouts _ _
    { submit := finitelyPrepared_submit
      handle := fun state message next => finitelyPrepared_handle timeouts state next message
      environment := fun before command after valid supported => by
        have kept := (reactiveApplication_environment_tables timeouts (fun _ _ => PMF.pure ∅)
          before after command supported).2
        obtain ⟨bound, preserves⟩ := valid
        refine ⟨bound, fun who serial above => ?_⟩
        rw [kept]
        exact preserves who serial above }
    (fun after supported => by
      obtain ⟨inputs, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
      exact ⟨0, fun who serial _ => State.initial_candidate inputs who (.prepared serial)⟩)
    (fun _ _ valid => valid)

variable {Builder : Type} [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

/-- Every player retains a fresh prepared handle on every legal raw history,
including arbitrary failed submissions and relays. -/
theorem typed_has_fresh_slot (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)
    (history : History setup timeouts service)
    (world : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph)
      (EventGraphRuntime.State setup.informationGraph))
    (reached : history.state = some world) (who : Player) :
    ∃ serial, canonicalFreshSlot who (world.app.playerView who) = some serial := by
  have invariant : (compiledContract (Watcher := Watcher) setup timeouts).Invariant
      finitelyPrepared := by
    have checked := candidateInvariant (Watcher := Watcher) timeouts
      (setup.initialDistribution.map fun initial => setup.eventInputs initial)
    simpa only [compiledContract, serviceInitialDistribution, PMF.map_comp, Function.comp_def]
      using checked
  obtain ⟨bound, unused⟩ := invariant.trace service history.trace world reached
  have hasFresh : ∃ serial, (world.app.playerView who).candidates (.prepared serial) = .fresh :=
    ⟨bound, unused who bound (le_refl _)⟩
  classical
  exact canonicalFreshSlot_isSome who _ (Nat.find hasFresh)
    (by simp only [reactiveFreshSlot, dite_eq_left hasFresh])

end VegasExperiments.TickLedgerCompiler
