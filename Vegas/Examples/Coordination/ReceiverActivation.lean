module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.ReceiverWindow
public import Vegas.Examples.OddsEvens.ReadyCommitment

@[expose] public section

/-! # The receiver's first useful activation under disclosure -/

noncomputable section
namespace Vegas.Examples.CoordinationService
open EventGraphRuntime Interaction OddsEvens OddsEvensService GameTheory.Math.Probability
open OddsEvensLedgerClient (eventId afterFirstCommitment before_ready_activation)

local notation "rt" => OddsEvensService.timeouts

/-- After the certified receipt, the next processing slot clears any early
receiver submission without changing the public application state. -/
theorem BindingReceipt.clear {bit : Bool} {e : app.Execution} (r : BindingReceipt bit e) :
    (app.processPendingHead e).application = e.application ∧
      (app.processPendingHead e).network.pending = [] ∧
      bindingMessage bit ∈ (app.processPendingHead e).network.ledger := by
  rw [app.processPendingHead_pending, app.processPendingHead_ledger, r.ledger]
  refine ⟨?_, ?_, List.mem_append_left _ (List.mem_singleton_self _)⟩
  · rcases r.early with empty | ⟨msg, only, rejected, _⟩
    · simp [ReactiveApplication.processPendingHead, empty]
    · rw [app.processPendingHead_application e msg [] only, rejected]; rfl
  · rcases r.early with empty | ⟨msg, only, _⟩
    · rw [empty]; rfl
    · rw [only]; rfl

/-- Under every pair of continuation policies Bob reaches his useful callback
at clock three, with the binding ready and its certificate already public. -/
theorem disclosed_receiver_window (p : Player → app.Policy) (e : app.Execution)
    (reached : e ∈ (app.roundsFrom initial scheduler (discloseAtFirst true p) 278).support) :
    ReceiverWindow (e.logs odd) (e.observe app odd) ∧ e.application.clock = 3 ∧
      e.environmentRecall.length = 278 := by
  let players := discloseAtFirst true p
  have split : app.roundsFrom initial scheduler players 278 =
      (app.roundsFrom initial scheduler players 143).bind
        (app.runRounds scheduler players 135) := by
    unfold ReactiveApplication.roundsFrom
    change initial.bind (fun s => app.runRounds scheduler players (143 + 135) _) = _
    simp only [ReactiveApplication.runRounds_add, PMF.bind_bind]
  change e ∈ (app.roundsFrom initial scheduler players 278).support at reached
  rw [split] at reached
  obtain ⟨first, visited, remaining⟩ := (PMF.mem_support_bind_iff ..).mp reached
  have r := disclosed_binding_receipt true p first visited
  obtain ⟨s, _, rootRun⟩ := (PMF.mem_support_bind_iff ..).mp visited
  have cursor : first.environmentRecall.length = 143 :=
    app.runRounds_environmentRecall_length scheduler players _ _ _ rootRun
  let clear := app.processPendingHead first
  have drain := PeriodicService.processing_segment_distribution (graph := compiled)
    (roster := Equiv.refl Bool) (leaks := leaks) players 2 1 1 first (by decide) cursor
  change app.runRounds scheduler players 1 first = PMF.pure clear at drain
  have clearCursor : clear.environmentRecall.length = 144 :=
    (app.processPendingHead_environmentLength first).trans (by rw [cursor])
  obtain ⟨quiet, law, length, state, net, logs⟩ := before_ready_activation true clear
    144 clearCursor (by decide) (by decide) (r.clear.1 ▸ r.config)
    (r.clear.1 ▸ r.clock) r.clear.2.1 133 (by decide)
  change e ∈ (app.runRounds scheduler players (1 + (133 + 1)) first).support at remaining
  rw [ReactiveApplication.runRounds_add, drain, PMF.pure_bind, ReactiveApplication.runRounds_add,
    law, PMF.pure_bind] at remaining
  simp only [ReactiveApplication.runRounds, PMF.bind_pure] at remaining
  have active : scheduler quiet.environmentRecall (quiet.observeEnvironment app) =
      PMF.pure (.activate even) := by
    change PMF.pure (PeriodicService.command compiled (Equiv.refl Bool) leaks
      quiet.environmentRecall.length _) = _
    rw [length]; rfl
  let middle : app.Execution := {quiet with environmentRecall := quiet.environmentRecall ++
    [⟨quiet.observeEnvironment app, .activate even⟩]}
  have step : quiet.environmentStep app (.activate even) = PMF.pure middle := by
    rw [ReactiveApplication.Execution.activation_samples]
    change (PMF.pure (∅ : Finset (MessageId Player))).map _ = _
    rw [PMF.pure_map]
    simp only [ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn_empty]; rfl
  rw [ReactiveApplication.round, active, PMF.pure_bind, ReactiveApplication.dispatch, step,
    PMF.pure_bind] at remaining
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp remaining
  let final := middle.respond app even x
  have publicEq := (reactive_respond_application rt leaks middle even x).2
  have config : middle.application.config = afterFirstCommitment true := by
    change quiet.application.config = _
    rw [state]; exact r.clear.1 ▸ r.config
  have clock : final.application.clock = 3 :=
    (congrArg PublicView.clock publicEq).trans (congrArg State.clock state)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, clock, ?_⟩
  · change bindingMessage true ∈ final.network.ledger
    rw [show final.network.ledger = quiet.network.ledger from app.respond_ledger .., net]
    exact r.clear.2.2
  · change final.application.publicView.accepted _ = _
    rw [publicEq]
    change quiet.application.accepted _ = _
    rw [state]; exact r.clear.1 ▸ r.handle
  · change final.application.publicView.EventReady _
    rw [publicEq, middle.application.publicView_eventReady, config]; decide
  · change odd ∉ final.application.publicView.observation.disqualified
    rw [publicEq]; change odd ∉ middle.application.config.disqualified
    rw [config]; decide
  · change final.application.publicView.InclusionFitsDeadline rt _ _
    unfold PublicView.InclusionFitsDeadline
    have stamp : final.application.activatedAt (bindingEvent odd) = some 2 := by
      change final.application.publicView.activatedAt _ = _
      rw [publicEq]; change quiet.application.activatedAt _ = _
      rw [state]; exact r.clear.1 ▸ r.activated
    change (match final.application.activatedAt (bindingEvent odd) with
      | none => False | some entered => final.application.clock - entered + 1 < _)
    rw [stamp, clock]; decide
  · change final.application.clock / 2 < 2
    rw [clock]; decide
  · have prior : final.logs odd = first.logs odd :=
      (app.respond_recall_other middle even odd (by decide) x).trans
        ((congrFun logs odd).trans (congrFun (app.processPendingHead_recall first) odd))
    rw [prior, ← r.queue]
    rcases r.early with empty | ⟨msg, only, _, forbidden⟩
    · exact Or.inl empty
    · exact Or.inr ⟨msg, only ▸ List.mem_singleton_self _, forbidden⟩
  · rw [app.respond_environmentRecall]
    change (quiet.environmentRecall ++ [_]).length = _
    simp [length]

end Vegas.Examples.CoordinationService
