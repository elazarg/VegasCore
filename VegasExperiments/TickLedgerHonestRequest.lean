module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerAdvanceLaw
public import VegasExperiments.TickLedgerCandidates

@[expose] public section

/-! # Realizability of the reference actions on the tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory GameTheory.Math.Probability

variable {Player Builder Watcher : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (ledger : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)

local notation "Graph" => setup.informationGraph
local notation "App" => EventGraphRuntime.State Graph
local notation "World" => TickLedger.State Player Builder Watcher (WireBody Graph) App

omit [DecidableEq Builder] [Fintype Player] [Fintype Watcher] in
/-- Fixing the sending slot, fee and prepared handle makes the complete
transport input independent of the value in a canonical binding admission.
This holds for transport policies that inspect every available wire body. -/
theorem bindingAdmission_networkView_eq
    (state : World) (who : Player) (event : (Graph).EventId) (payload : L.Ty)
    (serial fee : Nat) (left right : PublicationResult (L.Val payload)) :
    let request (result : PublicationResult (L.Val payload)) :=
      state.request ledger.close ledger.archiveRelease (encode timeouts) (.inl who)
        (.send fee (bindingSubmission who event payload result serial))
    (request left).networkView = (request right).networkView := by
  let known := state.availableEvidence ledger.close ledger.archiveRelease (.inl who)
  have wire (value : PublicationResult (L.Val payload)) :
      (encode timeouts state.app (.inl who) known
        (bindingSubmission who event payload value serial)).2 =
      some ⟨.commitment event (who, .prepared serial), none,
        state.app.publicView.tokenFor (.commitment event (who, .prepared serial))⟩ :=
    encode_without_evidence timeouts state.app who known
      (bindingSubmission who event payload value serial).call
  simp only [TickLedger.State.request, TickLedger.State.networkView,
    show state.availableEvidence ledger.close ledger.archiveRelease (.inl who) = known from rfl,
    wire]

omit [Fintype Player] in
/-- The canonical choice and all its supported graph results retain a
default-free continuation whenever the current continuation is clean. -/
theorem CleanContinuation.event {reference : (Graph).BehavioralProfile}
    {config : (Graph).Config} (clean : CleanContinuation reference config)
    {event : (Graph).EventId} (ready : config.cut.Ready event)
    {next : (Graph).Config} (reached : next ∈ (eventStep reference config event ready).support) :
    CleanContinuation reference next := by
  apply clean.transfer (project := id) _ reached
  exact (runPlan_remaining_canonical_step reference config event ready
    (fun _ another => ((Graph).sequentialize_ready_unique _ ready another).le)).symm

/-- At a clean reference continuation, every supported owned action produces
a witnessed submission from the owner's local state. The reference would
default the owner if an opening could not be accepted. -/
theorem sourceClients_transmit (intended : Profile setup.intendedModel.behavioralSignature)
    (state : World) (trace : (TickLedger.protocol ledger
      (compiledContract (Watcher := Watcher) setup timeouts)).Trace (some state))
    (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (who : Player) (owned : (Graph).actor? event = some who)
    (clean : CleanContinuation (sourceClients setup intended) state.app.config)
    (action : (Graph).Action event)
    (chosen : action ∈ (actionDistribution (sourceClients setup intended)
      state.app.config event).support) :
    (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
      who event action (state.app.playerView who)).transmission.isSome := by
  let admission := CommitmentInterface.forfeiture setup.program
  let base := compilePrescribedProfile setup.program setup.informationDependencies
    (setup.decodeBehavioralProfile admission (setup.intendedSourceProfile admission intended))
  have active : who ∉ state.app.config.defaulted := by simp [clean.current]
  have visibleActive : who ∉ (state.app.playerView who).publicView.observation.defaulted := active
  have original := chosen
  rw [show sourceClients setup intended = effectiveOpening base from rfl,
    actionDistribution_of_actor _ _ owned, dite_eq_right active] at chosen
  cases node : nodeView (Graph) event with
  | sample payload law outputEq codeEq =>
      have impossible := nodeView_sample_actor outputEq codeEq
      rw [owned] at impossible
      cases impossible
  | bind owner payload outputEq codeEq =>
      have notPublication : ¬ ((Graph).outputLayout event).IsPublication := by
        rw [outputEq]
        exact id
      rw [effectiveOpening_of_not_publication base notPublication owned] at chosen
      have submits := compilePrescribedProfile_submits setup.program setup.informationDependencies
        (setup.decodeBehavioralProfile admission (setup.intendedSourceProfile admission intended))
        who event owned ((Graph).playerObserve who state.app.config) active action chosen
      obtain ⟨material, submitted⟩ := Option.isSome_iff_exists.mp
        (EventField.submitted_cast outputEq action submits)
      obtain ⟨serial, fresh⟩ := typed_has_fresh_slot setup timeouts ledger
        ⟨some state, trace⟩ state rfl who
      simp only [canonicalReactiveDecision, ite_eq_right visibleActive, node, submitted,
        Option.bind_some, fresh, Option.map_some, Option.isSome_some]
  | resolve owner payload binding checks outputEq codeEq =>
      have actorEq : owner = who := Option.some.inj
        ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst owner
      rw [effectiveOpening_of_resolve base node owned] at chosen
      have decision : action = cast (congrArg EventField.Action outputEq.symm)
          (openingAccepted event state.app.config.store) := by
        change action ∈ (PMF.pure (cast _
          (openingAccepted event ((Graph).playerStore who state.app.config.store)))).support
          at chosen
        rw [openingAccepted_playerStore event owned, PMF.mem_support_pure_iff] at chosen
        exact chosen
      have accepted : openingAccepted event state.app.config.store = true := by
        by_contra different
        have rejected := Bool.eq_false_iff.mpr different
        have stepEq := step_of_opening_rejected state.app.config event ready node rejected action
        let failed := state.app.config.complete event ready action
          (cast (congrArg EventField.Value outputEq.symm) .failure)
        have reaches : failed ∈ (eventStep (sourceClients setup intended)
            state.app.config event ready).support := by
          apply (PMF.mem_support_bind_iff _ _ _).mpr
          exact ⟨action, original, by rw [stepEq, PMF.mem_support_pure_iff]⟩
        have failedClean := (CleanContinuation.event setup clean ready reaches).current
        have marked : who ∈ failed.defaulted := by
          change who ∈ (state.app.config.complete event ready action _).defaults.defaulted
          rw [Config.complete_defaults,
            state.app.config.actualDecision_of_active event who owned active action,
            EventGraph.completion, Option.bind_some,
            defaultEvent_of_failed_publication event outputEq codeEq,
            DefaultHistory.defaulted_record_some]
          exact Finset.mem_insert_self _ _
        simp only [failedClean, Finset.notMem_empty] at marked
      have bound : ∃ value, binding.get? state.app.config.store = some (.success value) := by
        unfold openingAccepted at accepted
        rw [node] at accepted
        cases fetched : binding.get? state.app.config.store with
        | none => simp [EventCode.resolveOutput?, fetched] at accepted
        | some result =>
            cases result with
            | success value => exact ⟨value, rfl⟩
            | failure =>
                cases checked : GuardCheck.allAccepted? checks state.app.config.store .failure with
                | none => simp [EventCode.resolveOutput?, fetched, checked] at accepted
                | some passes =>
                    cases passes <;> simp [EventCode.resolveOutput?, fetched, checked] at accepted
      obtain ⟨value, stored⟩ := bound
      obtain ⟨handle, indexed, owns, _⟩ := (typed_binding_invariant setup timeouts ledger
        ⟨some state, trace⟩ state rfl).success_provenance binding value stored
      have observed : binding.get? (state.app.playerView who).observation.store =
          some (.success value) := by
        change binding.get? ((Graph).playerStore who state.app.config.store) = _
        rw [binding.get?_playerStore who _ rfl, stored]
      rw [decision, accepted]
      simp only [canonicalReactiveDecision, ite_eq_right visibleActive, node,
        reactiveResolutionPacket_openable who event payload binding checks outputEq _
          visibleActive value observed handle indexed owns, Option.map_some, Option.isSome_some]

/-- A ready owner on a clean reference continuation sends after any past
waits, relays or noncanonical requests. Each supported request is an
authentic source choice drawn from the current view. -/
theorem request_sends_without_retry
    (intended : Profile setup.intendedModel.behavioralSignature) (fee : Player → Nat)
    (state : World) (trace : (TickLedger.protocol ledger
      (compiledContract (Watcher := Watcher) setup timeouts)).Trace (some state))
    (event : (Graph).EventId) (ready : state.app.config.cut.Ready event)
    (who : Player) (owned : (Graph).actor? event = some who)
    (clean : CleanContinuation (sourceClients setup intended) state.app.config)
    (fresh : ((game setup timeouts ledger).infoOf who trace).2.findSome?
      (retrySubmission setup timeouts who event) = none)
    (move : TickLedger.Request Player Watcher (WitnessedSubmission Graph))
    (drawn : move ∈ (request setup timeouts ledger (sourceClients setup intended) fee who
      ((game setup timeouts ledger).infoOf who trace)).support) :
    ∃ call, move = .send (fee who) call := by
  have active : who ∉ state.app.config.defaulted := by simp [clean.current]
  have view := TickLedger.current_view ledger
    (compiledContract (Watcher := Watcher) setup timeouts) State.publicView State.playerView
    who trace
  rw [request_of_no_recorded_submission setup timeouts ledger _ fee who state event owned
    (ownTurn?_of_ready setup state.app ready owned) active
    ((game setup timeouts ledger).infoOf who trace) view fresh] at drawn
  obtain ⟨action, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
  obtain ⟨call, sends⟩ := Option.isSome_iff_exists.mp
    (sourceClients_transmit setup timeouts ledger intended state trace event ready who owned
      clean action supported)
  exact ⟨call, by rw [sends]; rfl⟩

end VegasExperiments.TickLedgerCompiler
