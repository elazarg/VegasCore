module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.FirstInclusion
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.View.Event
public import Vegas.Ledger.Response.CertifiedBinding
public import Vegas.Ledger.Event.FirstTurnAction
public import Vegas.Ledger.Contract.Drain
public import Vegas.EventGraph.ResolutionProvenance
public import Interaction.ReactiveResponseMenu
public import GameTheory.Math.Probability.ConditionalObservation

@[expose] public section

/-! # Evidence and beliefs for the physical Odds–Evens client -/

noncomputable section

namespace Vegas.Examples.OddsEvensLedgerClient

open OddsEvens EventGraphRuntime Interaction GameTheory.Math.Probability

/-- The graph field containing the first player's Boolean commitment. -/
def evenBinding : EventGraph.FieldRef compiled.layout (.binding even .bool) :=
  ⟨.inr (eventId 0), rfl⟩

private theorem acceptedBit_readout (execution : app.Execution) (who : Player) (bit : Bool)
    (read : acceptedBit? (execution.observe app who) = some bit) :
    ∃ handle, execution.application.accepted evenBinding.field = some handle ∧
      ∃ message ∈ execution.network.ledger,
        message.payload.evidence = some (⟨handle, ⟨.bool, bit⟩⟩ : OpeningFact compiled) := by
  unfold acceptedBit? at read
  change (execution.application.accepted evenBinding.field).bind (fun accepted =>
    execution.network.ledger.findSome? fun message =>
      message.payload.evidence.bind fun fact =>
        if fact.handle = accepted then fact.raw.as? .bool else none) = some bit at read
  cases associated : execution.application.accepted evenBinding.field with
  | none => simp [associated] at read
  | some handle =>
      rw [associated, Option.bind_some, List.findSome?_eq_some_iff] at read
      obtain ⟨earlier, message, suffix, ledger, decoded, _⟩ := read
      refine ⟨handle, rfl, message, ?_, ?_⟩
      · rw [ledger]
        exact List.mem_append_right _ (List.mem_cons_self)
      · cases evidence : message.payload.evidence with
        | none => simp [evidence] at decoded
        | some fact =>
            simp only [evidence, Option.bind_some] at decoded
            split at decoded
            · rename_i same
              rcases fact with ⟨found, raw⟩
              change found = handle at same
              subst found
              rcases raw with ⟨type, value⟩
              by_cases typed : type = .bool
              · subst type
                rw [Raw.as?_mk] at decoded
                cases decoded
                rfl
              · simp [Raw.as?, typed] at decoded
            · contradiction

theorem stored_of_ledger_certificate (control : app.Control)
    (trace : (app.protocol OddsEvensService.initial OddsEvensService.horizon
      OddsEvensService.scheduler).Trace (some control))
    (handle : Handle compiled) (bit : Bool)
    (associated : control.execution.application.accepted evenBinding.field = some handle)
    (message : Message Player (WitnessedPacket compiled))
    (published : message ∈ control.execution.network.ledger)
    (certified :
      message.payload.evidence = some (⟨handle, ⟨.bool, bit⟩⟩ : OpeningFact compiled)) :
    evenBinding.get? control.execution.application.config.store = some (.success bit) := by
  have facts := legalFacts _ OddsEvensService.leaks _ OddsEvensService.horizon
    OddsEvensService.scheduler control trace
  exact facts.stored_of_ledger_certificate evenBinding handle bit associated message published
    certified

/-- A bit returned by the ledger reader is the actual successful commitment
in every initialized service history, including rejected packets. -/
theorem acceptedBit_stored (control : app.Control)
    (trace : (app.protocol OddsEvensService.initial OddsEvensService.horizon
      OddsEvensService.scheduler).Trace (some control))
    (who : Player) (bit : Bool)
    (read : acceptedBit? (control.execution.observe app who) = some bit) :
    evenBinding.get? control.execution.application.config.store = some (.success bit) := by
  obtain ⟨handle, associated, message, published, certified⟩ :=
    acceptedBit_readout control.execution who bit read
  exact stored_of_ledger_certificate control trace handle bit associated message published certified

/-- The ledger reader recognizes every authentic Boolean certificate for the
accepted handle, even when earlier packets carry unrelated certificates. -/
theorem acceptedBit_eq_some_iff (control : app.Control)
    (trace : (app.protocol OddsEvensService.initial OddsEvensService.horizon
      OddsEvensService.scheduler).Trace (some control))
    (who : Player) (bit : Bool) :
    acceptedBit? (control.execution.observe app who) = some bit ↔
      ∃ handle, control.execution.application.accepted evenBinding.field = some handle ∧
        ∃ message ∈ control.execution.network.ledger,
          message.payload.evidence = some (⟨handle, ⟨.bool, bit⟩⟩ : OpeningFact compiled) := by
  constructor
  · exact acceptedBit_readout control.execution who bit
  · rintro ⟨handle, associated, message, published, certified⟩
    cases read : acceptedBit? (control.execution.observe app who) with
    | none =>
        exfalso
        unfold acceptedBit? at read
        change (control.execution.application.accepted evenBinding.field).bind (fun accepted =>
          control.execution.network.ledger.findSome? fun packet =>
            packet.payload.evidence.bind fun fact =>
              if fact.handle = accepted then fact.raw.as? .bool else none) = none at read
        rw [associated, Option.bind_some, List.findSome?_eq_none_iff] at read
        simpa only [certified, Option.bind_some, ↓reduceIte, Raw.as?_mk,
          Option.some_ne_none] using read message published
    | some found =>
        have stored := stored_of_ledger_certificate control trace handle bit associated message
          published certified
        have readStored := acceptedBit_stored control trace who found read
        exact congrArg some (PublicationResult.success.inj (Option.some.inj (readStored.symm.trans
          stored)))

private theorem stored_of_observation {state : app.ProtocolState}
    (trace : (app.protocol OddsEvensService.initial OddsEvensService.horizon
      OddsEvensService.scheduler).Trace state)
    {past : List app.PlayerEntry} {view : app.PlayerView}
    (observed : app.observe odd state = some (past, view))
    {bit : Bool} (read : acceptedBit? view = some bit) :
    (state.bind fun control => evenBinding.get? control.execution.application.config.store) =
      some (.success bit) := by
  cases state with
  | none => cases observed
  | some control =>
      simp only [ReactiveApplication.observe] at observed
      split at observed
      · have actualView : control.execution.observe app odd = view :=
          congrArg Prod.snd (Option.some.inj observed)
        exact acceptedBit_stored control trace odd bit (by rw [actualView]; exact read)
      · cases observed

abbrev information := app.information OddsEvensService.initial OddsEvensService.horizon
  OddsEvensService.scheduler

/-- A decision site's observed certificate determines the committed value in
every hidden history in the site. Every belief at that site therefore gives
probability one to the certified commitment. -/
theorem belief_map_evenBinding_of_read (assessment : information.BehavioralAssessment)
    (site : information.InformationSite odd) (past : List app.PlayerEntry)
    (view : app.PlayerView) (observed : site.1 = some (past, view))
    (bit : Bool) (read : acceptedBit? view = some bit) :
    (assessment.belief odd site).map (fun history =>
      history.1.state.bind fun control =>
        evenBinding.get? control.execution.application.config.store) =
      PMF.pure (some (.success bit)) := by
  have determined (history : information.InformationHistory odd site.1) :
      (history.1.state.bind fun control =>
        evenBinding.get? control.execution.application.config.store) =
        some (.success bit) := by
    have localView : app.observe odd history.1.state = some (past, view) :=
      (app.info OddsEvensService.initial OddsEvensService.horizon
        OddsEvensService.scheduler odd history.1.trace).symm.trans (history.2.trans observed)
    exact stored_of_observation history.1.trace localView read
  rw [show (fun history : information.InformationHistory odd site.1 =>
    history.1.state.bind fun control =>
      evenBinding.get? control.execution.application.config.store) =
      Function.const _ (some (.success bit)) from funext determined, PMF.map_const]

abbrev menuInformation (menu : app.ResponseMenu) :=
  menu.information OddsEvensService.initial OddsEvensService.horizon OddsEvensService.scheduler

/-- A decision site's observed certificate determines the committed value in
every hidden history in the site. Every belief at that site therefore gives
probability one to the certified commitment. -/
theorem menu_belief_map_evenBinding_of_read (menu : app.ResponseMenu)
    (assessment : (menuInformation menu).BehavioralAssessment)
    (site : (menuInformation menu).InformationSite odd) (past : List app.PlayerEntry)
    (view : app.PlayerView) (observed : site.1 = some (past, view))
    (bit : Bool) (read : acceptedBit? view = some bit) :
    (assessment.belief odd site).map (fun history =>
      history.1.state.bind fun control =>
        evenBinding.get? control.execution.application.config.store) =
      PMF.pure (some (.success bit)) := by
  have determined (history : (menuInformation menu).InformationHistory odd site.1) :
      (history.1.state.bind fun control =>
        evenBinding.get? control.execution.application.config.store) =
        some (.success bit) := by
    have localView : app.observe odd history.1.state = some (past, view) :=
      (menu.info OddsEvensService.initial OddsEvensService.horizon
        OddsEvensService.scheduler odd history.1.trace).symm.trans (history.2.trans observed)
    exact stored_of_observation (menu.toRawTrace OddsEvensService.initial
      OddsEvensService.horizon OddsEvensService.scheduler history.1.trace) localView read
  rw [show (fun history : (menuInformation menu).InformationHistory odd site.1 =>
    history.1.state.bind fun control =>
      evenBinding.get? control.execution.application.config.store) =
      Function.const _ (some (.success bit)) from funext determined, PMF.map_const]

/-- Odd's own recall and current physical view at an activation. -/
def oddObservation (execution : app.Execution) : List app.PlayerEntry × app.PlayerView :=
  (execution.logs odd, execution.observe app odd)

/-- For equally weighted physical branches committing the two bits, identical
Odd observation laws suffice for a fair posterior at every observed state of
positive mass. The premises concern the branch laws up to the decision. -/
theorem fiberPosterior_evenBinding_of_equal_readouts
    {Observation : Type} (run : Bool → PMF app.Execution)
    (observe : app.Execution → Observation)
    (hidden : (run false).map observe = (run true).map observe)
    (stored : ∀ bit execution, execution ∈ (run bit).support →
      evenBinding.get? execution.application.config.store = some (.success bit))
    (observed : Observation)
    (present : observed ∈ (((uniformLaw Bool).bind run).map observe).support) :
    (fiberPosterior ((uniformLaw Bool).bind run) observe observed).map
      (fun execution => evenBinding.get? execution.application.config.store) =
      (uniformLaw Bool).map (fun bit => some (.success bit)) := by
  let committed := fun execution : app.Execution =>
    evenBinding.get? execution.application.config.store
  let joint := fun execution : app.Execution => (observe execution, committed execution)
  let encode := fun bit : Bool => (some (.success bit) : Option (PublicationResult Bool))
  let viewLaw := (run false).map observe
  have branch (bit : Bool) :
      (run bit).map joint = viewLaw.map (fun view => (view, encode bit)) := by
    have equal : (run bit).map observe = viewLaw := by
      cases bit
      · rfl
      · exact hidden.symm
    rw [← equal, PMF.map_comp]
    exact map_congr_on_support (run bit) fun execution supported =>
      Prod.ext rfl (stored bit execution supported)
  have factor : ((uniformLaw Bool).bind run).map joint =
      bindPairLaw viewLaw (fun _ => (uniformLaw Bool).map encode) := by
    rw [PMF.map_bind]
    simp only [branch]
    calc
      (uniformLaw Bool).bind (fun bit => viewLaw.map fun view => (view, encode bit)) =
          (bindPairLaw ((uniformLaw Bool).map encode) (fun _ => viewLaw)).map Prod.swap := by
        simp only [bindPairLaw, PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
        rfl
      _ = _ := bindPairLaw_const_map_swap _ _
  have conditioned := map_fiberPosterior_readout ((uniformLaw Bool).bind run) joint Prod.fst
    observed present
  have projected := congrArg (PMF.map Prod.snd) conditioned
  rw [PMF.map_comp, factor, fiberPosterior_snd_bindPairLaw_const] at projected
  exact projected

/-- In particular, full physical Odd observations retain the fair posterior
when the observation laws of the two ordinary bit branches agree. -/
theorem fiberPosterior_evenBinding_of_equal_observations
    (run : Bool → PMF app.Execution)
    (hidden : (run false).map oddObservation = (run true).map oddObservation)
    (stored : ∀ bit execution, execution ∈ (run bit).support →
      evenBinding.get? execution.application.config.store = some (.success bit))
    (observed : List app.PlayerEntry × app.PlayerView)
    (present : observed ∈ (((uniformLaw Bool).bind run).map oddObservation).support) :
    (fiberPosterior ((uniformLaw Bool).bind run) oddObservation observed).map
      (fun execution => evenBinding.get? execution.application.config.store) =
      (uniformLaw Bool).map (fun bit => some (.success bit)) :=
  fiberPosterior_evenBinding_of_equal_readouts run oddObservation hidden stored observed present

def initialInputs : compiled.Inputs :=
  setup.eventInputs (Env.empty (CellVal simpleExpr))

def initialExecution : app.Execution :=
  ReactiveApplication.Execution.initial app (EventGraphRuntime.State.initial initialInputs)

/-- A profile in which both players omit every commitment and every opening. -/
def initialReference : compiled.BehavioralProfile := by
  intro _ event _ _ _
  exact Fin.cases (motive := fun e : Fin 4 => PMF (compiled.Action e)) (PMF.pure none)
    (fun tail => Fin.cases (PMF.pure none)
      (fun last => Fin.cases (PMF.pure false)
        (fun final => Fin.cases (PMF.pure false) (fun i => nomatch i) final) last) tail) event

/-- The client of Even that commits to `bit`. Odd stays silent. -/
def fixedPlayers (bit : Bool) : Player → app.Policy :=
  Function.update (turnPolicy timeouts OddsEvensService.leaks (fun _ => 2) 1 firstTurnTiming
    (EventGraph.fixAction initialReference (eventId 0) (some (.success bit)))) odd
      app.silentPolicy

/-- Run the periodic service until Even's commitment, choosing its bit in
advance. Until that stop Odd has no game action and responds silently. -/
def fixedFirstCommitmentRun (bit : Bool) : PMF app.Execution :=
  app.runUntilHorizon OddsEvensService.scheduler (fixedPlayers bit)
    (fun execution => eventId 0 ∈ execution.application.config.cut.completed)
    OddsEvensService.horizon initialExecution

/-- Both ordinary successful commitments induce the same Odd traffic
law at the first commitment's physical stop in the periodic service. -/
theorem fixedFirstCommitmentRun_traffic :
    (fixedFirstCommitmentRun false).map (bindingTraffic timeouts OddsEvensService.leaks odd) =
      (fixedFirstCommitmentRun true).map (bindingTraffic timeouts OddsEvensService.leaks odd) := by
  let inputLaw := PMF.pure initialInputs
  have solitary (event : compiled.EventId) : compiled.Solitary event :=
    setup.dataflowGraph.sequentialize_solitary event
  have serial : compiled.ActorSerial := fun event => (solitary event).ownerSolitary
  have boundary (players : Player → app.Policy) :
      PrefixBoundary (inputLaw.map EventGraphRuntime.State.initial)
        OddsEvensService.scheduler players 0 initialExecution :=
    PrefixBoundary.initial _ _ _ _ (by simp [inputLaw]) (EventOrder.Cut.empty_isPrefix _)
  have history : HonestHistory (timeouts := timeouts) (leaks := OddsEvensService.leaks) inputLaw
      OddsEvensService.horizon OddsEvensService.scheduler odd initialExecution :=
    .of_roundsFrom (bound := fun _ => 2) (turns := 1) (reference := initialReference) serial
      (players := Function.update (turnPolicy timeouts OddsEvensService.leaks (fun _ => 2) 1
        firstTurnTiming initialReference) odd app.silentPolicy)
      (fun _ other => Function.update_of_ne other _ _) (boundary _).supported (by decide)
  refine event_traffic_congr (inputs := inputLaw) serial OddsEvensService.scheduler (fun _ => 2) 1
    _ _ odd app.silentPolicy (eventId 0) (solitary _) history history
    (fun _ => (boundary fun _ => app.silentPolicy).ordered.ready (by decide)) ?_ rfl
  intro owner owned _
  obtain rfl : even = owner := Option.some.inj owned
  exact ⟨rfl, some (.success false), some (.success true),
    EventGraph.actionDistribution_fixAction _ _ _ owned (by decide),
    EventGraph.actionDistribution_fixAction _ _ _ owned (by decide), rfl⟩

/-- Both ordinary successful commitments induce the same Odd observation
law at the first commitment's physical stop in the periodic service. -/
theorem fixedFirstCommitmentRun_oddObservation :
    (fixedFirstCommitmentRun false).map oddObservation =
      (fixedFirstCommitmentRun true).map oddObservation := by
  let observeTraffic := fun read : MessageNetwork Player app.Payload ×
      List (MessageId Player × Bool) × List app.EnvironmentEntry × List app.PlayerEntry ×
        PlayerView compiled × PublicView compiled => (read.2.2.2.1,
    (⟨read.1.observe odd, read.2.2.2.2.1, read.2.1⟩ : app.PlayerView))
  have projected := congrArg (PMF.map observeTraffic) fixedFirstCommitmentRun_traffic
  rw [PMF.map_comp, PMF.map_comp] at projected
  exact projected

/-- The fixed-commitment run stops at the single successful binding step. -/
theorem fixedFirstCommitmentRun_config (bit : Bool) (execution : app.Execution)
    (reached : execution ∈ (fixedFirstCommitmentRun bit).support) :
    execution.application.config = afterFirstCommitment bit := by
  let inputLaw := PMF.pure initialInputs
  let event := eventId 0
  let start := initialExecution
  let action : compiled.Action event := some (.success bit)
  let background := Function.update
    (turnPolicy timeouts OddsEvensService.leaks (fun _ => 2) 1
      firstTurnTiming initialReference) odd app.silentPolicy
  have prior : inputLaw.map EventGraphRuntime.State.initial = OddsEvensService.initial := by
    rw [OddsEvensService.initial, Vegas.initialDistribution, serviceInitialDistribution]
    simp only [inputLaw, initialInputs, setup, PMF.pure_map]
  have contract : AsyncContract timeouts OddsEvensService.leaks
      (inputLaw.map EventGraphRuntime.State.initial) OddsEvensService.horizon
      OddsEvensService.scheduler (fun _ => 3) (fun _ => 2) :=
    prior.symm ▸ OddsEvensService.contract
  have boundary (players : Player → app.Policy) :
      PrefixBoundary (inputLaw.map EventGraphRuntime.State.initial)
        OddsEvensService.scheduler players 0 start :=
    PrefixBoundary.initial _ _ _ _ (by simp [inputLaw]) (EventOrder.Cut.empty_isPrefix _)
  have ready : start.application.config.cut.Ready event :=
    (boundary background).ordered.ready (by decide)
  have solitary : compiled.Solitary event := setup.dataflowGraph.sequentialize_solitary _
  let read := EventGraphRuntime.State.drainConfig (graph := compiled)
  have fixed := firstTurn_fixedAction_continuation (timeouts := timeouts)
    (leaks := OddsEvensService.leaks) (turns := 1) OddsEvensService.scheduler (fun _ => 3)
    (fun _ => 2) initialReference
    (fun config => PMF.pure (read config))
    (fun state => congrArg PMF.pure (EventGraphRuntime.State.drainConfig_drain_eq state))
    contract (PeriodicService.timely (graph := compiled)) even event rfl solitary
    background (Function.update_of_ne (by decide : even ≠ odd) _ _) action start ready
    (boundary background).supported ((boundary background).untouched _ le_rfl)
    (by decide) (by change True; trivial)
  dsimp only [background] at fixed
  rw [update_turnPolicy_fixAction (timeouts := timeouts) (leaks := OddsEvensService.leaks)
    (fun _ => 2) 1 initialReference action (rfl : compiled.actor? event = some even)
    (by decide : even ≠ odd) app.silentPolicy] at fixed
  change (fixedFirstCommitmentRun bit).bind
    (PMF.pure ∘ fun final => read final.application.config) =
      (start.application.config.step event ready action).bind (PMF.pure ∘ read) at fixed
  rw [PMF.bind_pure_comp, PMF.bind_pure_comp] at fixed
  have projected := Set.mem_image_of_mem (fun final : app.Execution =>
    read final.application.config) reached
  rw [← PMF.support_map, fixed, PMF.support_map] at projected
  obtain ⟨primary, member, equal⟩ := projected
  have step : start.application.config.step event ready action =
      PMF.pure (afterFirstCommitment bit) := by
    let code : EventGraph.EventCode compiled.layout (.binding even .bool) :=
      EventGraph.EventCode.bind (L := simpleExpr) (layout := compiled.layout) even BaseTy.bool
    have law := start.application.config.step_eq_map_of_code event ready
      (output := (.binding even BaseTy.bool : EventGraph.EventField Player simpleExpr))
      rfl code rfl (some (.success bit)) (PMF.pure (.success bit)) (by
        have active : even ∉ start.application.config.disqualified := by decide
        simp [code, EventGraph.EventCode.effectiveAction, EventGraph.EventCode.actor,
          EventGraph.EventCode.eval?, active])
    rw [PMF.pure_map] at law
    exact law
  rw [step, PMF.mem_support_pure_iff] at member
  subst primary
  have saved : read (afterFirstCommitment bit) = afterFirstCommitment bit := by
    apply EventGraphRuntime.State.drainConfig_of_quiescent
      (EventGraphRuntime.State.ofConfig (afterFirstCommitment bit))
    intro next eligible
    obtain ⟨owner, _, inactive⟩ := eligible.owned
    have clear : (afterFirstCommitment bit).disqualified = ∅ := by cases bit <;> decide
    change owner ∈ (afterFirstCommitment bit).disqualified at inactive
    rw [clear] at inactive
    exact Finset.notMem_empty owner inactive
  have progress := runUntilHorizon_event_progress contract.completes event start execution
    (boundary _).supported (by decide) ready.1 reached
  obtain ⟨trace⟩ := app.raw_trace_roundsFrom _ _ OddsEvensService.scheduler _
    execution.environmentRecall.length progress.2.1 execution progress.1
  have quiet := (legalFacts _ OddsEvensService.leaks inputLaw _ _ _ trace).quiescent
  rw [saved] at equal
  simpa only [read, EventGraphRuntime.State.drainConfig_of_quiescent execution.application quiet]
    using equal.symm

/-- The stopped fixed-commitment run stores exactly the selected bit. -/
theorem fixedFirstCommitmentRun_stored (bit : Bool) (execution : app.Execution)
    (reached : execution ∈ (fixedFirstCommitmentRun bit).support) :
    evenBinding.get? execution.application.config.store = some (.success bit) := by
  rw [fixedFirstCommitmentRun_config bit execution reached]
  change (afterFirstCommitment bit).outputs (eventId 0) = some (.success bit)
  exact EventGraph.Config.complete_output_same _ _ _ _ _

/-- With ordinary fair first-commitment traffic, conditioning on any supported
Odd observation at that physical stop leaves Even's commitment fair. -/
theorem fixedFirstCommitment_posterior
    (observed : List app.PlayerEntry × app.PlayerView)
    (present :
      observed ∈ (((uniformLaw Bool).bind fixedFirstCommitmentRun).map oddObservation).support) :
    (fiberPosterior ((uniformLaw Bool).bind fixedFirstCommitmentRun) oddObservation observed).map
      (fun execution => evenBinding.get? execution.application.config.store) =
      (uniformLaw Bool).map (fun bit => some (.success bit)) :=
  fiberPosterior_evenBinding_of_equal_observations fixedFirstCommitmentRun
    fixedFirstCommitmentRun_oddObservation fixedFirstCommitmentRun_stored observed present

end Vegas.Examples.OddsEvensLedgerClient
