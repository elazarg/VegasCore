module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.RecordedSilence

@[expose] public section

/-! # The owner's laws for the certificate's components at a late site

Along play from a late-delivery site, the owner's later activations at the
decided event follow its late component while it has not sent for the event,
and its prescribed component once it has (`Vegas.SiteComponentShape`). Once it
has sent, every part of the prescribed component keeps silence, and so does the
keyed law (`Vegas.lateMoves_of_silent`). So the owner's binding and opening
laws hold at every allowed state (`Vegas.OwnerBindingWithinTV_of_siteComponents`,
`Vegas.OwnerOpeningWithinBounds_of_siteComponents`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

omit [DecidableEq Player] [IExpr.ResultTypes L] in
/-- A point of a mixture lies in the support of one of its parts. -/
theorem mem_support_mix_cases {α : Type} {t : ℝ} {h0 : 0 ≤ t} {h1 : t ≤ 1} {μ ν : PMF α}
    {a : α} (member : a ∈ (mix t h0 h1 μ ν).support) : a ∈ μ.support ∨ a ∈ ν.support := by
  rw [PMF.mem_support_iff, mix_apply] at member
  by_contra neither
  rw [not_or, PMF.mem_support_iff, PMF.mem_support_iff, not_not, not_not] at neither
  rw [neither.1, neither.2, mul_zero, mul_zero, add_zero] at member
  exact member rfl

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **The owner's components at a late site.** At every allowed forced state of a
one-packet history with the key's decided event ready and the owner acting, the
owner plays the slot-trembled late component of a mixture of late options chosen
by its late-delivery key while it has not sent for the event; once it has, it
plays a slot-trembled component whose main part is the as-if-honest choice, as
the prescribed component does, or a mixture of late options. -/
def SiteComponentShape (assessment : setup.intendedModel.BehavioralAssessment) (scale : ℝ)
    (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1) {slots : Nat}
    (options : LateKey setup timeouts leaks → PMF (LateOption slots)) (key : LateKey setup timeouts
      leaks)
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (allowed : (application setup timeouts leaks).ProtocolState → Prop) : Prop :=
  ∀ event, (PublicationTurn (timeouts := timeouts) key event ∨ ∃ payload, BindingTurn (timeouts :=
    timeouts) key event payload) →
    ∀ (history : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
      (remaining : Nat) (execution : (application setup timeouts leaks).Execution),
      history.state = some ⟨remaining, some key.owner, execution⟩ →
      allowed history.state →
      ForcedState setup timeouts leaks key.owner history.state →
      execution.application.config.cut.Ready event →
      ((eventRecorded timeouts) leaks (execution.logs key.owner) event = false →
        profile key.owner (some (execution.logs key.owner,
            execution.observe (application setup timeouts leaks) key.owner)) =
          slotTrembledChoice setup timeouts leaks bounds (initialDistribution setup) horizon
            scheduler scale
            nonnegative le_one key.owner (some (execution.logs key.owner,
              execution.observe (application setup timeouts leaks) key.owner))
            ((options (LateKey.ofView setup timeouts leaks key.owner
              (execution.logs key.owner)
                (execution.observe (application setup timeouts leaks) key.owner))).bind
              (lateChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
                assessment
                key.owner (some (execution.logs key.owner,
                  execution.observe (application setup timeouts leaks) key.owner))))
            (PMF.pure (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner))))
            (slotChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
              assessment
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)))) ∧
      ((eventRecorded timeouts) leaks (execution.logs key.owner) event = true →
        ∃ main : PMF ((onePacketModel setup timeouts leaks bounds
          (initialDistribution setup) horizon
            scheduler).Choice key.owner (some (execution.logs key.owner,
              execution.observe (application setup timeouts leaks) key.owner))),
          (main = honestChoice setup timeouts leaks bounds
            (initialDistribution setup) horizon scheduler
              assessment key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) ∨
            ∃ others : PMF (LateOption slots), main = others.bind
              (lateChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
                assessment
                key.owner (some (execution.logs key.owner,
                  execution.observe (application setup timeouts leaks) key.owner)))) ∧
          profile key.owner (some (execution.logs key.owner,
              execution.observe (application setup timeouts leaks) key.owner)) =
            slotTrembledChoice setup timeouts leaks bounds
              (initialDistribution setup) horizon scheduler
              scale
              nonnegative le_one key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) main
              (PMF.pure (silenceChoice setup timeouts leaks bounds
                (initialDistribution setup) horizon
                scheduler
                key.owner (some (execution.logs key.owner,
                  execution.observe (application setup timeouts leaks) key.owner))))
              (slotChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
                assessment
                key.owner (some (execution.logs key.owner,
                  execution.observe (application setup timeouts leaks) key.owner))))

omit [Fintype Player] in
/-- A key decides one event: the owner's turn. -/
theorem turn_unique {key : LateKey setup timeouts leaks} {first second :
  setup.informationGraph.EventId}
    (firstTurn : PublicationTurn (timeouts := timeouts) key first ∨ ∃ payload, BindingTurn (timeouts
      := timeouts) key first payload)
    (secondTurn : PublicationTurn (timeouts := timeouts) key second ∨ ∃ payload, BindingTurn
      (timeouts := timeouts) key second payload) :
    first = second := by
  have own : ∀ {event}, (PublicationTurn (timeouts := timeouts) key event ∨ ∃ payload, BindingTurn
    (timeouts := timeouts) key event payload) →
      key.current.1.ownTurn? key.owner = some event := by
    intro event turn
    rcases turn with published | ⟨_, bound⟩
    · exact published.1
    · exact bound.1
  exact Option.some.inj ((own firstTurn).symm.trans (own secondTurn))

/-- The states at which the owner has not sent for the key's decided event. -/
def OwnerUnsent (key : LateKey setup timeouts leaks) : (application setup timeouts
  leaks).ProtocolState → Prop
  | none => True
  | some control => ∀ event, (PublicationTurn (timeouts := timeouts) key event ∨ ∃ payload,
    BindingTurn (timeouts := timeouts) key event
      payload) → (eventRecorded timeouts) leaks (control.execution.logs key.owner) event =
        false

/-- **The site shape restricted to unsent states is the late shape.** -/
theorem lateComponentShape_of_site (assessment : setup.intendedModel.BehavioralAssessment)
    (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1) {slots : Nat}
    (options : LateKey setup timeouts leaks → PMF (LateOption slots)) (key : LateKey setup timeouts
      leaks)
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (allowed : (application setup timeouts leaks).ProtocolState → Prop)
    (shape : SiteComponentShape (timeouts := timeouts) assessment scale nonnegative le_one options
      key profile
      allowed) :
    LateComponentShape (timeouts := timeouts) assessment scale nonnegative le_one options key
      profile
      (fun state => allowed state ∧ OwnerUnsent (timeouts := timeouts) key state) := by
  intro event turn history remaining execution current allowedState forced ready
  have unsent := allowedState.2
  rw [current] at unsent
  exact (shape event turn history remaining execution current allowedState.1 forced ready).1
    (unsent event turn)

/-- Once the owner has sent for an event, the count verdict permits no slot of
it, so every slot moves to silence. -/
theorem slotMove_of_recorded {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    (recorded : (eventRecorded timeouts) leaks (control.execution.logs who) event = true)
    (slot : Nat) :
    slotMove (timeouts := timeouts) control.execution who event slot = none := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  have recalled := (countRecall_history timeouts) leaks rawTrace
  obtain ⟨message, output, named⟩ := (history_eventRecorded_iff (timeouts := timeouts) rawTrace who
    event).mp recorded
  unfold slotMove
  split
  · rename_i permitted
    exfalso
    have first := ((countPermits_eq_true_iff _ _).mp permitted).2.2
    obtain ⟨inOutputs, owner, lower⟩ := earlierOwnPacket_of_output rawTrace who
      (slotEnvelope setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who) event slot).payload
      message output
    apply first message ⟨inOutputs, owner, ?_⟩
    · rw [named]
      rfl
    · change message.id.2 < (application setup timeouts leaks).submissionCount
        (control.execution.logs who)
      rw [← recalled.2.1 who]
      exact lower
  · rfl

omit [Fintype Player] in
/-- The keyed law of moves when every slot moves to silence. -/
theorem lateMoves_of_silent (execution : (application setup timeouts leaks).Execution) (who :
  Player)
    (event : setup.informationGraph.EventId) (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale
      ≤ 1)
    {slots : Nat} (options : PMF (LateOption slots))
    (silent : ∀ slot, slotMove (timeouts := timeouts) execution who event slot = none) :
    lateMoves (timeouts := timeouts) (bounds := bounds) execution who event scale nonnegative le_one
      options =
      PMF.pure none := by
  unfold lateMoves
  have slotConst : slotMove (timeouts := timeouts) execution who event = Function.const _ none :=
    funext silent
  have optionConst : (fun option : LateOption slots => option.elim none fun slot =>
      slotMove (timeouts := timeouts) execution who event slot.val) = Function.const _ none := by
    funext option
    cases option <;> simp [silent]
  rw [optionConst, slotConst, PMF.map_const, PMF.map_const, mix_self, mix_self]

/-- At a state of a one-packet history whose owner has sent for an event, every
choice of a component's core keeps silence when its main part is the as-if-honest
choice or a mixture of late options. -/
theorem core_silent (assessment : setup.intendedModel.BehavioralAssessment)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (recorded : (eventRecorded timeouts) leaks (control.execution.logs who) event = true)
    (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1) {slots : Nat}
    (main : PMF ((onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice
      who (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who))))
    (mainCases : main = honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler
        assessment who (some (control.execution.logs who,
          control.execution.observe (application setup timeouts leaks) who)) ∨
      ∃ others : PMF (LateOption slots), main = others.bind
        (lateChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          assessment who
          (some (control.execution.logs who,
            control.execution.observe (application setup timeouts leaks) who)))) :
    ∀ choice ∈ (mix (scale ^ 2) (sq_nonneg _) (pow_le_one₀ nonnegative le_one)
        (slotChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
          assessment who
          (some (control.execution.logs who,
            control.execution.observe (application setup timeouts leaks) who)))
        (mix scale nonnegative le_one
          (PMF.pure (silenceChoice setup timeouts leaks bounds
            (initialDistribution setup) horizon scheduler
            who
            (some (control.execution.logs who,
              control.execution.observe (application setup timeouts leaks) who))))
          main)).support,
      choice.1.getD ⟨none⟩ = ⟨none⟩ := by
  obtain ⟨honest, slot, late, silence⟩ :=
    parts_silent_of_recorded (timeouts := timeouts) assessment trace who event turn recorded
  intro choice member
  rcases mem_support_mix_cases member with slotted | inner
  · exact slot choice slotted
  · rcases mem_support_mix_cases inner with silent | mainly
    · rw [PMF.mem_support_pure_iff] at silent
      rw [silent]
      exact silence
    · rcases mainCases with rfl | ⟨others, rfl⟩
      · exact honest choice mainly
      · obtain ⟨option, _, drawn⟩ := (PMF.mem_support_bind_iff _ _ _).mp mainly
        exact late option choice drawn

/-- At a state of a one-packet history whose owner has sent for an event, every
choice the late component's core can make keeps silence. -/
theorem lateCore_silent (assessment : setup.intendedModel.BehavioralAssessment)
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? who = some event)
    (recorded : (eventRecorded timeouts) leaks (control.execution.logs who) event = true)
    (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1) {slots : Nat}
    (options : PMF (LateOption slots)) :
    ∀ choice ∈ (lateCore (timeouts := timeouts) (bounds := bounds) (horizon := horizon) (scheduler
      := scheduler)
        assessment scale nonnegative le_one options who (some (control.execution.logs who,
          control.execution.observe (application setup timeouts leaks) who))).support,
      choice.1.getD ⟨none⟩ = ⟨none⟩ := by
  obtain ⟨_, slot, late, silence⟩ :=
    parts_silent_of_recorded (timeouts := timeouts) assessment trace who event turn recorded
  intro choice member
  unfold lateCore at member
  rcases mem_support_mix_cases member with slotted | inner
  · exact slot choice slotted
  · rcases mem_support_mix_cases inner with silent | main
    · rw [PMF.mem_support_pure_iff] at silent
      rw [silent]
      exact silence
    · obtain ⟨option, _, drawn⟩ := (PMF.mem_support_bind_iff _ _ _).mp main
      exact late option choice drawn

/-- Recorded at one state of a one-packet history, recorded at every state with
the same operational state. -/
theorem recorded_congr {remaining : Nat} {actor : Option Player}
    (firstHistory secondHistory : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History)
    {first second : (application setup timeouts leaks).Execution}
    (firstCurrent : firstHistory.state = some ⟨remaining, actor, first⟩)
    (secondCurrent : secondHistory.state = some ⟨remaining, actor, second⟩)
    (same : operationalState setup timeouts leaks (some ⟨remaining, actor, first⟩) =
      operationalState setup timeouts leaks (some ⟨remaining, actor, second⟩))
    (who : Player) (event : setup.informationGraph.EventId) :
    (eventRecorded timeouts) leaks (first.logs who) event =
      (eventRecorded timeouts) leaks (second.logs who) event := by
  have firstRaw : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some ⟨remaining, actor, first⟩) :=
    firstCurrent ▸ (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
      horizon scheduler firstHistory.trace
  have secondRaw : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some ⟨remaining, actor, second⟩) :=
    secondCurrent ▸ (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
      horizon scheduler secondHistory.trace
  have outputs := outputs_congr (timeouts := timeouts) same who
  apply Bool.eq_iff_iff.mpr
  rw [history_eventRecorded_iff (timeouts := timeouts) firstRaw who event, history_eventRecorded_iff
    (timeouts := timeouts) secondRaw who event]
  change (∃ message ∈ (application setup timeouts leaks).outputs (first.logs who), _) ↔
    (∃ message ∈ (application setup timeouts leaks).outputs (second.logs who), _)
  rw [outputs]

/-- **The owner's binding law for the certificate's components.** -/
theorem OwnerBindingWithinTV_of_siteComponents {LateOption' : Type}
    (assessment : setup.intendedModel.BehavioralAssessment)
    (covers : bounds.CoversOutputValues) (capacity : 1 ≤ bounds.candidateCount)
    {slots : Nat} (slotsLe : slots ≤ bounds.candidateCount)
    (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1)
    (options : LateKey setup timeouts leaks → LateOption' → LateKey setup timeouts leaks →
      PMF (LateOption slots))
    (key : LateKey setup timeouts leaks) (option : LateOption')
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (allowed : (application setup timeouts leaks).ProtocolState → Prop)
    (shape : SiteComponentShape (timeouts := timeouts) assessment scale nonnegative le_one (options
      key option) key
      profile allowed) :
    OwnerBindingWithinTV (timeouts := timeouts) bounds horizon scheduler
      (fun key option => lateBindingMoves (timeouts := timeouts) bounds horizon scheduler scale
        nonnegative le_one
        (options key option) key) key option profile (scale ^ 3) allowed := by
  intro event payload turn history remaining execution current allowedState forced ready
  have turnBoth : PublicationTurn (timeouts := timeouts) key event ∨ ∃ payload, BindingTurn
    (timeouts
    := timeouts) key event payload :=
    Or.inr ⟨payload, turn⟩
  by_cases recorded : (eventRecorded timeouts) leaks (execution.logs key.owner) event =
      true
  · have decided := bindingTurn_of_bindingTurn (timeouts := timeouts) turn
    obtain ⟨_, ⟨outputEq, codeEq, node⟩, _⟩ := turn
    have trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
        (some ⟨remaining, some key.owner, execution⟩) := current ▸
          history.trace
    have turnOwn : execution.application.publicView.ownTurn? key.owner = some
      event :=
      ownTurn?_of_ready setup _ ready (nodeView_bind_actor outputEq codeEq)
    obtain ⟨main, mainCases, profileEq⟩ :=
      (shape event turnBoth history remaining execution current allowedState forced ready).2
        recorded
    have silent := core_silent (timeouts := timeouts) assessment trace key.owner event turnOwn
      recorded scale
      nonnegative le_one main mainCases
    rw [decodeProfile_eq_map, PMF.map_comp, profileEq]
    unfold slotTrembledChoice
    rw [mix_map]
    have coreEq : PMF.map (commitMove (timeouts := timeouts) event key.owner
      payload execution ∘
        fun choice : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
          scheduler).Choice key.owner (some (execution.logs key.owner,
            execution.observe (application setup timeouts leaks) key.owner))
              => choice.1.getD ⟨none⟩)
        (mix (scale ^ 2) (sq_nonneg _) (pow_le_one₀ nonnegative le_one)
          (slotChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
            assessment
            key.owner (some (execution.logs key.owner,
              execution.observe (application setup timeouts leaks) key.owner)))
          (mix scale nonnegative le_one
            (PMF.pure (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)))) main)) =
        PMF.pure (some none) := by
      rw [map_congr_on_support (g := Function.const _ (some none)) _ fun choice supported => by
        simp only [Function.comp, silent choice supported]
        exact commitMove_silent (timeouts := timeouts) execution]
      exact PMF.map_const _ _
    have represented : ∃ witness : (onePacketProtocol setup timeouts leaks bounds horizon
        scheduler).History × Nat × (application setup timeouts leaks).Execution,
        witness.1.state = some ⟨witness.2.1, some key.owner, witness.2.2⟩ ∧
        (operationalState setup timeouts leaks (some ⟨witness.2.1, some key.owner, witness.2.2⟩),
          commitStatuses (timeouts := timeouts) event key.owner payload
            witness.2.2.application
            witness.2.2.network.pending) =
        (operationalState setup timeouts leaks (some ⟨remaining, some key.owner, execution⟩),
          commitStatuses (timeouts := timeouts) event key.owner payload
            execution.application
            execution.network.pending) :=
      ⟨(history, remaining, execution), current, rfl⟩
    have movesEq : lateBindingMoves (timeouts := timeouts) bounds horizon scheduler scale
      nonnegative le_one
        (options key option) key
        (operationalState setup timeouts leaks (some ⟨remaining, some key.owner, execution⟩),
          commitStatuses (timeouts := timeouts) event key.owner payload
            execution.application
            execution.network.pending) = PMF.pure none := by
      unfold lateBindingMoves
      rw [decided]
      simp only
      rw [dite_eq_left represented]
      have spec := represented.choose_spec
      generalize represented.choose = witness at spec ⊢
      obtain ⟨chosenHistory, chosenRemaining, chosenExecution⟩ := witness
      obtain ⟨chosenCurrent, chosenImage⟩ := spec
      have same := (Prod.mk.inj chosenImage).1
      have remainingEq : chosenRemaining = remaining := SameOperational.remaining same
      subst remainingEq
      have chosenTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
          (some ⟨chosenRemaining, some key.owner, chosenExecution⟩) :=
        chosenCurrent ▸ chosenHistory.trace
      have chosenRecorded : (eventRecorded timeouts) leaks
          (chosenExecution.logs key.owner) event = true := by
        rw [recorded_congr (timeouts := timeouts) chosenHistory history chosenCurrent current same
          key.owner event]
        exact recorded
      exact lateMoves_of_silent (timeouts := timeouts) _ _ _ _ _ _ _
        (slotMove_of_recorded (timeouts := timeouts) chosenTrace key.owner
          event chosenRecorded)
    beta_reduce
    rw [coreEq, movesEq, PMF.pure_map]
    exact (PMF.WithinTV.mix_right _ _ _ _ _).mono
      (uniformTier_le_cube horizon nonnegative le_one)
  · have unsent : (eventRecorded timeouts) leaks (execution.logs key.owner)
      event =
        false := by
      cases value : (eventRecorded timeouts) leaks (execution.logs key.owner)
        event
      · rfl
      · exact (recorded value).elim
    have lateShape := lateComponentShape_of_site (timeouts := timeouts) assessment scale nonnegative
      le_one
      (options key option) key profile allowed shape
    have law := OwnerBindingWithinTV_of_lateComponents (timeouts := timeouts) assessment covers
      capacity
      slotsLe scale
      nonnegative le_one options key option profile
      (allowed := fun state => allowed state ∧ OwnerUnsent (timeouts := timeouts) key state)
      fun event payload turn => lateShape event (Or.inr ⟨payload, turn⟩)
    refine law event payload turn history remaining execution current ⟨allowedState, ?_⟩ forced
      ready
    rw [current]
    intro other otherTurn
    rw [turn_unique (timeouts := timeouts) otherTurn turnBoth]
    exact unsent

open Classical in
/-- **The owner's opening law for the certificate's components.** -/
theorem OwnerOpeningWithinBounds_of_siteComponents {LateOption' : Type}
    (assessment : setup.intendedModel.BehavioralAssessment)
    (covers : bounds.CoversOutputValues) {slots : Nat}
    (scale : ℝ) (nonnegative : 0 ≤ scale) (le_one : scale ≤ 1)
    (options : LateKey setup timeouts leaks → LateOption' → LateKey setup timeouts leaks →
      PMF (LateOption slots))
    (key : LateKey setup timeouts leaks) (option : LateOption')
    (profile : ∀ player,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).BehavioralPolicy player)
    (allowed : (application setup timeouts leaks).ProtocolState → Prop)
    (shape : SiteComponentShape (timeouts := timeouts) assessment scale nonnegative le_one (options
      key option) key
      profile allowed) :
    OwnerOpeningWithinBounds (timeouts := timeouts) bounds horizon scheduler
      (fun key option => lateOpeningSilence (timeouts := timeouts) bounds horizon scheduler
        assessment scale nonnegative
        le_one (options key option) key) key option profile (scale ^ 3) (scale ^ 3) allowed := by
  intro event turn history control current allowedState forced ready acting
  have turnBoth : PublicationTurn (timeouts := timeouts) key event ∨ ∃ payload, BindingTurn
    (timeouts
    := timeouts) key event payload :=
    Or.inl turn
  have turnEq := turnEvent_of_publicationTurn (timeouts := timeouts) turn
  rcases control with ⟨remaining, actor, execution⟩
  change actor = some key.owner at acting
  subst acting
  by_cases recorded : (eventRecorded timeouts) leaks (execution.logs key.owner) event =
      true
  · obtain ⟨_, payload, binding, checks, outputEq, codeEq, view⟩ := turn
    have trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
        (some ⟨remaining, some key.owner, execution⟩) := current ▸
          history.trace
    have turnOwn : execution.application.publicView.ownTurn? key.owner = some
      event :=
      ownTurn?_of_ready setup _ ready (nodeView_resolve_actor outputEq codeEq)
    obtain ⟨main, mainCases, profileEq⟩ :=
      (shape event turnBoth history remaining execution current
        (by rw [current]; exact allowedState) (by rw [current]; exact forced) ready).2 recorded
    have silent := core_silent (timeouts := timeouts) assessment trace key.owner event turnOwn
      recorded scale
      nonnegative le_one main mainCases
    have represented : ∃ witness : (onePacketProtocol setup timeouts leaks bounds horizon
        scheduler).History × Nat × (application setup timeouts leaks).Execution,
        witness.1.state = some ⟨witness.2.1, some key.owner, witness.2.2⟩ ∧
        witness.2.2.application.config.cut.Ready event ∧
        operationalState setup timeouts leaks (some ⟨witness.2.1, some key.owner, witness.2.2⟩) =
          operationalState setup timeouts leaks (some ⟨remaining, some key.owner, execution⟩) :=
      ⟨(history, remaining, execution), current, ready, rfl⟩
    have silenceEq : lateOpeningSilence (timeouts := timeouts) bounds horizon scheduler assessment
      scale nonnegative
        le_one (options key option) key
        (operationalState setup timeouts leaks (some ⟨remaining, some key.owner, execution⟩)) =
        PMF.pure true := by
      unfold lateOpeningSilence
      rw [turnEq]
      simp only
      rw [dite_eq_left represented]
      have spec := represented.choose_spec
      generalize represented.choose = witness at spec ⊢
      obtain ⟨chosenHistory, chosenRemaining, chosenExecution⟩ := witness
      obtain ⟨chosenCurrent, chosenReady, chosenSame⟩ := spec
      have remainingEq : chosenRemaining = remaining := SameOperational.remaining chosenSame
      subst remainingEq
      have chosenTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
          (some ⟨chosenRemaining, some key.owner, chosenExecution⟩) :=
        chosenCurrent ▸ chosenHistory.trace
      have chosenRecorded : (eventRecorded timeouts) leaks
          (chosenExecution.logs key.owner) event = true := by
        rw [recorded_congr (timeouts := timeouts) chosenHistory history chosenCurrent current
          chosenSame key.owner
          event]
        exact recorded
      have chosenSilent := lateCore_silent (timeouts := timeouts) (bounds := bounds) (horizon :=
        horizon)
        (scheduler := scheduler) assessment chosenTrace key.owner event
        (ownTurn?_of_ready setup _ chosenReady (nodeView_resolve_actor outputEq codeEq))
        chosenRecorded scale nonnegative le_one (options key option (LateKey.ofView setup timeouts
          leaks
          key.owner (chosenExecution.logs key.owner)
          (chosenExecution.observe (application setup timeouts leaks) key.owner)))
      simp only
      rw [map_congr_on_support (g := Function.const _ true) _ fun choice supported => by
        simp only [choiceSilent, chosenSilent choice supported, Function.const_apply,
          decide_true]]
      exact PMF.map_const _ _
    beta_reduce
    rw [silenceEq, expect_pure, decodeProfile_eq_map, profileEq]
    unfold slotTrembledChoice
    rw [expect_map, expect_map]
    set core := mix (scale ^ 2) (sq_nonneg _) (pow_le_one₀ nonnegative le_one)
      (slotChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        assessment
        key.owner
        (some (execution.logs key.owner,
          execution.observe (application setup timeouts leaks) key.owner)))
      (mix scale nonnegative le_one
        (PMF.pure (silenceChoice setup timeouts leaks bounds
          (initialDistribution setup) horizon scheduler
          key.owner (some (execution.logs key.owner,
            execution.observe (application setup timeouts leaks) key.owner))))
              main) with coreEq
    have close := (PMF.WithinTV.mix_right (scale ^ uniformTierPower horizon)
      (pow_nonneg nonnegative _)
      (pow_le_one₀ nonnegative le_one)
      ((bounds.onePacketMenu timeouts leaks).uniformPolicy (initialDistribution setup) horizon
        scheduler key.owner (some (execution.logs key.owner,
          execution.observe (application setup timeouts leaks) key.owner))) core).mono
        (uniformTier_le_cube horizon nonnegative le_one)
    constructor
    · have unit : ∀ choice, 0 ≤ ((fun action : (application setup timeouts leaks).Action =>
          if action.transmission = none then (1 : ℝ) else 0) ∘ fun choice :
            (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler).Choice
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) =>
            choice.1.getD ⟨none⟩) choice ∧
          ((fun action : (application setup timeouts leaks).Action =>
            if action.transmission = none then (1 : ℝ) else 0) ∘ fun choice :
              (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
                scheduler).Choice
                key.owner (some (execution.logs key.owner,
                  execution.observe (application setup timeouts leaks) key.owner)) =>
              choice.1.getD ⟨none⟩) choice ≤ 1 := fun choice => by
        simp only [Function.comp]
        split <;> norm_num
      have coreOne : expect core ((fun action : (application setup timeouts leaks).Action =>
          if action.transmission = none then (1 : ℝ) else 0) ∘ fun choice :
            (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler).Choice
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) =>
            choice.1.getD ⟨none⟩) = 1 := by
        rw [expect_congr_on_support (g := fun _ => (1 : ℝ)) fun choice supported => by
          simp only [Function.comp, silent choice supported, ↓reduceIte]]
        exact expect_constant core 1
      have near := close.abs_expect_sub_le_interval _ 0 1
        (fun point _ => by simpa only [zero_add] using unit point)
      simp only [mul_one] at near
      rw [coreOne] at near
      simpa only [↓reduceIte] using near
    · set rest : (application setup timeouts leaks).Action → ℝ := fun action =>
        if action.transmission = none ∨ OpensTurn (timeouts := timeouts) event key.owner
          execution action then 0 else 1
        with restEq
      have unit : ∀ choice, 0 ≤ (rest ∘ fun choice :
            (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler).Choice
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) =>
            choice.1.getD ⟨none⟩) choice ∧
          (rest ∘ fun choice :
            (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler).Choice
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) =>
            choice.1.getD ⟨none⟩) choice ≤ 1 := fun choice => by
        simp only [Function.comp, restEq]
        split <;> norm_num
      have coreZero : expect core (rest ∘ fun choice :
            (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
              scheduler).Choice
              key.owner (some (execution.logs key.owner,
                execution.observe (application setup timeouts leaks) key.owner)) =>
            choice.1.getD ⟨none⟩) = 0 := by
        rw [expect_congr_on_support (g := fun _ => (0 : ℝ)) fun choice supported => by
          simp only [Function.comp, silent choice supported, restEq, true_or, ↓reduceIte]]
        exact expect_zero core
      have near := close.abs_expect_sub_le_interval _ 0 1
        (fun point _ => by simpa only [zero_add] using unit point)
      simp only [mul_one] at near
      rw [coreZero, sub_zero] at near
      exact (abs_le.mp near).2
  · have unsent : (eventRecorded timeouts) leaks (execution.logs key.owner)
      event =
        false := by
      cases value : (eventRecorded timeouts) leaks (execution.logs key.owner)
        event
      · rfl
      · exact (recorded value).elim
    have lateShape := lateComponentShape_of_site (timeouts := timeouts) assessment scale nonnegative
      le_one
      (options key option) key profile allowed shape
    have law := OwnerOpeningWithinBounds_of_lateComponents
      (timeouts := timeouts) assessment covers scale
      nonnegative le_one
      options key option profile (allowed := fun state => allowed state ∧ OwnerUnsent (timeouts :=
        timeouts) key state)
      fun event turn => lateShape event (Or.inl turn)
    refine law event turn history _ current ⟨allowedState, ?_⟩ forced ready rfl
    intro other otherTurn
    rw [turn_unique (timeouts := timeouts) otherTurn turnBoth]
    exact unsent

end Vegas
