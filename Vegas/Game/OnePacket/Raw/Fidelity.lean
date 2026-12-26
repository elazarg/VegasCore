module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.AssessmentFidelity
public import Vegas.Game.OnePacket.Raw.RawCoverage

@[expose] public section

/-! # The raw ledger keeps what the one-packet game keeps

The raw ledger adds forbidden packets, and other names for a player's own packets. The audit deters
the first, and the second make no difference. So if a one-packet assessment keeps the decisions and
beliefs of an assessment of the program, then its extension to the raw ledger keeps them too
(`Vegas.AssessmentFidelity.raw`).

The contract does not see the names, so a raw history has played the same history of the program as
its normalization (`Vegas.programHistory?_normal`).
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "one" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds Initial horizon scheduler

section Normalization

variable {who : Player}

omit [Fintype Player] in
private theorem projectView_normal (info : (app).Info) :
    projectView setup timeouts leaks who (((reactiveNormalization timeouts) leaks).info who info) =
      projectView setup timeouts leaks who info := by
  cases info <;> rfl

omit [Fintype Player] in
private theorem eventRecorded_normal (past : List (app).PlayerEntry)
    (event : setup.informationGraph.EventId) :
    (eventRecorded timeouts) leaks (((reactiveNormalization timeouts) leaks).logs who past) event =
      (eventRecorded timeouts) leaks past event := by
  induction past using List.reverseRecOn with
  | nil => rfl
  | append_singleton past entry ih =>
      rw [ReactiveApplication.SubmissionNormalization.recall_append]
      simp only [eventRecorded, List.any_append, List.any_cons, List.any_nil] at ih ⊢
      rw [ih]
      obtain ⟨_, ⟨_ | _⟩, _⟩ := entry <;> rfl

omit [Fintype Player] in
private theorem pendingEvent_normal (info : (app).Info) :
    pendingEvent setup timeouts leaks who (((reactiveNormalization timeouts) leaks).info who info) =
      pendingEvent setup timeouts leaks who info := by
  obtain _ | ⟨past, view⟩ := info
  · rfl
  · exact congrArg (Option.filter · _) (funext fun event =>
      congrArg not (eventRecorded_normal past event))

omit [Fintype Player] in
private theorem activated_normal (past : List (app).PlayerEntry)
    (event : setup.informationGraph.EventId) :
    (∀ entry ∈ ((reactiveNormalization timeouts) leaks).logs who past,
        ¬ ActivatedAt setup timeouts leaks who event entry) ↔
      ∀ entry ∈ past, ¬ ActivatedAt setup timeouts leaks who event entry := by
  induction past using List.reverseRecOn with
  | nil => exact Iff.rfl
  | append_singleton past entry ih =>
      rw [ReactiveApplication.SubmissionNormalization.recall_append]
      simp only [List.forall_mem_append, List.forall_mem_singleton, ih]
      exact Iff.rfl

omit [Fintype Player] in
private theorem firstActivation_normal (info : (app).Info) :
    FirstActivation setup timeouts leaks who (((reactiveNormalization timeouts) leaks).info who
        info) ↔ FirstActivation setup timeouts leaks who info := by
  unfold FirstActivation
  rw [pendingEvent_normal]
  constructor
  · rintro ⟨_, view, event, same, pending, never⟩
    obtain _ | ⟨past, view⟩ := info
    · cases same
    · cases same
      exact ⟨past, view, event, rfl, pending, (activated_normal past event).mp never⟩
  · rintro ⟨past, view, event, rfl, pending, never⟩
    exact ⟨_, view, event, rfl, pending, (activated_normal past event).mpr never⟩

end Normalization

omit [Fintype Player] in
/-- Aliases do not change the history of the program that the contract has played. -/
theorem programHistory?_normal (state : (app).ProtocolState) :
    programHistory? (omits := omits) setup timeouts leaks
        (((reactiveNormalization timeouts) leaks).state state) =
      programHistory? setup timeouts leaks state := by
  cases state <;> rfl

/-- The information at a turn of the raw ledger occurs in the one-packet game, up to aliases. -/
private theorem ProgramTurn.exists_site {who : Player}
    {source : (setup.offeredModel omits).InformationSite who} {info : (app).Info}
    (turn : ProgramTurn O timeouts leaks bounds horizon scheduler source info) :
    ∃ site : (N).InformationSite who,
      ((reactiveNormalization timeouts) leaks).info who info = site.1 ∧
        ProgramTurn O timeouts leaks bounds horizon scheduler source site.1 := by
  obtain ⟨h, x, d, acting, same⟩ := turn.own
  obtain ⟨control, _, _, there, _⟩ := atTurn_of_turn acting.1 acting.2
  obtain ⟨site, seen⟩ := (N).exists_informationSite_of_active who h (there.running there.acting)
    (there.active_iff.mpr there.acting)
  refine ⟨site, same.symm.trans seen.symm, ?_, h, x, d, acting, ?_⟩
  · rw [seen]
    refine turn.projected.trans ((projectView_normal info).symm.trans ?_)
    exact congrArg (projectView setup timeouts leaks who) same.symm
  · rw [seen]
    exact (bounds.onePacket_history_info_normal timeouts leaks Initial horizon scheduler who h).symm

/-- **The raw ledger keeps the decisions and beliefs that the one-packet game keeps.** -/
theorem AssessmentFidelity.raw {assessment : (setup.offeredModel omits).BehavioralAssessment}
    {native : (N).BehavioralAssessment}
    {target : ((raw).information Initial horizon scheduler).BehavioralAssessment}
    (fidelity : AssessmentFidelity O timeouts leaks bounds horizon scheduler (one) assessment
      native)
    (extension : bounds.ExtendsOnePacketAssessment timeouts leaks Initial horizon scheduler native
      target) :
    AssessmentFidelity O timeouts leaks bounds horizon scheduler (raw) assessment target where
  coverage := by
    intro who source
    obtain ⟨site, turn, first⟩ := fidelity.coverage source
    obtain ⟨rawSite, same⟩ := bounds.exists_raw_site_of_onePacket_site timeouts leaks Initial
      horizon scheduler who site
    have shown : ((reactiveNormalization timeouts) leaks).info who rawSite.1 = site.1 :=
      congrArg Subtype.val same
    refine ⟨rawSite, ⟨?_, ?_⟩, (firstActivation_normal rawSite.1).mp (shown ▸ first)⟩
    · exact turn.projected.trans ((congrArg (projectView setup timeouts leaks who) shown.symm).trans
        (projectView_normal rawSite.1))
    · exact (congrArg _ (shown.trans (bounds.onePacket_site_info_normal timeouts leaks Initial
        horizon scheduler who site).symm)).mpr turn.own
  belief := by
    intro who source site turn
    obtain ⟨retained, shown, turn'⟩ := turn.exists_site
    have law := congrArg (PMF.map fun history =>
        (programHistory? (omits := omits) setup timeouts leaks history.state).map O.outline.spot)
      (MessageBounds.ExtendsOnePacketAssessment.belief_history_map bounds timeouts leaks Initial
        horizon scheduler extension who retained site (Subtype.ext shown))
    refine Eq.trans (congrArg (PMF.map · _) (funext fun history => ?_))
      ((PMF.map_comp _ _ _).symm.trans (law.trans ((PMF.map_comp _ _ _).trans
        (fidelity.belief source retained turn'))))
    exact congrArg (Option.map O.outline.spot) (programHistory?_normal history.1.state).symm
  speech := by
    intro who source site turn
    obtain ⟨retained, shown, turn'⟩ := turn.exists_site
    obtain ⟨now, sure, law⟩ := fidelity.speech source retained turn'
    refine ⟨now, fun first => sure (shown ▸ (firstActivation_normal site.1).mpr first), ?_⟩
    obtain ⟨info, occurs⟩ := site
    obtain _ | ⟨past, view⟩ := info
    · obtain ⟨h, _, _, acting, same⟩ := turn.own
      obtain ⟨_, _, _, there, _⟩ := atTurn_of_turn acting.1 acting.2
      cases (there.info there.acting).symm.trans same
    · have sends := congrArg (PMF.map (spoken setup timeouts leaks))
        (extension.decodeProfile_eq bounds timeouts leaks Initial horizon scheduler who retained
          (past := past) (view := view) shown.symm)
      have reads (choice : Option (app).Action) :
          spoken setup timeouts leaks (choice.getD ⟨none⟩) =
            choice.bind (spoken setup timeouts leaks) := by
        cases choice <;> rfl
      have decoded : ((raw).decodeProfile Initial horizon scheduler target.strategy who past
          view).map (spoken setup timeouts leaks) = (target.strategy who (some (past, view))).map
            fun choice => choice.1.bind (spoken setup timeouts leaks) :=
        (congrArg (PMF.map _) (PMF.map_comp _ _ _)).trans ((PMF.map_comp _ _ _).trans
          (congrArg (PMF.map · _) (funext fun choice => reads choice.1)))
      exact decoded.symm.trans (sends.trans ((PMF.map_comp _ _ _).trans
        (Eq.trans (congrArg (PMF.map · _) (funext fun choice => reads choice.1)) law)))

end Vegas
