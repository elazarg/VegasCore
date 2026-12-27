module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Raw.Extension

@[expose] public section

/-! # What the extension to the raw ledger keeps

A raw assessment that extends a one-packet assessment
(`Vegas.Ledger.MessageBounds.ExtendsOnePacketAssessment`) sends the same packets
(`decodeProfile_eq`), holds the same beliefs about normalized histories
(`belief_history_map`), and continues in the same way from matching histories
(`runFrom_history_map`).
-/

noncomputable section

namespace Vegas.Ledger.MessageBounds

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph) (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (builder : (reactiveApplication deadlines leaks).Builder)

/-- **The raw client sends what the one-packet strategy says**, at every information set of the
one-packet game, reached or not. What the client recalls of its own submissions is normalized. -/
theorem ExtendsOnePacketAssessment.decodeProfile_eq
    {source : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    {target : ((bounds.rawMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    (extension : bounds.ExtendsOnePacketAssessment deadlines leaks initial horizon builder
      source target)
    (who : Player)
    (site : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).InformationSite who)
    {past : List (reactiveApplication deadlines leaks).PlayerEntry}
    {view : (reactiveApplication deadlines leaks).PlayerView}
    (same : site.1 = some ((reactiveNormalization deadlines leaks).logs who past, view)) :
    (bounds.rawMenu deadlines leaks).decodeProfile initial horizon builder target.strategy who
        past view =
      (source.strategy who site.1).map fun choice => choice.1.getD ⟨none⟩ := by
  obtain ⟨effective, strategy, _, canonical, _⟩ := extension
  have retained := strategy who site
  rw [canonical]
  refine ((reactiveNormalization deadlines leaks).decode_canonicalPolicy
    (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks)
    (bounds.rawMenu_closed deadlines leaks) initial horizon builder who (effective.strategy who)
    past view).trans ?_
  obtain ⟨info, occurs⟩ := site
  cases same
  have mapped := congrArg (PMF.map fun choice => choice.1.getD ⟨none⟩) retained
  rw [PMF.map_comp] at mapped
  exact (PMF.map_comp _ _ _).trans mapped

/-- At corresponding sites, normalizing the raw posterior gives exactly the ledger posterior
embedded as complete effective histories, retaining the whole normalized history. -/
theorem ExtendsOnePacketAssessment.belief_history_map
    {source : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    {target : ((bounds.rawMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    (extension : bounds.ExtendsOnePacketAssessment deadlines leaks initial horizon builder
      source target)
    (who : Player)
    (sourceSite : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).InformationSite who)
    (rawSite : ((bounds.rawMenu deadlines leaks).information initial horizon
      builder).InformationSite who)
    (same : (reactiveNormalization deadlines leaks).site (bounds.rawMenu deadlines leaks)
      (bounds.rawMenu_recall deadlines leaks) initial horizon builder who rawSite =
      (bounds.onePacketRestriction deadlines leaks initial horizon builder).site who sourceSite) :
    (target.belief who rawSite).map (fun history =>
      (reactiveNormalization deadlines leaks).history (bounds.rawMenu deadlines leaks)
        (bounds.rawMenu_recall deadlines leaks) initial horizon builder history.1) =
    (source.belief who sourceSite).map (fun history =>
      (bounds.onePacketRestriction deadlines leaks initial horizon builder).history
        history.1) := by
  obtain ⟨effective, _strategy, beliefs, _canonical, normalized⟩ := extension
  have projected := congrArg (fun law => law.map (fun history => history.1))
    (normalized who rawSite)
  have retained := congrArg (fun law => law.map (fun history => history.1))
    (beliefs who sourceSite)
  let whole := fun site : ((bounds.menu deadlines leaks).information initial horizon
      builder).InformationSite who =>
    (effective.belief who site).map (fun history => history.1)
  have sameWhole := congrArg whole same
  simp only [PMF.map_comp] at projected retained
  exact projected.trans (sameWhole.trans retained)

/-- Complete continuations from corresponding legal histories have identical normalized full
history laws. The evaluator's step budget is internal to complete menu evaluation. -/
theorem ExtendsOnePacketAssessment.runFrom_history_map
    {source : ((bounds.onePacketMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    {target : ((bounds.rawMenu deadlines leaks).information initial horizon
      builder).BehavioralAssessment}
    (extension : bounds.ExtendsOnePacketAssessment deadlines leaks initial horizon builder
      source target)
    (sourceHistory : ((bounds.onePacketMenu deadlines leaks).protocol initial horizon
      builder).History)
    (rawHistory : ((bounds.rawMenu deadlines leaks).protocol initial horizon builder).History)
    (same : (reactiveNormalization deadlines leaks).history (bounds.rawMenu deadlines leaks)
      (bounds.rawMenu_recall deadlines leaks) initial horizon builder rawHistory =
      (bounds.onePacketRestriction deadlines leaks initial horizon builder).history
        sourceHistory) :
    ((bounds.rawMenu deadlines leaks).runFrom initial horizon builder target.strategy
      rawHistory).map
        ((reactiveNormalization deadlines leaks).history (bounds.rawMenu deadlines leaks)
          (bounds.rawMenu_recall deadlines leaks) initial horizon builder) =
    ((bounds.onePacketMenu deadlines leaks).runFrom initial horizon builder source.strategy
      sourceHistory).map
        (bounds.onePacketRestriction deadlines leaks initial horizon builder).history := by
  obtain ⟨effective, strategy, _beliefs, canonical, _normalized⟩ := extension
  have projects (who : Player) (observed : (reactiveApplication deadlines leaks).Info) :
      (target.strategy who observed).map
          ((reactiveNormalization deadlines leaks).choice (bounds.rawMenu deadlines leaks)
            (bounds.rawMenu_recall deadlines leaks) initial horizon builder who observed) =
        effective.strategy who ((reactiveNormalization deadlines leaks).info who observed) := by
    rw [canonical]
    exact (reactiveNormalization deadlines leaks).canonicalPolicy_project
      (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks)
      (bounds.rawMenu_closed deadlines leaks) initial horizon builder who (effective.strategy who)
      observed
  have projected := (reactiveNormalization deadlines leaks).runBehavioral_projection
    (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks) initial horizon builder
    target.strategy effective.strategy projects (2 * horizon + 1) rawHistory
  have retained :=
    (bounds.onePacketRestriction deadlines leaks initial horizon builder).runFrom_law
    source.strategy effective.strategy strategy (2 * horizon + 1) sourceHistory
  rw [same] at projected
  exact projected.trans retained.symm

end Vegas.Ledger.MessageBounds
