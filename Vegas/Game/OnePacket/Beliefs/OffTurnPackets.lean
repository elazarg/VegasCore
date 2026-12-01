module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.ForcedRegular
public import Vegas.Game.OnePacket.History.OwnSubmissions

@[expose] public section

/-! # Foreign submissions at forced native inputs

A completed owned event has an actual packet by its owner on the ledger or a
publicly defaulted owner. Accepted records, expiry and automatic completion
establish this invariant under the sole native executor. One-packet readiness
credentials then place each recalled submission at its own turn unless its
owner has defaulted. Forced information rules out foreign public default.
-/

noncomputable section
namespace Vegas
open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph
variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

private theorem submissions_at_turn_or_defaulted : ∀ {state}
    (_ : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state)
    (control : (application setup timeouts leaks).Control), state = some control →
    ∀ player, ∀ entry ∈ control.execution.logs player, ∀ event,
      (submittedEvent? timeouts) leaks entry.action = some event →
        entry.beforeView.application.publicView.ownTurn? player = some event ∨
          player ∈ control.execution.application.config.defaulted
  | _, .start, _, current => by cases current
  | _, .extend (source := before) prior joint legal realized, control, current => by
      have recursive := fun next same => submissions_at_turn_or_defaulted
        prior next same
      subst current
      have realizedRaw : some control ∈ ((application setup timeouts leaks).transition
        (initialDistribution
        setup)
          horizon scheduler before joint).support := realized
      cases before with
      | none =>
          change some control ∈ ((initialDistribution setup).map fun state => some
            (⟨horizon, none, ReactiveApplication.Execution.initial (application setup timeouts
              leaks)
              state⟩ : (application setup timeouts leaks).Control)).support at realizedRaw
          obtain ⟨state, supported, same⟩ := PMF.support_map .. ▸ realizedRaw
          cases Option.some.inj same
          obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
          exact fun _ _ member => (List.not_mem_nil member).elim
      | some current =>
          have earlier := recursive current rfl
          have persist (player : Player) :
              player ∈ current.execution.application.config.defaulted →
                player ∈ control.execution.application.config.defaulted := by
            intro inactive
            exact (reactive_protocol_defaulted_mono timeouts) leaks
              (initialDistribution setup) horizon
              scheduler current control joint realizedRaw inactive
          have rawPrior := (bounds.onePacketMenu timeouts leaks).toRawTrace
            (initialDistribution setup) horizon scheduler prior
          rcases current with ⟨remaining, acting, execution⟩
          cases acting with
          | some responder =>
              have localLegal := legal.2 responder
              cases selected : joint responder with
              | none =>
                  rw [selected] at localLegal
                  exact (localLegal (show (application setup timeouts leaks).actor
                    (some ⟨remaining, some responder, execution⟩) = some responder from rfl)).elim
              | some action =>
                  rw [selected] at localLegal
                  have chosen : action ∈ bounds.onePacketActions timeouts leaks responder
                      (execution.logs responder)
                      (execution.observe (application setup timeouts leaks) responder) :=
                        localLegal.2
                  have responded : some control = some (⟨remaining, none,
                      execution.respond (application setup timeouts leaks) responder action⟩ :
                        (application setup timeouts leaks).Control) := by
                    change some control ∈ (PMF.pure (some (⟨remaining, none,
                      execution.respond (application setup timeouts leaks) responder
                        ((joint responder).getD ⟨none⟩)⟩ :
                          (application setup timeouts leaks).Control))).support at realizedRaw
                    rw [selected, Option.getD_some, PMF.mem_support_pure_iff] at realizedRaw
                    exact realizedRaw
                  cases Option.some.inj responded
                  intro player entry entryMember event submitted
                  change entry ∈ (execution.respond (application setup timeouts leaks) responder
                    action).logs player at entryMember
                  rw [(respond_recall timeouts) leaks execution responder player action]
                    at entryMember
                  split at entryMember
                  · rename_i same
                    subst same
                    rcases List.mem_append.mp entryMember with old | new
                    · exact (earlier player entry old event submitted).imp id (persist player)
                    · cases List.mem_singleton.mp new
                      rcases submission_atTurn_or_unsent (timeouts := timeouts) rawPrior action
                        chosen event submitted with
                        turn | ⟨completed, owned, unsent⟩
                      · exact Or.inl turn
                      · rcases completed_packet_or_defaulted (timeouts := timeouts) rawPrior _ rfl
                            event completed player owned with
                            ⟨message, onLedger, messageSender, messageNamed⟩ | ⟨inactive, _⟩
                        · exact (unsent message onLedger messageSender messageNamed).elim
                        · exact Or.inr (persist player inactive)
                  · exact (earlier player entry entryMember event submitted).imp id (persist player)
          | none =>
              intro player entry entryMember event submitted
              rcases transition_idle_cases (timeouts := timeouts)
                (initialDistribution setup) horizon
                scheduler
                  ⟨remaining, none, execution⟩ rfl joint realizedRaw with same | ⟨command, moved⟩
              · rw [same] at entryMember
                exact (earlier player entry entryMember event submitted).imp id (persist player)
              · rw [(application setup timeouts leaks).environmentStep_recall execution _ command
                  moved]
                  at entryMember
                exact (earlier player entry entryMember event submitted).imp id (persist player)

private theorem control_of_infoOf {who : Player}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (native : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (seen : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
      native.trace =
      some (past, view)) :
    ∃ control : (application setup timeouts leaks).Control, native.state = some control ∧
      control.execution.observe (application setup timeouts leaks) who = view := by
  obtain ⟨state, trace⟩ := native
  rw [onePacket_infoOf] at seen
  cases state with
  | none => cases seen
  | some control =>
      by_cases active : control.actor = some who
      · simp only [ReactiveApplication.observe, active, ↓reduceIte] at seen
        exact ⟨control, rfl, (Prod.mk.inj (Option.some.inj seen)).2⟩
      · simp [ReactiveApplication.observe, active] at seen


/-- **No other player's off-turn packet at a forced site.** At a forced
decision input of `who`, along every history of the input, every submission of
another player names the event at that player's turn when it was made. -/
theorem submittedAtTurn_of_forcedSite {who : Player}
    {info : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InfoState who}
    (forced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
      (initialDistribution
      setup) horizon
      scheduler who info)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (decision : info = some (past, view))
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      info)
    {control : (application setup timeouts leaks).Control} (current : history.1.state = some
      control)
    {player : Player} (other : player ≠ who) :
    ∀ entry ∈ control.execution.logs player, ∀ event,
      (submittedEvent? timeouts) leaks entry.action = some event →
        entry.beforeView.application.publicView.ownTurn? player = some event := by
  subst decision
  obtain ⟨witness, witnessInfo, witnessForced⟩ := forced
  obtain ⟨found, foundState, viewEq⟩ := control_of_infoOf (timeouts := timeouts) history.1 history.2
  rw [current, Option.some.injEq] at foundState
  subst foundState
  obtain ⟨witnessControl, witnessStateEq, witnessViewEq⟩ := control_of_infoOf (timeouts := timeouts)
    witness witnessInfo
  obtain ⟨⟨state, trace⟩, _⟩ := history
  change state = some control at current
  subst current
  obtain ⟨witnessState, witnessTrace⟩ := witness
  change witnessState = some witnessControl at witnessStateEq
  subst witnessStateEq
  have witnessRecord := publicRecord_of_forced (timeouts := timeouts) who witnessControl
    witnessForced
  have sameView : control.execution.observe (application setup timeouts leaks) who =
      witnessControl.execution.observe (application setup timeouts leaks) who :=
    viewEq.trans witnessViewEq.symm
  have samePublic : control.execution.application.publicView =
      witnessControl.execution.application.publicView :=
    congrArg (fun observed : (application setup timeouts leaks).PlayerView =>
      observed.application.publicView) sameView
  have sameDefaults : control.execution.application.config.defaulted =
      witnessControl.execution.application.config.defaulted :=
    congrArg (fun publicView : PublicView setup.informationGraph =>
      publicView.observation.defaulted)
      samePublic
  intro entry entryMember event submitted
  rcases submissions_at_turn_or_defaulted trace control rfl player entry entryMember event
      submitted with turn | inactive
  · exact turn
  · exact (witnessRecord player other (sameDefaults ▸ inactive)).elim

end Vegas
