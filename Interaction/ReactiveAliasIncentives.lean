module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveAliasStrategy
public import Interaction.ReactiveAliasAdmissibility
public import Interaction.ReactiveResponseEvaluation

@[expose] public section

/-! # Continuation incentives under private response normalization

Canonical policies read normalized own recall. An arbitrary raw deviation is
realized behaviorally by retaining only its private response names internally.
The continuation comparison uses the assessment's projected beliefs and the
same remaining protocol horizon.
-/

noncomputable section

namespace Interaction.ReactiveApplication.SubmissionNormalization

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal]
  {app : ReactiveApplication Principal}
  (normal : app.SubmissionNormalization) (raw : app.ResponseMenu)
  (stable : ∀ who past view,
    raw.actions who (normal.logs who past) view = raw.actions who past view)
  (closed : ∀ who past view response, response ∈ raw.actions who past view →
    normal.action who past view response ∈ raw.actions who past view)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

theorem decode_canonicalPolicy (who : Principal)
    (source : ((normal.menu raw).information initial horizon builder).BehavioralPolicy who)
    (past : List app.PlayerEntry) (view : app.PlayerView) :
    app.decodePolicy (raw.embedPolicy initial horizon builder who
        (normal.canonicalPolicy raw stable closed initial horizon builder who source)) past view =
      app.decodePolicy ((normal.menu raw).embedPolicy initial horizon builder who source)
        (normal.logs who past) view := by
  simp only [decodePolicy, ResponseMenu.embedPolicy, canonicalPolicy, PMF.map_comp]
  rfl

theorem decode_canonicalProfile
    (source : ∀ who,
      ((normal.menu raw).information initial horizon builder).BehavioralPolicy who) :
    raw.decodeProfile initial horizon builder (fun who =>
        normal.canonicalPolicy raw stable closed initial horizon builder who (source who)) =
      (fun who past view => (normal.menu raw).decodeProfile initial horizon builder source who
        (normal.logs who past) view) := by
  funext who past view
  exact normal.decode_canonicalPolicy raw stable closed initial horizon builder who
    (source who) past view

theorem decodeProfile_normal
    (source : ∀ who,
      ((normal.menu raw).information initial horizon builder).BehavioralPolicy who)
    (who : Principal) (past : List app.PlayerEntry) (view : app.PlayerView)
    (response : app.Action)
    (supported : response ∈
      ((normal.menu raw).decodeProfile initial horizon builder source who past view).support) :
    normal.action who past view response = response :=
  normal.menu_normal raw who past view response
    ((normal.menu raw).decode_embedPolicy_covered initial horizon builder who (source who)
      past view response supported)

theorem aliasDeviation_finish
    (source : ∀ who,
      ((normal.menu raw).information initial horizon builder).BehavioralPolicy who)
    (who : Principal)
    (alternative : (raw.information initial horizon builder).BehavioralPolicy who)
    (execution : app.Execution) (valid : execution.InputRecall app)
    (remaining : Nat) (actor : Option Principal) :
    (app.finish initial horizon builder
      (raw.decodeProfile initial horizon builder (GameTheory.Profile.update
        (sig := (raw.information initial horizon builder).behavioralSignature)
        (fun player => normal.canonicalPolicy raw stable closed initial horizon builder
          player (source player)) who alternative)) (some ⟨remaining, actor, execution⟩)).map
            normal.state =
      app.finish initial horizon builder
        ((normal.menu raw).decodeProfile initial horizon builder (GameTheory.Profile.update
          (sig := ((normal.menu raw).information initial horizon builder).behavioralSignature)
            source who (normal.aliasDeviation raw initial horizon builder who
              (execution.logs who) alternative)))
          (normal.state (some ⟨remaining, actor, execution⟩)) := by
  rw [raw.decodeProfile_update, (normal.menu raw).decodeProfile_update,
    normal.decode_canonicalProfile, normal.decode_aliasDeviation raw stable]
  have law := normal.aliasImplementation_behavioral_continuation who
    (app.decodePolicy (raw.embedPolicy initial horizon builder who alternative))
    ((normal.menu raw).decodeProfile initial horizon builder source)
    (normal.decodeProfile_normal raw initial horizon builder source)
    builder remaining actor execution valid
  change _ = ((app.resume _ actor (normal.execution execution)).bind _).map app.finished
  rw [law, PMF.map_comp]
  simp only [finish, PMF.map_comp]
  rfl

variable [Finite Principal]

theorem aliasDeviation_historyDistribution
    (source : ∀ who,
      ((normal.menu raw).information initial horizon builder).BehavioralPolicy who)
    (who : Principal)
    (alternative : (raw.information initial horizon builder).BehavioralPolicy who)
    (current : (raw.protocol initial horizon builder).History)
    (past : List app.PlayerEntry) (view : app.PlayerView)
    (observed : (raw.information initial horizon builder).infoOf who current.trace =
      some (past, view)) :
    (((raw.information initial horizon builder).runBehavioralFrom
      (GameTheory.Profile.update
        (sig := (raw.information initial horizon builder).behavioralSignature)
        (fun player => normal.canonicalPolicy raw stable closed initial horizon builder
          player (source player)) who alternative) (2 * horizon + 1) current).map History.state).map
            normal.state =
      (((normal.menu raw).information initial horizon builder).runBehavioralFrom
        (GameTheory.Profile.update
          (sig := ((normal.menu raw).information initial horizon builder).behavioralSignature)
            source who (normal.aliasDeviation raw initial horizon builder who
              past alternative)) (2 * horizon + 1)
          (normal.history raw stable initial horizon builder current)).map History.state := by
  have sourceBound := app.trace_bound initial horizon builder
    ((normal.menu raw).toRawTrace initial horizon builder
      (normal.trace raw stable initial horizon builder current.trace))
  have targetBound := app.trace_bound initial horizon builder
    (raw.toRawTrace initial horizon builder current.trace)
  rw [raw.run_eq_finish initial horizon builder _ _ current (by omega),
    (normal.menu raw).run_eq_finish initial horizon builder _ _ _ (by
      change app.rank horizon (normal.state current.state) ≤ _
      omega)]
  change (raw.signals initial horizon builder).infoOf who current.trace =
    some (past, view) at observed
  rw [raw.info] at observed
  have valid := app.history_inputRecall initial horizon builder
    (raw.toRawTrace initial horizon builder current.trace)
  cases stateEq : current.state with
  | none => simp only [stateEq, observe] at observed; cases observed
  | some control =>
      rw [stateEq] at observed
      dsimp only [observe] at observed
      split at observed
      · have remembered := congrArg Prod.fst (Option.some.inj observed)
        dsimp only at remembered
        change (app.finish initial horizon builder _ (some control)).map normal.state =
          app.finish initial horizon builder _ (normal.state current.state)
        rw [stateEq, ← remembered]
        exact normal.aliasDeviation_finish raw stable closed initial horizon builder source who
          alternative control.execution (by simpa only [stateEq, runInvariant] using valid)
            control.remaining control.actor
      · cases observed

end Interaction.ReactiveApplication.SubmissionNormalization
