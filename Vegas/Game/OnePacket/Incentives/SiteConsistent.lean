module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.OpeningDistribution
public import Interaction.ReactiveControlRecall

@[expose] public section

/-! # States consistent with a late-delivery site

A profile that installs a law at one information state of the owner differs
from the assessment's strategy only there. Play from that site visits states at
which the owner either is at the site itself or has recalled past it
(`Vegas.SiteConsistent`); every control step keeps such states
(`Vegas.SiteConsistent.advance`), and the site's histories start in them
(`Vegas.siteConsistent_of_history`). At such a state, an owner activation with
the site's late-delivery key is the site itself (`Vegas.siteConsistent_key`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- The recall of an information state; empty at a non-decision input. -/
def infoRecall : (application setup timeouts leaks).Info → List (application setup timeouts
  leaks).PlayerEntry
  | none => []
  | some (past, _) => past

/-- **Consistent with a site.** The owner acts at the site's information, or its
recall is strictly longer than the site's recall. -/
def SiteConsistent (who : Player) (info : (application setup timeouts leaks).Info) :
    (application setup timeouts leaks).ProtocolState → Prop
  | none => False
  | some control => (info.isSome ∧ (application setup timeouts leaks).observe who (some control) =
    info) ∨
      ∃ entry rest, control.execution.logs who = infoRecall (timeouts := timeouts) info ++ entry
        :: rest

/-- A step from a site or its later recall has a first entry past the site's
recall. That entry comes from the site's view or was already present. -/
theorem SiteConsistent.advance {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler}
    (players : Player → (application setup timeouts leaks).Policy) (who : Player)
    (info : (application setup timeouts leaks).Info)
    (control : (application setup timeouts leaks).Control)
    (consistent : SiteConsistent (timeouts := timeouts) who info (some control))
    {next : (application setup timeouts leaks).ProtocolState}
    (member : next ∈ ((application setup timeouts leaks).controlStep
      (initialDistribution setup) horizon scheduler players (some control)).support) :
    ∃ control', next = some control' ∧ ∃ first rest,
      control'.execution.logs who = infoRecall (timeouts := timeouts) info ++ first :: rest ∧
      (info = some (control.execution.logs who, first.beforeView) ∨
        ∃ earlier, control.execution.logs who =
          infoRecall (timeouts := timeouts) info ++ first :: earlier) := by
  obtain ⟨control', rfl, acted, idle⟩ := (application setup timeouts leaks).controlStep_recall
    (initialDistribution setup) horizon scheduler players control member who
  refine ⟨control', rfl, ?_⟩
  rcases consistent with ⟨observed, atSite⟩ | ⟨first, earlier, longer⟩
  · have acting : control.actor = some who := by
      by_contra notActing
      simp only [ReactiveApplication.observe, notActing, ↓reduceIte] at atSite
      rw [← atSite] at observed
      cases observed
    obtain ⟨first, before, appended⟩ := acted acting
    simp only [ReactiveApplication.observe, acting, ↓reduceIte] at atSite
    refine ⟨first, [], ?_, Or.inl ?_⟩
    · rw [← atSite]
      exact appended
    · rw [before]
      exact atSite.symm
  · by_cases acting : control.actor = some who
    · obtain ⟨added, _, appended⟩ := acted acting
      exact ⟨first, earlier ++ [added], by rw [appended, longer]; simp, Or.inr ⟨earlier, longer⟩⟩
    · exact ⟨first, earlier, (idle acting).trans longer, Or.inr ⟨earlier, longer⟩⟩

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- A history of a site is consistent with it. -/
theorem siteConsistent_of_history {who : Player}
    {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite
      who}
    {key : LateKey setup timeouts leaks} (siteKey : lateKey setup timeouts leaks who site.1 = some
      key)
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1) :
    SiteConsistent (timeouts := timeouts) who site.1 history.1.state := by
  have info := history.2
  rw [onePacket_infoOf] at info
  cases current : history.1.state with
  | none =>
      rw [current] at info
      rw [← info] at siteKey
      cases siteKey
  | some control =>
      rw [current] at info
      left
      refine ⟨?_, info⟩
      cases site_info : site.1 with
      | none =>
          rw [site_info] at siteKey
          cases siteKey
      | some _ => rfl

omit [Fintype Player] in
/-- **At a consistent state, the site's key is the site.** At a state consistent
with a site, an owner whose late-delivery key is the site's key observes the
site's information. -/
theorem siteConsistent_key {who : Player} {info : (application setup timeouts leaks).Info}
    {key : LateKey setup timeouts leaks} (siteKey : lateKey setup timeouts leaks who info = some
      key)
    {control : (application setup timeouts leaks).Control}
    (consistent : SiteConsistent (timeouts := timeouts) who info (some control))
    (sameKey : LateKey.ofView setup timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) = key) :
    (application setup timeouts leaks).observe who (some control) = info := by
  rcases consistent with ⟨_, atSite⟩ | ⟨entry, rest, longer⟩
  · exact atSite
  · exfalso
    cases info with
    | none => cases siteKey
    | some info =>
        rcases info with ⟨past, view⟩
        simp only [lateKey, Option.some.injEq] at siteKey
        have lengths := congrArg (fun key : LateKey setup timeouts leaks => key.recalled.length)
          (sameKey.trans siteKey.symm)
        simp only [LateKey.ofView, List.length_map, longer, infoRecall, List.length_append,
          List.length_cons] at lengths
        omega

end Vegas
