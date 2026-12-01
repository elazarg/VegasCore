module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.OpeningDistribution

@[expose] public section

/-! # States consistent with a late-delivery site

A profile that installs a law at one information state of the owner differs
from the assessment's strategy only there. Play from that site visits states at
which the owner either is at the site itself or has recalled past it
(`Vegas.SiteConsistent`); every control step keeps such states
(`Vegas.siteConsistent_step`), and the site's histories start in them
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
recall strictly longer the site's recall. -/
def SiteConsistent (who : Player) (info : (application setup timeouts leaks).Info) :
    (application setup timeouts leaks).ProtocolState → Prop
  | none => False
  | some control => (info.isSome ∧ (application setup timeouts leaks).observe who (some control) =
    info) ∨
      ∃ entry rest, control.execution.logs who = infoRecall (timeouts := timeouts) info ++ entry
        :: rest

/-- The control step appends one entry to the recall of an acting player and
keeps every other player's recall. -/
theorem controlStep_recall {horizon : Nat} {scheduler : (application setup timeouts
  leaks).Scheduler}
    (players : Player → (application setup timeouts leaks).Policy)
    (control : (application setup timeouts leaks).Control) {next : (application setup timeouts
      leaks).ProtocolState}
    (member : next ∈ ((application setup timeouts leaks).controlStep
      (initialDistribution setup) horizon
      scheduler
      players (some control)).support) (who : Player) :
    ∃ control', next = some control' ∧
      (control.actor = some who → ∃ entry, control'.execution.logs who =
        control.execution.logs who ++ [entry]) ∧
      (control.actor ≠ some who →
        control'.execution.logs who = control.execution.logs who) := by
  rcases control with ⟨remaining, actor, execution⟩
  unfold ReactiveApplication.controlStep at member
  cases actor with
  | none =>
      have idle : (none : Option Player) ≠ some who := fun same => by cases same
      cases remaining with
      | zero =>
          exact ⟨_, (PMF.mem_support_pure_iff _ _).mp member, fun acting => (idle acting).elim,
            fun _ => rfl⟩
      | succ remaining =>
          obtain ⟨command, _, moved⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ member)
          obtain ⟨next', supported, rfl⟩ := PMF.support_map .. ▸ moved
          exact ⟨_, rfl, fun acting => (idle acting).elim, fun _ => congrFun
            ((application setup timeouts leaks).environmentStep_recall execution next' command
              supported)
            who⟩
  | some actor =>
      simp only [ReactiveApplication.actor, Option.bind_some] at member
      rw [PMF.mem_support_bind_iff] at member
      obtain ⟨action, _, reached⟩ := member
      refine ⟨_, (PMF.mem_support_pure_iff _ _).mp reached, ?_, ?_⟩
      · intro acting
        cases Option.some.inj acting
        simp only [↓reduceIte, Option.getD_some, ReactiveApplication.Execution.respond]
        rcases action with ⟨_ | _⟩ <;> exact ⟨_, rfl⟩
      · intro idle
        have different : who ≠ actor := fun same => idle (by rw [same])
        simp only [↓reduceIte, Option.getD_some]
        exact (application setup timeouts leaks).respond_recall_other execution actor who
          different _

/-- **Site consistency is kept by every control step.** -/
theorem siteConsistent_step {horizon : Nat} {scheduler : (application setup timeouts
  leaks).Scheduler}
    (players : Player → (application setup timeouts leaks).Policy) (who : Player)
    (info : (application setup timeouts leaks).Info) {state : (application setup timeouts
      leaks).ProtocolState}
    (consistent : SiteConsistent (timeouts := timeouts) who info state) {next : (application setup
      timeouts leaks).ProtocolState}
    (member : next ∈ ((application setup timeouts leaks).controlStep
      (initialDistribution setup) horizon
      scheduler
      players state).support) :
    SiteConsistent (timeouts := timeouts) who info next := by
  cases state with
  | none => exact consistent.elim
  | some control =>
      obtain ⟨control', rfl, acted, idle⟩ := controlStep_recall (timeouts := timeouts) players
        control member who
      right
      rcases consistent with ⟨isSome, atSite⟩ | ⟨entry, rest, longer⟩
      · have acting : control.actor = some who := by
          by_contra notActing
          simp only [ReactiveApplication.observe, notActing, ↓reduceIte] at atSite
          rw [← atSite] at isSome
          cases isSome
        obtain ⟨added, appended⟩ := acted acting
        simp only [ReactiveApplication.observe, acting, ↓reduceIte] at atSite
        rw [← atSite]
        exact ⟨added, [], appended⟩
      · by_cases acting : control.actor = some who
        · obtain ⟨added, appended⟩ := acted acting
          exact ⟨entry, rest ++ [added], by rw [appended, longer]; simp⟩
        · exact ⟨entry, rest, by rw [idle acting, longer]⟩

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
