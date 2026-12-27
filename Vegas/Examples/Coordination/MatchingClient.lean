module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.BindingReceipt
public import Vegas.Examples.OddsEvens.Security

@[expose] public section

/-! # A receiver who can complete the certified venue against every sender continuation -/

noncomputable section
namespace Vegas.Examples.CoordinationService
open SourceProgram EventGraphRuntime Interaction GameTheory.Math.Probability
  OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks

def fixedVenueClients (bit : Bool) : Player → app.Policy :=
  serviceClientPolicy setup setup.informationDependencies (rt).duration leaks (fun _ => 2)
    horizon firstTurnTiming (normalizeDisclosureProfile program
      (sourceBitProfile (PMF.pure bit) (PMF.pure bit)))

theorem fixedVenue_admissible (bit who : Bool) :
    (raw).Admissible initial horizon scheduler who (fixedVenueClients bit who) := by
  have covered : bounds.CoversBindingValues := by
    intro e
    have all := outputValues e
    cases layout : compiled.outputLayout e <;> first | trivial | simpa only [layout] using all
  exact rawMenu_admits_client_of_bindingCount (timeouts := (rt)) (leaks := leaks)
    (bound := fun _ => 2) covered (candidateValues_initial (setup := setup) inputValues)
    candidateCapacity firstTurnTiming _ who

/-- From initialization either player can secure its selected publication and
avoid disqualification against any opponent, including early certified traffic. -/
theorem fixedVenue_publication (bit who : Bool) (p : Player → app.Policy)
    (honest : p who = fixedVenueClients bit who) (e : app.Execution)
    (member : e ∈ (app.roundsFrom initial scheduler p horizon).support) :
    ∃ t, sourceReadout setup rt leaks (app.finished e) = some t ∧ who ∉ t.disqualified ∧
      (if who then t.state.get .here else t.state.get (.there .here)) = .success bit := by
  let orig := sourceBitProfile (PMF.pure bit) (PMF.pure bit)
  have same : Function.update (fixedVenueClients bit) (!who) (p (!who)) = p := by
    funext i
    by_cases eq : i = !who
    · subst i
      rw [Function.update_self]
    · have : i = who := by cases i <;> cases who <;> simp_all
      subst i
      rw [Function.update_of_ne eq, honest]
  let good := fun (state : Vegas.State simpleExpr program.terminalCtx)
      (disqualifications : Disqualifications Bool) =>
    who ∉ disqualifications.disqualified ∧
      (if who then state.get .here else state.get (.there .here)) = .success bit
  have closed (policy : BehavioralPolicy (!who) program) (s : Config Player simpleExpr
      program.terminalCtx) (src : s ∈ (setup.run (Function.update orig (!who) policy)).support) :
      good s.state s.disqualifications :=
    fixed_bit_publication bit who _ (Function.update_of_ne (by cases who <;> decide) _ _) s src
  obtain ⟨policy, law⟩ := asyncClientDeviation_readout_distribution setup leaks contract
    OddsEvensRaw.specification.timely horizon orig (!who) (p (!who))
  let run := fun q => app.roundsFrom initial scheduler q horizon
  let read := fun x : app.Execution => sourceReadout setup rt leaks (app.finished x)
  let source := setup.run (Function.update orig (!who) policy)
  change (run (Function.update (fixedVenueClients bit) (!who) (p (!who)))).map
    (fun x => (read x).map (fun t => (t.state, t.disqualifications))) = source.map _ at law
  rw [same] at law
  exact sourceReadout_support_of_map (run p) source read law good (closed policy) e member

/-- Whether Alice successfully published in the terminal typed readout. -/
def senderOpened (e : app.Execution) : Bool :=
  (sourceReadout setup rt leaks (app.finished e)).any fun s =>
    (s.state.get (.there .here) : PublicationResult Bool).isSuccess

/-- After a certified opera binding, a fixed receiver opening earns twenty
if Alice fails. When she succeeds the receiver earns four for matching and one
for a mismatch. Both fixed openings are feasible against every physical sender. -/
theorem receiver_settlement (bit : Bool) (p : Player → app.Policy)
    (honest : p odd = fixedVenueClients bit odd) (e : app.Execution)
    (member : e ∈ (app.roundsFrom initial scheduler (discloseAtFirst true p) horizon).support) :
    base (app.finished e) odd =
      20 - (if bit then 16 else 19) * (if senderOpened e then 1 else 0) := by
  have follows : discloseAtFirst true p odd = fixedVenueClients bit odd := by
    funext past view
    change (if odd = even ∧ past = [] then _ else p odd past view) = _
    rw [ite_eq_right (fun h => (by decide : odd ≠ even) h.1), honest]
  obtain ⟨s, read, active, bob⟩ := fixedVenue_publication bit odd _ follows e member
  have settle := disqualificationBase_eq_readout_of_readout setup rt (fun _ => ()) utility
    (fun _ => 0) leaks (app.finished e) s read odd
  rw [read, disqualificationReadoutUtility, Option.elim_some,
    disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ()) utility (fun _ => 0)
      active]
    at settle
  change s.state.get .here = .success bit at bob
  change base (app.finished e) odd =
    publicationCash (s.state.get (.there .here)) (s.state.get .here) odd at settle
  rw [bob] at settle
  cases alice : s.state.get (.there .here) with
  | failure =>
    rw [alice] at settle
    simpa [senderOpened, read, alice, publicationCash, PublicationResult.isSuccess, odd]
      using settle
  | success other =>
    have output : e.application.config.outputs (OddsEvensLedgerClient.eventId 2) =
        some (.success other) := by
      change serviceSourceReadout _ _ _ _ (some _) = _ at read
      rw [serviceSourceReadout_eq_decode, decodeConfig?] at read
      obtain ⟨cells, decoded, rfl⟩ := Option.map_eq_some_iff.mp read
      have cell := decodeState?_agrees (terminalRefs program) e.application.config.store _
        decoded (.there .here)
      exact cell.trans (congrArg some alice)
    obtain rfl := disclosed_publication true p e member other output
    rw [alice] at settle
    cases bit <;> norm_num [senderOpened, read, alice, publicationCash, CoordinationDisclosure.cash,
      PublicationResult.isSuccess, odd] at settle ⊢ <;> exact settle

/-- The exact receiver value permits the probability that Alice opens to
depend on which venue the receiver plays. -/
theorem receiver_value (bit : Bool) (p : Player → app.Policy)
    (honest : p odd = fixedVenueClients bit odd) :
    let law := app.roundsFrom initial scheduler (discloseAtFirst true p) horizon
    expect law (fun e => base (app.finished e) odd) =
      20 - (if bit then 16 else 19) * (law.toOuterMeasure {e | senderOpened e}).toReal := by
  intro law
  classical
  let f := fun e : app.Execution => if senderOpened e then (1 : ℝ) else 0
  have integrable : PayoffIntegrable law f := by
    apply payoffIntegrable_of_bounded (C := 1)
    intro e
    dsimp only [f]
    split <;> norm_num
  have mass : expect law f = (law.toOuterMeasure {e | senderOpened e}).toReal := by
    rw [← expect_indicator]
    apply expect_congr_on_support
    intro e _
    by_cases opened : senderOpened e = true <;> simp [f, opened]
  calc
    _ = expect law (fun e => 20 - (if bit then 16 else 19) * f e) := by
      apply expect_congr_on_support
      exact receiver_settlement bit p honest
    _ = _ := by
      rw [expect_sub (payoffIntegrable_constant ..) (payoffIntegrable_const_mul integrable),
        expect_constant, expect_const_mul, mass]

/-- Compare the two feasible responses to the same sender continuation. A
mismatch can tie or improve on matching only if Alice opens sufficiently less
often against the mismatching receiver. -/
theorem receiver_prefers_matching (alice : app.Policy) :
    let p := fun bit => Function.update (fixedVenueClients bit) even alice
    let run := fun bit => app.roundsFrom initial scheduler (discloseAtFirst true (p bit)) horizon
    let chance := fun bit => ((run bit).toOuterMeasure {e | senderOpened e}).toReal
    expect (run false) (fun e => base (app.finished e) odd) <
      expect (run true) (fun e => base (app.finished e) odd) ↔
        16 * chance true < 19 * chance false := by
  intro p run chance
  have value (bit : Bool) : expect (run bit) (fun e => base (app.finished e) odd) =
      20 - (if bit then 16 else 19) * chance bit :=
    receiver_value bit (p bit) (Function.update_of_ne (by decide : odd ≠ even) ..)
  rw [value, value]
  simp only [Bool.false_eq_true, ↓reduceIte]
  constructor <;> intro h <;> linarith

end Vegas.Examples.CoordinationService
