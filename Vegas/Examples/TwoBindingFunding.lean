module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.Service
public import Vegas.Examples.OddsEvens.SilentDefault

@[expose] public section

/-! # Exact uniform funding for the two-binding ledger -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "wire" => OddsEvensService.scheduler
local notation "one" => OddsEvens.bounds.onePacketMenu rt leaks
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks

private def openAlone (who : Bool) : BehavioralProfile program := fun _ =>
  ⟨fun _ _ _ => PMF.pure (some (.success false)),
    ⟨fun _ _ _ => PMF.pure (some (.success false)),
      ⟨fun _ _ _ => PMF.pure (!who), ⟨fun _ _ _ => PMF.pure who, PUnit.unit⟩⟩⟩⟩

private def aloneConfig (who : Bool) : Config Player simpleExpr program.terminalCtx :=
  revealSuccessor 3 (.there .here) (revealSuccessor 2 (.there .here)
    (commitSuccessor 1 (acceptGuard odd 1) (secondConfig false) (some (.success false)))
    (!who)) who

private theorem alone_run (who : Bool) :
    setup.run (normalizeDisclosureProfile program (openAlone who)) =
      PMF.pure (aloneConfig who) := by
  let p := normalizeDisclosureProfile program (openAlone who)
  change (PMF.pure (Env.empty (CellVal simpleExpr))).bind
    (fun initial => SourceProgram.run program p initial) = _
  rw [PMF.pure_bind]
  change runFrom program p firstConfig = _
  unfold program
  rw [runFrom_commit, dite_eq_right (show even ∉ firstConfig.disqualified by decide)]
  change (PMF.pure (some (PublicationResult.success false))).bind _ = _
  rw [PMF.pure_bind]
  change runFrom _ (afterCommit p) (secondConfig false) = _
  rw [runFrom_commit, dite_eq_right (by change odd ∉ (∅ : Finset Player); decide)]
  change (PMF.pure (some (PublicationResult.success false))).bind _ = _
  rw [PMF.pure_bind]
  rw [runFrom_reveal, dite_eq_right (by change even ∉ (∅ : Finset Player); decide)]
  change ((PMF.pure (!who)).map _).bind _ = _
  rw [PMF.pure_map, PMF.pure_bind, runFrom_reveal]
  cases who <;>
    rw [dite_eq_right (by decide)] <;>
    change ((PMF.pure _).map _).bind _ = _
  all_goals rw [PMF.pure_map, PMF.pure_bind]; rfl

private theorem terminal_run (m : app.ResponseMenu) (players : Player → app.Policy)
    (admitted : ∀ who, m.Admissible initial horizon wire who (players who))
    (e : app.Execution) (seen : e ∈ (app.roundsFrom initial wire players horizon).support) :
    ∃ h : (m.protocol initial horizon wire).TerminalHistory, h.1.state = app.finished e := by
  have traceAt (n : Nat) (hn : n ≤ horizon)
      (mem : e ∈ (app.roundsFrom initial wire players n).support) :=
    m.trace_roundsFrom_of_admissible initial horizon wire players admitted n hn e mem
  obtain ⟨trace⟩ := traceAt horizon le_rfl seen
  rw [Nat.sub_self] at trace
  exact ⟨⟨⟨_, trace⟩, rfl, rfl⟩, rfl⟩

/-- A terminal raw history realizes either player as the sole successful publisher. -/
private theorem raw_sole_publisher (who : Bool) :
    ∃ h : ((raw).protocol initial horizon wire).TerminalHistory,
      sourceReadout setup rt leaks h.1.state = some (aloneConfig who) := by
  let p := openAlone who
  let clients := serviceClientPolicy setup setup.informationDependencies (rt).duration leaks
    (fun _ => 2) horizon firstTurnTiming (normalizeDisclosureProfile program p)
  have admissible (i) : (raw).Admissible initial horizon wire i (clients i) := by
    have covered : OddsEvens.bounds.CoversBindingValues := by
      intro event
      have values := outputValues event
      cases layout : compiled.outputLayout event <;>
        first | trivial | simpa only [layout] using values
    exact rawMenu_admits_client_of_bindingCount (timeouts := (rt)) (leaks := leaks)
      (bound := fun _ => 2) covered (candidateValues_initial (setup := setup) inputValues)
      candidateCapacity firstTurnTiming _ i
  have graph := sourceReadout_distribution_of_config_distribution setup rt leaks _
    (sourceServiceClientPolicy_canonicalGraph_config_distribution_eq (turns := horizon)
      rt leaks wire (fun _ => 3) (fun _ => 2) p contract specification.timely)
  have decoded := congrArg (PMF.map some) (canonical_setup_distribution setup
    (normalizeDisclosureProfile program p))
  rw [PMF.map_comp] at decoded
  have joined := graph.trans decoded
  change (app.roundsFrom initial wire clients horizon).map
    (fun e => sourceReadout setup rt leaks (app.finished e)) =
    (setup.run (normalizeDisclosureProfile program (openAlone who))).map some at joined
  rw [alone_run, PMF.pure_map] at joined
  obtain ⟨e, reached⟩ := (app.roundsFrom initial wire clients horizon).support_nonempty
  have read : sourceReadout setup rt leaks (app.finished e) ∈
    ((app.roundsFrom initial wire clients horizon).map (fun x =>
      sourceReadout setup rt leaks (app.finished x))).support :=
      (PMF.mem_support_map_iff ..).mpr ⟨e, reached, rfl⟩
  rw [joined, PMF.mem_support_pure_iff] at read
  obtain ⟨h, state⟩ := terminal_run (raw) clients admissible e reached
  exact ⟨h, state ▸ read⟩

private theorem survivor_high (u : Unit × PublicOutcome program → Bool → ℝ) (who : Bool) :
    ∃ h : ((raw).protocol initial horizon wire).TerminalHistory,
      disqualificationBase setup rt (fun _ => ()) u (fun _ => 0) leaks h.1.state who =
        u (setup.parameterOutcome (fun _ => ()) (aloneConfig who)) who := by
  obtain ⟨high, read⟩ := raw_sole_publisher who
  refine ⟨high, ?_⟩
  rw [disqualificationBase_eq_readout_of_readout setup rt _ u _ leaks _ _ read who, read]
  have alive : who ∉ (aloneConfig who).disqualified := by cases who <;> decide
  exact disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ()) u (fun _ => 0) alive

private theorem silent_low (u : Unit × PublicOutcome program → Bool → ℝ) (who : Bool) :
    ∃ h : ((one).protocol initial horizon wire).TerminalHistory,
      disqualificationBase setup rt (fun _ => ()) u (fun _ => 0) leaks h.1.state who = 0 := by
  obtain ⟨e, visited⟩ := (app.roundsFrom initial wire silentPlayers horizon).support_nonempty
  have permitted (i) : (one).Admissible initial horizon wire i (silentPlayers i) := by
    intro control _ _ action chosen
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
    exact bounds.silence_onePacket rt leaks i _ _
  obtain ⟨h, state⟩ := terminal_run (one) silentPlayers permitted e visited
  refine ⟨h, ?_⟩
  rw [state]
  have disqualified := (silent_disqualifications e visited who).1
  exact disqualificationBase_of_disqualified setup rt (fun _ => ()) u (fun _ => 0) leaks _ who
    disqualified

private theorem funded_survivor (u : Unit × PublicOutcome program → Bool → ℝ)
    (spec : ClientSpec setup rt leaks bounds horizon wire (fun _ => ()) u (fun _ => 0))
    (who : Bool) :
    u (setup.parameterOutcome (fun _ => ()) (aloneConfig who)) who ≤
      spec.observationRate who * spec.deliveryRate who * spec.game.deposit who := by
  obtain ⟨low, zero⟩ := silent_low u who
  obtain ⟨high, top⟩ := survivor_high u who
  have gap := spec.funded low high who
  rwa [top, zero, sub_zero] at gap

/-- The venue game's uniform history comparison requires an expected charge of twenty.
With quarter coverage the least deposit passing this comparison is eighty. -/
theorem coordination_funding_floor (spec : ClientSpec setup rt leaks bounds horizon wire
    (fun _ => ()) CoordinationService.utility (fun _ => 0)) (who : Bool) :
    20 ≤ spec.observationRate who * spec.deliveryRate who * spec.game.deposit who := by
  have floor := funded_survivor _ spec who
  cases who <;> exact floor

/-- The full two-hundred-unit pot occurs opposite a zero compliant payoff, for either player. -/
theorem odds_evens_funding_floor (spec : ClientSpec setup rt leaks bounds horizon wire
    (fun _ => ()) sourceUtility (fun _ => 0)) (who : Bool) :
    200 ≤ spec.observationRate who * spec.deliveryRate who * spec.game.deposit who := by
  have floor := funded_survivor _ spec who
  cases who <;> exact floor

/-- Deposits attainable by the uniform certificate at one-quarter coverage for a player. -/
def quarterDeposits (u : Unit × PublicOutcome program → Bool → ℝ) (who : Bool) : Set ℝ :=
  {d | ∃ spec : ClientSpec setup rt leaks bounds horizon wire (fun _ => ()) u (fun _ => 0),
    spec.observationRate who * spec.deliveryRate who = 1 / 4 ∧ spec.game.deposit who = d}

theorem least_coordination_deposit (who : Bool) :
    IsLeast (quarterDeposits CoordinationService.utility who) 80 := by
  refine ⟨⟨CoordinationService.specification, ?_, rfl⟩, ?_⟩
  · change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
    norm_num
  · rintro d ⟨spec, covered, rfl⟩
    have gap := coordination_funding_floor spec who
    rw [covered] at gap
    linarith

theorem least_odds_evens_deposit (who : Bool) :
    IsLeast (quarterDeposits sourceUtility who) 800 := by
  refine ⟨⟨specification, ?_, rfl⟩, ?_⟩
  · change (1 / 2 : ℝ) * (1 / 2) = 1 / 4
    norm_num
  · rintro d ⟨spec, covered, rfl⟩
    have gap := odds_evens_funding_floor spec who
    rw [covered] at gap
    linarith

end Vegas.Examples.OddsEvensRaw
