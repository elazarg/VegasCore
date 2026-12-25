module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Basic
public import GameTheory.Protocol.FiniteHorizon

@[expose] public section

/-! # Values in a delivered game factor

Suppose the players of a delivered game send what they have at their first
opportunity, choose their other ways by lotteries that depend on their keys, and
carry the choices of a program profile. Then a player's value at a regular history
is `e + γ (V - e)`: `e` is its payoff after a failure, `V` its value in the program,
and `γ` the probability that its delivery arrives, which depends on the record only
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_arrival`). A way to act
is worth the same expression with the value of the choice it carries
(`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_worth`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

/-- What a place is worth to a player, given the arrival probabilities. -/
def worth (D : Delivery M N) (floor : ℝ) (arrival : D.Record → ℝ) (value : T.History → ℝ) :
    Option (T.History × D.Record) → ℝ
  | none => floor
  | some (x, d) => floor + arrival d * (value x - floor)

/-- A passage out of a record leads to records with one arrival probability. -/
theorem exists_common_arrival [DecidableEq ι] [E.FiniteMovers] (laws : D.Laws)
    {arrival : D.Record → ℝ} (between : ∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1)
    (onTime : ∀ d, D.late d = none → arrival d = 1) (d : D.Record) (p : Passage T D.Record) :
    ∃ common : ℝ, 0 ≤ common ∧ common ≤ 1 ∧ (p = .fails → common = 0) ∧
      ∀ x y r, D.Possible x d p → p.Leads x y r → arrival r = common := by
  by_cases some' : ∃ x y r, D.Possible x d p ∧ p.Leads x y r
  · obtain ⟨x, y, r, possible, leads⟩ := some'
    refine ⟨arrival r, (between r).1, (between r).2, fun same => (same ▸ leads).elim,
      fun x' y' r' possible' leads' => ?_⟩
    rcases laws.steady possible' possible leads' leads with rfl | ⟨first, second⟩
    · rfl
    · rw [onTime _ first, onTime _ second]
  · exact ⟨0, le_rfl, zero_le_one, fun _ => rfl, fun x y r possible leads =>
      (some' ⟨x, y, r, possible, leads⟩).elim⟩

/-- The expected worth after a passage with one arrival probability. -/
theorem expect_arrive [Finite T.History] {floor : ℝ} {arrival : D.Record → ℝ}
    {value : T.History → ℝ} {x : T.History} {law : PMF T.History} {p : Passage T D.Record}
    {common : ℝ} (extends' : ∀ next, p = .moves next →
      ∀ y ∈ law.support, y ≠ T.initHistory ∧ y.prior = x)
    (failure : p = .fails → common = 0)
    (constant : ∀ y r, p.Leads x y r → arrival r = common) :
    expect (p.arrive x law) (D.worth floor arrival value) =
      floor + common * (p.pick (value x) (expect law value) - floor) := by
  cases p with
  | fails =>
      rw [failure rfl, zero_mul, add_zero]
      exact expect_pure _ _
  | stays next =>
      refine (expect_pure _ _).trans ?_
      change floor + arrival (next x) * (value x - floor) = _
      rw [constant x (next x) ⟨rfl, rfl⟩]
      rfl
  | moves next =>
      refine (expect_map _ _ _).trans ?_
      calc _ = expect law fun y => common * value y + (floor - common * floor) :=
            expect_congr_on_support fun y member => by
              change floor + arrival (next y) * (value y - floor) = _
              have later := extends' next rfl y member
              rw [constant y (next y) ⟨later.1, later.2, rfl⟩]
              ring
        _ = _ := by
              rw [expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_constant _ _),
                expect_const_mul, expect_constant, Passage.pick]
              ring

variable [DecidableEq ι] [E.FiniteMovers] [Finite E.History]

omit [DecidableEq ι] in
/-- Nothing changes the payoff of a lost player. -/
theorem Lost.value {payoff : E.History → ℝ} {floor : ℝ} {h : E.History}
    (lost : Lost payoff floor h) (ends : E.WellFoundedHistories)
    (profile : (i : ι) → N.BehavioralPolicy i) :
    expect (N.runBehavioralTerminalFrom ends profile h) payoff = floor := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  refine (expect_congr_on_support fun later member => ?_).trans (expect_constant _ _)
  refine lost bound later ?_ (N.runBehavioralTerminalFrom_support_terminal ends profile h _ member)
  rw [N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded] at member
  exact N.runBehavioralFrom_reachesWithin profile bound h later member

variable [T.FiniteMovers] [Finite T.History]
  {source : ι → T.History → ℝ} {target : ι → E.History → ℝ} {floor : ι → ℝ}

/-- A player's value in the program from a history on. -/
def programValue (M : InformationModel T) (ends : T.WellFoundedHistories)
    (program : (i : ι) → M.BehavioralPolicy i) (payoff : T.History → ℝ) (x : T.History) : ℝ :=
  expect (M.runBehavioralTerminalFrom ends program x) payoff

omit [DecidableEq ι] [T.FiniteMovers] [Finite T.History] in
/-- Expectations after one step of the delivered game, read through the place. -/
theorem expect_of_step (stakes : D.Stakes source target floor) (ends : E.WellFoundedHistories)
    (profile : (i : ι) → N.BehavioralPolicy i) {i : ι} {h : E.History} {x : T.History}
    {d : D.Record} (placed : D.place h = some (x, d))
    {arrival : D.Record → ℝ} {value : T.History → ℝ} {step : PMF E.History}
    {passages : PMF (Passage T D.Record)} {law : PMF T.History}
    (moved : step.map D.place = passages.bind fun p => p.arrive x law)
    (extends' : ∀ later ∈ step.support, later ≠ E.initHistory ∧ later.prior = h)
    (pays : Passage.fails ∈ passages.support → D.turn d = none ∧ D.late d = some i)
    (known : ∀ later ∈ step.support, ∀ y r, D.place later = some (y, r) →
      expect (N.runBehavioralTerminalFrom ends profile later) (target i) =
        floor i + arrival r * (value y - floor i)) :
    expect (step.bind (N.runBehavioralTerminalFrom ends profile)) (target i) =
      expect passages fun p => expect (p.arrive x law) (D.worth (floor i) arrival value) := by
  have integrable : PayoffIntegrable (passages.bind fun p => p.arrive x law)
      (D.worth (floor i) arrival value) :=
    payoffIntegrable_congr_law moved
      ((payoffIntegrable_map_iff _ _ _).mpr (payoffIntegrable_of_finite _ _))
  rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _),
    ← expect_bind_tower _ _ _ integrable, ← moved, expect_map]
  refine expect_congr_on_support fun later member => ?_
  change _ = D.worth (floor i) arrival value (D.place later)
  cases found : D.place later with
  | some place => exact known later member place.1 place.2 found
  | none =>
      have reached : (none : Option (T.History × D.Record)) ∈ (step.map D.place).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, found⟩
      rw [moved, PMF.mem_support_bind_iff] at reached
      obtain ⟨p, possible, arrived⟩ := reached
      refine Lost.value (stakes.forfeits placed (extends' later member).1 (extends' later member).2
        found (Or.inr (pays ?_))) ends profile
      cases p with
      | fails => exact possible
      | stays next => simp [Passage.arrive] at arrived
      | moves next => simp [Passage.arrive] at arrived

omit [Finite E.History] [T.FiniteMovers] [Finite T.History] in
/-- With prompt lotteries, whatever is on time stays on time. -/
theorem Laws.stays_on_time (laws : D.Laws) {lottery : D.Key → PMF D.Way}
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way)
    {h : E.History} {x y : T.History} {d r : D.Record} (placed : D.place h = some (x, d))
    (running : ¬ E.terminal h.state) (punctual : D.late d = none) {p : Passage T D.Record}
    (member : p ∈ (D.moves lottery d).support) (leads : p.Leads x y r) : D.late r = none := by
  have possible := possible_of_mem placed running member
  by_contra late
  obtain ⟨j, late⟩ := Option.ne_none_iff_exists'.mp late
  rcases laws.punctual possible leads late with late | turn
  · rw [punctual] at late
    cases late
  · cases first : D.prompt (D.keyOf d) with
    | none =>
        have := laws.overdue ⟨placed, turn⟩ first
        rw [punctual] at this
        cases this
    | some way =>
        rw [moves_of_turn turn, prompt _ _ first, PMF.pure_map, PMF.mem_support_pure_iff] at member
        subst member
        rw [(laws.arrives possible (by simp [turn]) first).2 leads] at late
        cases late

omit [Finite E.History] [T.FiniteMovers] [Finite T.History] in
/-- What is late stays late for the same player, or arrives. -/
theorem Laws.stays_late (laws : D.Laws) {i : ι} {x y : T.History} {d r : D.Record}
    {p : Passage T D.Record} (possible : D.Possible x d p) (leads : p.Leads x y r)
    (mine : D.late d = some i ∨ D.turn d = some i) : D.late r = none ∨ D.late r = some i := by
  cases late : D.late r with
  | none => exact Or.inl rfl
  | some j =>
      refine Or.inr (congrArg some ?_)
      rcases laws.punctual possible leads late with before | before <;> rcases mine with own | own
      · exact Option.some.inj (before.symm.trans own)
      · exact laws.waits before own
      · exact (laws.waits own before).symm
      · exact Option.some.inj (before.symm.trans own)

/-- **The value at a regular history factors.** The arrival probability depends on
the record only, and is one if nothing is late. -/
theorem Laws.exists_arrival (laws : D.Laws) (stakes : D.Stakes source target floor)
    (ends : E.WellFoundedHistories) (ends' : T.WellFoundedHistories)
    {profile : (i : ι) → N.BehavioralPolicy i} {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF D.Way} (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way) :
    ∃ arrival : D.Record → ℝ, (∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1) ∧
      (∀ d, D.late d = none → arrival d = 1) ∧
      ∀ i h x d, D.place h = some (x, d) → (D.late d = none ∨ D.late d = some i) →
        expect (N.runBehavioralTerminalFrom ends profile h) (target i) =
          floor i + arrival d * (programValue M ends' program (source i) x - floor i) := by
  classical
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  suffices claim : ∀ n, ∃ arrival : D.Record → ℝ, (∀ d, 0 ≤ arrival d ∧ arrival d ≤ 1) ∧
      (∀ d, D.late d = none → arrival d = 1) ∧
      ∀ i h x d, bound ≤ h.trace.length + n → D.place h = some (x, d) →
        (D.late d = none ∨ D.late d = some i) →
        expect (N.runBehavioralTerminalFrom ends profile h) (target i) =
          floor i + arrival d * (programValue M ends' program (source i) x - floor i) by
    obtain ⟨arrival, between, onTime, values⟩ := claim bound
    exact ⟨arrival, between, onTime, fun i h x d => values i h x d (Nat.le_add_left _ _)⟩
  have finished {i : ι} {h : E.History} {x : T.History} {d : D.Record}
      (placed : D.place h = some (x, d)) (terminal : E.terminal h.state) :
      expect (N.runBehavioralTerminalFrom ends profile h) (target i) =
        floor i + 1 * (programValue M ends' program (source i) x - floor i) := by
    have here : N.runBehavioralTerminalFrom ends profile h = PMF.pure h :=
      E.randomizedBackwardLaw_of_terminal terminal
    have there : M.runBehavioralTerminalFrom ends' program x = PMF.pure x :=
      T.randomizedBackwardLaw_of_terminal (laws.finished placed terminal).1
    rw [here, expect_pure, programValue, there, expect_pure, stakes.pays placed terminal]
    ring
  intro n
  induction n with
  | zero =>
      refine ⟨fun _ => 1, fun _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => rfl,
        fun i h x d long placed _ => finished placed (bounded _ h.trace long)⟩
  | succ n ih =>
      obtain ⟨arrival, between, onTime, values⟩ := ih
      choose common nonnegative le_one failure constant using
        exists_common_arrival laws between onTime
      have integrable (d : D.Record) : PayoffIntegrable (D.moves lottery d) (common d) :=
        payoffIntegrable_of_bounded _ _ (C := 1) fun p =>
          abs_le.mpr ⟨by linarith [nonnegative d p], le_one d p⟩
      refine ⟨fun d => if D.late d = none then 1 else expect (D.moves lottery d) (common d),
        fun d => ?_, fun d punctual => ite_eq_left punctual, ?_⟩
      · dsimp only
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · refine ⟨?_, expect_le_const _ _ (integrable d) 1 fun p _ => le_one d p⟩
          exact expect_nonneg _ _ fun p _ => nonnegative d p
      · intro i h x d long placed late
        by_cases terminal : E.terminal h.state
        · dsimp only
          rw [finished placed terminal, ite_eq_left (laws.finished placed terminal).2]
        have running := terminal
        let V := programValue M ends' program (source i)
        have step := laws.step plays placed running
        have total : expect (N.runBehavioralTerminalFrom ends profile h) (target i) =
            expect (D.moves lottery d) fun p =>
              expect (p.arrive x (M.runBehavioralFrom program 1 x))
                (D.worth (floor i) arrival V) := by
          rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends profile 1 h]
          refine expect_of_step stakes ends profile placed step
            (fun later member => N.prior_of_mem_runBehavioralFrom_one profile running member)
            (fun member => ?_) fun later member y r found => ?_
          · obtain ⟨idle, j, late'⟩ := laws.fails (possible_of_mem placed running member)
            refine ⟨idle, late.resolve_left ?_⟩
            rw [late']
            exact Option.some_ne_none j
          · obtain ⟨later', prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile running member
            refine values i later y r ?_ found ?_
            · have lengths := History.trace_length_of_prior later' prior
              omega
            · have reached :
                  some (y, r) ∈ ((N.runBehavioralFrom profile 1 h).map D.place).support :=
                (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, found⟩
              rw [step, PMF.mem_support_bind_iff] at reached
              obtain ⟨p, member', arrived⟩ := reached
              have possible := possible_of_mem placed running member'
              have leads := Passage.leads_of_mem_arrive (fun next same y reached =>
                M.prior_of_mem_runBehavioralFrom_one program (laws.going (same ▸ possible)) reached)
                arrived
              rcases late with punctual | late
              · exact Or.inl (laws.stays_on_time prompt placed running punctual member' leads)
              · exact laws.stays_late possible leads (Or.inl late)
        have each (p : Passage T D.Record) (member : p ∈ (D.moves lottery d).support) :
            expect (p.arrive x (M.runBehavioralFrom program 1 x)) (D.worth (floor i) arrival V) =
              floor i + common d p * (V x - floor i) := by
          have possible := possible_of_mem placed running member
          rw [expect_arrive (common := common d p) (fun next same y reached =>
            M.prior_of_mem_runBehavioralFrom_one program (laws.going (same ▸ possible)) reached)
            (failure d p) fun y r leads => constant d p x y r possible leads]
          cases p with
          | fails => rfl
          | stays next => rfl
          | moves next =>
              have average : expect (M.runBehavioralFrom program 1 x) V = V x := by
                change _ = expect (M.runBehavioralTerminalFrom ends' program x) (source i)
                rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom ends' program 1 x,
                  expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
                rfl
              rw [average, Passage.pick]
        rw [total, expect_congr_on_support each]
        by_cases punctual : D.late d = none
        · dsimp only
          rw [ite_eq_left punctual, ← expect_constant (D.moves lottery d)
            (floor i + 1 * (V x - floor i))]
          refine expect_congr_on_support fun p member => ?_
          have possible := possible_of_mem placed running member
          have arrived (y : T.History) (r : D.Record) (leads : p.Leads x y r) :
              common d p = 1 := by
            rw [← constant d p x y r possible leads]
            exact onTime r (laws.stays_on_time prompt placed running punctual member leads)
          cases p with
          | fails =>
              obtain ⟨_, j, late'⟩ := laws.fails possible
              rw [punctual] at late'
              cases late'
          | stays next => rw [← arrived x (next x) ⟨rfl, rfl⟩]
          | moves next =>
              obtain ⟨y, reached⟩ := (M.runBehavioralFrom program 1 x).support_nonempty
              have later := M.prior_of_mem_runBehavioralFrom_one program (laws.going possible)
                reached
              rw [← arrived y (next y) ⟨later.1, later.2, rfl⟩]
        · dsimp only
          rw [ite_eq_right punctual]
          calc _ = expect (D.moves lottery d) fun p => floor i + (V x - floor i) * common d p :=
                expect_congr_on_support fun p _ => by ring
            _ = _ := by
                rw [expect_add (payoffIntegrable_constant _ _)
                  (payoffIntegrable_const_mul (integrable d)), expect_const_mul, expect_constant,
                  mul_comm]

/-- **What an action is worth.** If play goes on as in
`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_arrival`, then a way to act
that carries a choice is worth `e + γ (V - e)`, with `V` the program's value after the
choice if the way sends it, and the current value if it waits. The probability `γ`
depends on the record and the way only, and is one at a first opportunity. Any other
choice is worth `e`. -/
theorem Laws.exists_worth (laws : D.Laws) (stakes : D.Stakes source target floor)
    (ends : E.WellFoundedHistories) (ends' : T.WellFoundedHistories)
    {profile : (i : ι) → N.BehavioralPolicy i} {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF D.Way} (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure way) :
    ∃ worth : D.Record → D.Way → ℝ,
      (∀ d way, 0 ≤ worth d way ∧ worth d way ≤ 1) ∧
      (∀ i h x d way, D.Acting i h x d → D.prompt (D.keyOf d) = some way → worth d way = 1) ∧
      (∀ i h x d, D.Acting i h x d → ∀ way choice,
        expect ((h.follow (E.singletonJoint i (D.play i (N.infoOf i h.trace) way choice).1)).bind
            (N.runBehavioralTerminalFrom ends profile)) (target i) =
          floor i + worth d way * ((D.act d way).pick (programValue M ends' program (source i) x)
            (expect (x.follow (T.singletonJoint i choice.1))
              (programValue M ends' program (source i))) - floor i)) ∧
      ∀ i h x d, D.Acting i h x d → ∀ choice, D.Stray i (N.infoOf i h.trace) choice →
          expect ((h.follow (E.singletonJoint i choice.1)).bind
            (N.runBehavioralTerminalFrom ends profile)) (target i) = floor i := by
  classical
  obtain ⟨arrival, between, onTime, values⟩ :=
    laws.exists_arrival stakes ends ends' plays prompt
  choose common nonnegative le_one failure constant using exists_common_arrival laws between onTime
  have legal {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (choice : N.Choice i (N.infoOf i h.trace)) :
      E.Legal h.state (E.singletonJoint i choice.1) :=
    N.legal_singletonJoint (laws.acting acts).1
      (fun _ other => laws.alone' other (laws.acting acts).2.1) choice
  have legal' {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (choice : M.Choice i (D.view i (N.infoOf i h.trace))) :
      T.Legal x.state (T.singletonJoint i choice.1) := by
    have moved : ∀ (info : M.InfoState i) (same : info = M.infoOf i x.trace)
        (choice : M.Choice i info), T.Legal x.state (T.singletonJoint i choice.1) := by
      rintro _ rfl choice
      exact M.legal_singletonJoint (laws.acting acts).2.2.1
        (fun _ other => laws.alone other (laws.acting acts).2.2.2) choice
    exact moved _ (laws.view_eq acts) choice
  have possible {i : ι} {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d)
      (way : D.Way) : D.Possible x d (D.act d way) :=
    ⟨⟨h, acts.1, (laws.acting acts).1⟩, Or.inr ⟨i, way, acts.2, rfl⟩⟩
  refine ⟨fun d way => if D.prompt (D.keyOf d) = some way then 1 else common d (D.act d way),
    fun d way => ?_, fun i h x d way _ first => ite_eq_left first, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨nonnegative _ _, le_one _ _⟩
  · intro i h x d acts way choice
    have onward : ∀ next, D.act d way = .moves next →
        ∀ y ∈ (x.follow (T.singletonJoint i choice.1)).support,
          y ≠ T.initHistory ∧ y.prior = x :=
      fun _ _ y member => History.prior_of_mem_follow (legal' acts choice) member
    have moved := laws.plays acts way choice
    rw [expect_of_step (arrival := arrival) (value := programValue M ends' program (source i))
      (passages := PMF.pure (D.act d way)) stakes ends profile acts.1
      (moved.trans (PMF.pure_bind _ _).symm)
      (fun later member => History.prior_of_mem_follow (legal acts _) member)
      (fun member => ?_) fun later member y r found => ?_, expect_pure]
    · have constant' (y : T.History) (r : D.Record) (leads : (D.act d way).Leads x y r) :
          arrival r = if D.prompt (D.keyOf d) = some way then 1 else common d (D.act d way) := by
        split_ifs with first
        · exact onTime r ((laws.arrives (possible acts way) (by simp [acts.2]) first).2 leads)
        · exact constant d _ x y r (possible acts way) leads
      refine expect_arrive onward (fun same => ?_) constant'
      have := (laws.fails (same ▸ possible acts way)).1
      rw [acts.2] at this
      cases this
    · rw [PMF.mem_support_pure_iff] at member
      have := (laws.fails (member ▸ possible acts way)).1
      rw [acts.2] at this
      cases this
    · have reached : some (y, r) ∈ ((D.act d way).arrive x
          (x.follow (T.singletonJoint i choice.1))).support := by
        rw [← moved]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, found⟩
      exact values i later y r found (laws.stays_late (possible acts way)
        (Passage.leads_of_mem_arrive onward reached) (Or.inr acts.2))
  · intro i h x d acts choice stray
    rw [expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
    refine (expect_congr_on_support fun later member => ?_).trans (expect_constant _ _)
    have later' := History.prior_of_mem_follow (legal acts choice) member
    exact Lost.value (stakes.forfeits acts.1 later'.1 later'.2
      (laws.strays acts choice stray later member) (Or.inl acts.2)) ends profile

end GameTheory.Protocol.InformationModel.Delivery
