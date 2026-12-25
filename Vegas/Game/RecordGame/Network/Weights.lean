module

public import Vegas.Game.RecordGame.Network.Timing

@[expose] public section

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable {G : RecordGame}

namespace Network

variable {payoff : G.Player → G.State → ℝ} {D : G.Deadlines payoff} {N : Network D}

/-! ## One chance -/

section Chance

variable {place : N.Node} {record : N.Record}

/-- What the mover expects at a chance, if the value depends on the message in flight. -/
theorem expect_lag {table : G.Table} {rate : ℝ} {positive : 0 < rate} {small : rate < 1}
    (timed : place.1.1 ∈ D.timed) (f : Option N.Message → ℝ) :
    expect (N.lag table rate positive small place record)
        (fun choice => f (flight place.1.1 place.1.2 record choice)) =
      match carried place.1.1 record with
      | some message => f (some message)
      | none => N.quota place.1.1 (opening place.1.2) rate
            (table place.1.1 record.own D.pass).toReal (clock place.1.2) *
              expect (table place.1.1 record.own)
                (fun action => f ((D.hold action).map (·, now place.1.2))) +
          (1 - N.quota place.1.1 (opening place.1.2) rate
            (table place.1.1 record.own D.pass).toReal (clock place.1.2)) * f none := by
  cases sent : carried place.1.1 record with
  | some message => simp only [lag, flight, sent, expect_pure]
  | none =>
      simp only [lag, flight, sent, timed, ite_true]
      rw [expect_mix_of_finite, expect_map, expect_pure]
      rfl

/-- What follows a choice at a chance. -/
theorem expect_move (timed : place.1.1 ∈ D.timed) (choice : Option G.Action)
    (g : N.Node × N.Record → ℝ) : expect (move place record choice) g =
      match flight place.1.1 place.1.2 record choice with
      | none => g (miss place.1.1 place.1.2 record none)
      | some message =>
          N.chance place.1.1 (opening place.1.2) message.2 (clock place.1.2) *
              expect (arrive place.1.1 place.1.2 record message) g +
            (1 - N.chance place.1.1 (opening place.1.2) message.2 (clock place.1.2)) *
              g (miss place.1.1 place.1.2 record (some message)) := by
  cases flies : flight place.1.1 place.1.2 record choice with
  | none => simp only [move, flies, expect_pure]
  | some message =>
      simp only [move, flies, timed, ite_true]
      rw [expect_mix_of_finite, expect_pure]

theorem expect_arrive {child : G.Node} {seen : Option N.Trace} {trail : N.Trail}
    (valid : N.Valid child (.done seen :: trail)) (record : N.Record) (message : N.Message)
    (offered : message.1 ∈ G.menu (G.parent child) record.own) (g : G.Record → ℝ) :
    expect (arrive (G.parent child) trail record message) (fun next : N.Node × N.Record =>
        if next.1 = (⟨(child, .done seen :: trail), valid⟩ : N.Node) then g next.2.own else 0) =
      if seen = N.trace (G.parent child) record.own message.1 then
        expect (G.move (G.parent child) record.own message.1) fun next =>
          if next.1 = child then g next.2 else 0 else 0 := by
  rw [arrive, expect_map]
  have inside (next : G.Node × G.Record)
      (reached : next ∈ (G.move (G.parent child) record.own message.1).support) :
      (spot next.1 (.done (visible (G.parent child) record.own (some message)) :: trail) =
        (⟨(child, .done seen :: trail), valid⟩ : N.Node)) ↔
      seen = N.trace (G.parent child) record.own message.1 ∧ next.1 = child := by
    obtain ⟨entered, parent⟩ := G.enters ⟨child, valid.1, rfl⟩ offered reached
    rw [spot_eq (valid_done (place := ⟨(G.parent child, trail), valid.2⟩) entered parent _),
      Subtype.ext_iff]
    simp only [visible, Option.bind_some, Prod.mk.injEq, List.cons.injEq, Step.done.injEq,
      and_true]
    exact ⟨fun same => ⟨same.2.symm, same.1⟩, fun same => ⟨same.2, same.1.symm⟩⟩
  by_cases shows : seen = N.trace (G.parent child) record.own message.1
  · rw [ite_eq_left shows]
    refine expect_congr_on_support fun next reached => ?_
    simp only [Function.comp_apply]
    exact ite_congr (propext ((inside next reached).trans (and_iff_right shows))) (fun _ => rfl)
      fun _ => rfl
  · rw [ite_eq_right shows]
    refine (expect_congr_on_support fun next reached => ?_).trans (expect_constant _ 0)
    exact ite_eq_right fun same => shows ((inside next reached).mp same).1

end Chance

/-! ## A message in flight -/

/-- Nobody has seen a message at the current turn: 1 if so, and 0 otherwise. -/
def hushed : N.Trail → ℝ
  | .wait seen :: trail => if seen = none then hushed trail else 0
  | _ => 1

/-- The probability that a message sent at an earlier chance is still pending and that
everyone has seen what they saw, if they see `shown` of it. -/
def afloat (node : G.Node) (shown : Option N.Trace) (sent : ℕ) : N.Trail → ℝ
  | .wait seen :: trail => if seen = shown then
      (1 - N.chance node (opening trail) sent (clock trail)) *
        (if sent = clock trail then hushed trail else afloat node shown sent trail) else 0
  | _ => 0

/-- The same for a message sent at an earlier chance or at the current one. -/
def launched (node : G.Node) (shown : Option N.Trace) (sent : ℕ) (trail : N.Trail) : ℝ :=
  if sent = clock trail then hushed trail else afloat node shown sent trail

section Flight

variable {node : G.Node} {shown : Option N.Trace} {sent : ℕ}

theorem hushed_mem (trail : N.Trail) : 0 ≤ hushed trail ∧ hushed trail ≤ 1 := by
  induction trail with
  | nil => exact ⟨zero_le_one, le_rfl⟩
  | cons step trail ih =>
      cases step with
      | done seen => exact ⟨zero_le_one, le_rfl⟩
      | wait seen =>
          simp only [hushed]
          split_ifs
          · exact ih
          · exact ⟨le_rfl, zero_le_one⟩

theorem afloat_wait (seen : Option N.Trace) (trail : N.Trail) :
    afloat node shown sent (.wait seen :: trail) = if seen = shown then
      (1 - N.chance node (opening trail) sent (clock trail)) * launched node shown sent trail
        else 0 := rfl

theorem afloat_mem (trail : N.Trail) :
    0 ≤ afloat node shown sent trail ∧ afloat node shown sent trail ≤ 1 := by
  induction trail with
  | nil => exact ⟨le_rfl, zero_le_one⟩
  | cons step trail ih =>
      cases step with
      | done seen => exact ⟨le_rfl, zero_le_one⟩
      | wait seen =>
          have low := N.chance_nonneg node (opening trail) sent (clock trail)
          have high := N.chance_le_one node (opening trail) sent (clock trail)
          have quiet := hushed_mem trail
          rw [afloat_wait, launched]
          split_ifs <;> constructor <;> nlinarith

theorem launched_mem (trail : N.Trail) :
    0 ≤ launched node shown sent trail ∧ launched node shown sent trail ≤ 1 := by
  unfold launched
  split_ifs
  · exact hushed_mem trail
  · exact afloat_mem trail

/-- No message is pending before it was sent. -/
theorem afloat_early {trail : N.Trail} (early : clock trail ≤ sent) :
    afloat node shown sent trail = 0 := by
  induction trail with
  | nil => rfl
  | cons step trail ih =>
      cases step with
      | done seen => rfl
      | wait seen =>
          have before : clock trail + 1 ≤ sent := early
          rw [afloat_wait, launched, ite_eq_right (show ¬ sent = clock trail by omega),
            ih (by omega), mul_zero, ite_self]

/-- A message is not pending after a chance at which it was included for sure. -/
theorem afloat_sure {tick : ℕ} {trail : N.Trail} (after : sent ≤ tick) (passed : tick < clock trail)
    (sure : N.chance node (opening trail) sent tick = 1) : afloat node shown sent trail = 0 := by
  induction trail with
  | nil => rfl
  | cons step trail ih =>
      cases step with
      | done seen => rfl
      | wait seen =>
          rw [afloat_wait]
          by_cases here : tick = clock trail
          · subst here
            rw [show N.chance node (opening trail) sent (clock trail) = 1 from sure, sub_self,
              zero_mul, ite_self]
          · have earlier : tick < clock trail :=
              lt_of_le_of_ne (Nat.lt_succ_iff.mp passed) here
            rw [launched, ite_eq_right (show ¬ sent = clock trail by omega), ih earlier sure,
              mul_zero, ite_self]

/-- An invisible message leaves everybody ignorant. -/
theorem afloat_none (trail : N.Trail) : afloat node none sent trail ≤ hushed trail := by
  induction trail with
  | nil => exact zero_le_one
  | cons step trail ih =>
      cases step with
      | done seen => exact zero_le_one
      | wait seen =>
          have low := N.chance_nonneg node (opening trail) sent (clock trail)
          have high := N.chance_le_one node (opening trail) sent (clock trail)
          have quiet := hushed_mem trail
          have pending := (afloat_mem (node := node) (shown := none) (sent := sent) trail).1
          rw [afloat_wait, launched, hushed]
          split_ifs <;> nlinarith

theorem launched_none (trail : N.Trail) : launched node none sent trail ≤ hushed trail := by
  unfold launched
  split_ifs
  · exact le_rfl
  · exact afloat_none trail

end Flight

/-! ## The mover's record during a turn -/

section Turn

variable {table : G.Table} {rate : ℝ} (positive : 0 < rate) (small : rate < 1)

open Classical in
variable (N) in
/-- The weights of what the mover may have done, for a record at the start of its turn. The
function gives the value of the message in flight. -/
def spread (table : G.Table) (rate : ℝ) (node : G.Node) (before : N.Trail) (idle : ℝ)
    (pending : Option N.Trace → ℕ → ℝ) (record : G.Record) (f : Option N.Message → ℝ) : ℝ :=
  idle * f none + expect (table node record) fun action => if action = D.pass then 0 else
    ∑ sent : Fin (N.patience + 1), N.share node before rate sent *
      pending (N.trace node record action) sent * f (some (action, sent))

/-- The weights of the messages in flight, before the mover's choice at a chance. -/
def carriedWeight (node : G.Node) (trail : N.Trail) (table : G.Table) (rate : ℝ) (record : G.Record)
    (f : Option N.Message → ℝ) : ℝ :=
  N.spread table rate node (opening trail) (hushed trail *
      reserve (N.unsent node (opening trail) rate (clock trail)) (table node record D.pass).toReal)
    (fun shown sent => afloat node shown sent trail) record f

/-- The weights of the messages in flight, after the mover's choice at a chance. -/
def flightWeight (node : G.Node) (trail : N.Trail) (table : G.Table) (rate : ℝ) (record : G.Record)
    (f : Option N.Message → ℝ) : ℝ :=
  N.spread table rate node (opening trail) (hushed trail *
      reserve (N.unsent node (opening trail) rate (clock trail + 1))
        (table node record D.pass).toReal)
    (fun shown sent => launched node shown sent trail) record f

open Classical in
theorem expect_hold (law : PMF G.Action) (f : Option G.Action → ℝ) :
    expect law (fun action => f (D.hold action)) = (law D.pass).toReal * f none +
      expect law fun action => if action = D.pass then 0 else f (some action) := by
  have split (action : G.Action) : f (D.hold action) =
      (if D.pass = action then f none else 0) +
        if action = D.pass then 0 else f (some action) := by
    unfold Deadlines.hold
    by_cases passes : action = D.pass
    · simp [passes]
    · simp [passes, Ne.symm passes]
  simp only [split]
  rw [expect_add_of_finite, expect_ite_eq]

include positive small in
/-- One choice of a player that delays the same share of every action. -/
theorem carriedWeight_choose {place : N.Node} (record : G.Record) (f : Option N.Message → ℝ) :
    carriedWeight place.1.1 place.1.2 table rate record (fun message => match message with
      | some message => f (some message)
      | none => N.quota place.1.1 (opening place.1.2) rate (table place.1.1 record D.pass).toReal
            (clock place.1.2) * expect (table place.1.1 record)
              (fun action => f ((D.hold action).map (·, now place.1.2))) +
          (1 - N.quota place.1.1 (opening place.1.2) rate
            (table place.1.1 record D.pass).toReal (clock place.1.2)) * f none) =
      flightWeight place.1.1 place.1.2 table rate record f := by
  classical
  obtain ⟨⟨node, trail⟩, valid⟩ := place
  have nonneg := ENNReal.toReal_nonneg (a := table node record D.pass)
  have after := reserve_step (N := N) (node := node) (before := opening trail) positive small
    (clock_le valid) nonneg
  have sends := reserve_share (N := N) (node := node) (before := opening trail) positive small
    (clock_le valid) nonneg
  have current := now_val valid
  simp only [carriedWeight, flightWeight, spread]
  rw [expect_hold (D := D) (table node record) fun choice => f (choice.map (·, now trail)),
    ← after]
  have pending (action : G.Action) :
      ∑ sent : Fin (N.patience + 1), N.share node (opening trail) rate sent *
          launched node (N.trace node record action) sent trail * f (some (action, sent)) =
        hushed trail * N.share node (opening trail) rate (clock trail) *
            f (some (action, now trail)) +
          ∑ sent : Fin (N.patience + 1), N.share node (opening trail) rate sent *
            afloat node (N.trace node record action) sent trail * f (some (action, sent)) := by
    rw [← Finset.sum_ite_eq' Finset.univ (now trail) (fun sent => hushed trail *
      N.share node (opening trail) rate (clock trail) * f (some (action, sent))) |>.trans
      (ite_eq_left (Finset.mem_univ _)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sent _ => ?_
    by_cases here : sent = now trail
    · subst here
      rw [launched, ite_eq_left current, ite_eq_left rfl, afloat_early current.ge, current]
      ring
    · have other : sent.val ≠ clock trail := fun same => here (Fin.ext (same.trans current.symm))
      rw [launched, ite_eq_right other, ite_eq_right here]
      ring
  have combine : (expect (table node record) fun action => if action = D.pass then 0 else
      ∑ sent : Fin (N.patience + 1), N.share node (opening trail) rate sent *
        launched node (N.trace node record action) sent trail * f (some (action, sent))) =
      hushed trail * N.share node (opening trail) rate (clock trail) *
          (expect (table node record) fun action => if action = D.pass then 0 else
            f (some (action, now trail))) +
        expect (table node record) fun action => if action = D.pass then 0 else
          ∑ sent : Fin (N.patience + 1), N.share node (opening trail) rate sent *
            afloat node (N.trace node record action) sent trail * f (some (action, sent)) := by
    rw [← expect_const_mul, ← expect_add_of_finite]
    refine congrArg (expect _) (funext fun action => ?_)
    split_ifs
    · ring
    · exact pending action
  rw [combine, ← sends]
  simp only [Option.map_none, Option.map_some]
  ring

/-! ## Along the network -/

variable {play : N.game.Table} {node : G.Node} {scale : ℝ}

variable (play table rate scale) in
/-- At a chance, the weights of the mover's records are those of the original game, up to a
scale and spread over what the mover may have done since its turn began. -/
def Tracked (place : N.Node) : Prop :=
  ∀ f : G.Record → Option N.Message → ℝ,
    N.game.tally play (G.mover place.1.1) place
        (fun record => f record.own (carried place.1.1 record)) =
      scale * G.tally table (G.mover place.1.1) place.1.1 fun record =>
        carriedWeight place.1.1 place.1.2 table rate record (f record)

include positive small in
/-- The weights after a choice, given those before it. -/
theorem tally_choose {place : N.Node} (timed : place.1.1 ∈ D.timed)
    (plays : play place = N.lag table rate positive small place)
    (known : Tracked table rate play scale place)
    (f : G.Record → Option N.Message → ℝ) :
    N.game.tally play (G.mover place.1.1) place (fun record =>
        expect (play place record) fun choice =>
          f record.own (flight place.1.1 place.1.2 record choice)) =
      scale * G.tally table (G.mover place.1.1) place.1.1 fun record =>
        flightWeight place.1.1 place.1.2 table rate record (f record) := by
  simp only [plays, expect_lag timed]
  rw [known fun record message => match message with
      | some message => f record (some message)
      | none => N.quota place.1.1 (opening place.1.2) rate (table place.1.1 record D.pass).toReal
            (clock place.1.2) * expect (table place.1.1 record)
              (fun action => f record ((D.hold action).map (·, now place.1.2))) +
          (1 - N.quota place.1.1 (opening place.1.2) rate
            (table place.1.1 record D.pass).toReal (clock place.1.2)) * f record none]
  simp only [carriedWeight_choose positive small]

theorem spot_val {node : G.Node} {trail : N.Trail} (valid : N.Valid node trail) {target : N.Node} :
    spot node trail = target ↔ (node, trail) = target.1 := by
  rw [spot_eq valid, Subtype.ext_iff]

theorem spot_done_ne {node : G.Node} {seen shown : Option N.Trace} {trail trail' : N.Trail}
    {child : G.Node} (valid : N.Valid node (.wait shown :: trail')) :
    spot child (.done seen :: trail) ≠ ⟨(node, .wait shown :: trail'), valid⟩ := by
  unfold spot
  split_ifs <;> simp

include positive small in
/-- One more chance passes without an inclusion. -/
theorem tally_wait (legal : N.game.Legal play) {trail : N.Trail} {seen : Option N.Trace}
    (valid : N.Valid node (.wait seen :: trail))
    (plays : play ⟨(node, trail), valid.1⟩ =
      N.lag table rate positive small ⟨(node, trail), valid.1⟩)
    (known : Tracked table rate play scale ⟨(node, trail), valid.1⟩) :
    Tracked table rate play scale ⟨(node, .wait seen :: trail), valid⟩ := by
  intro f
  let place : N.Node := ⟨(node, trail), valid.1⟩
  have step := tally_choose positive small (place := place) valid.2.1 plays known
    fun record message => match message with
      | none => if seen = none then f record none else 0
      | some message => (1 - N.chance node (opening trail) message.2 (clock trail)) *
          if seen = N.trace node record message.1 then f record (some message) else 0
  have own := tally_own (G := N.game) play
    (node := (⟨(node, .wait seen :: trail), valid⟩ : N.Node)) (fun same => by simp at same)
    fun record => f record.own (carried node record)
  refine own.trans (Eq.trans ?_ (step.trans ?_))
  · refine congrArg (N.game.tally play (G.mover node) place) (funext fun record =>
      expect_congr_on_support fun choice used => ?_)
    have offered : choice ∈ options place record := legal _ _ _ used
    refine (expect_move (place := place) valid.2.1 choice _).trans ?_
    have missed (message : Option N.Message)
        (sends : ∀ sent, message = some sent → D.Sends node record.own sent.1) :
        (if (miss node trail record message).1 =
            (⟨(node, .wait seen :: trail), valid⟩ : N.Node) then
          f (miss node trail record message).2.own
            (carried node (miss node trail record message).2) else 0) =
          if seen = visible node record.own message then f record.own message else 0 := by
      have inside : N.Valid node (.wait (visible node record.own message) :: trail) :=
        ⟨valid.1, valid.2⟩
      have kept : carried node { record with pending := message } = message := by
        cases message with
        | none => simp [carried]
        | some sent => exact carried_eq_some.mpr ⟨rfl, valid.2.1, sends sent rfl⟩
      simp only [miss, valid.2.2, ite_true, kept]
      refine ite_congr (propext ((spot_val inside).trans ?_)) (fun _ => rfl) fun _ => rfl
      simp [eq_comm]
    cases flies : flight node trail record choice with
    | none =>
        simp only [place]
        exact missed none fun _ absurd => by simp at absurd
    | some message =>
        simp only [place]
        have never : expect (arrive node trail record message) (fun child : N.Node × N.Record =>
            if child.1 = (⟨(node, .wait seen :: trail), valid⟩ : N.Node) then
              f child.2.own (carried node child.2) else 0) = 0 := by
          rw [arrive, expect_map]
          refine (expect_congr_on_support fun child _ => ?_).trans (expect_constant _ 0)
          exact ite_eq_right (spot_done_ne valid)
        have rest := missed (some message) fun sent same => by
          obtain rfl := Option.some.inj same
          exact flight_sends offered flies
        rw [never, mul_zero, zero_add]
        exact congrArg _ rest
  · refine congrArg (scale * ·) (congrArg (G.tally table (G.mover node) node)
      (funext fun record => ?_))
    simp only [place, flightWeight, carriedWeight, spread, hushed, opening, clock, afloat_wait]
    congr 1
    · split_ifs <;> ring
    · refine congrArg (expect _) (funext fun action => ?_)
      by_cases passes : action = D.pass
      · simp only [passes, ite_true]
      · simp only [passes, ite_false]
        refine Finset.sum_congr rfl fun sent _ => ?_
        split_ifs <;> ring

open Classical in
/-- What a chance gives if it ends the turn at `child`, for the message in flight. The others
have seen `seen` at this chance. -/
def ending (N : Network D) (child : G.Node) (seen : Option N.Trace) (trail : N.Trail)
    (g : G.Record → ℝ) (record : G.Record) (message : Option N.Message) : ℝ :=
  let node := G.parent child
  let failed := if clock trail < N.patience then 0 else
    if child = D.fail node then g (D.quiet node record) else 0
  match message with
  | none => if seen = none then failed else 0
  | some message => if seen = N.trace node record message.1 then
      N.chance node (opening trail) message.2 (clock trail) *
          (expect (G.move node record message.1) fun next =>
            if next.1 = child then g next.2 else 0) +
        (1 - N.chance node (opening trail) message.2 (clock trail)) * failed else 0

include positive small in
/-- The turn ends. -/
theorem tally_done (legal : N.game.Legal play) {trail : N.Trail} {seen : Option N.Trace}
    {child : G.Node} (valid : N.Valid child (.done seen :: trail))
    (timed : G.parent child ∈ D.timed)
    (plays : play ⟨(G.parent child, trail), valid.2⟩ =
      N.lag table rate positive small ⟨(G.parent child, trail), valid.2⟩)
    (known : Tracked table rate play scale ⟨(G.parent child, trail), valid.2⟩)
    (g : G.Record → ℝ) :
    N.game.tally play (G.mover (G.parent child)) ⟨(child, .done seen :: trail), valid⟩
        (fun record => g record.own) =
      scale * G.tally table (G.mover (G.parent child)) (G.parent child) fun record =>
        flightWeight (G.parent child) trail table rate record
          (N.ending child seen trail g record) := by
  let place : N.Node := ⟨(G.parent child, trail), valid.2⟩
  have step := tally_choose positive small (place := place) timed plays known
    (N.ending child seen trail g)
  have own := tally_own (G := N.game) play
    (node := (⟨(child, .done seen :: trail), valid⟩ : N.Node)) (fun same => by simp at same)
    fun record => g record.own
  refine own.trans (Eq.trans ?_ step)
  refine congrArg (N.game.tally play (G.mover (G.parent child)) place) (funext fun record =>
      expect_congr_on_support fun choice used => ?_)
  have offered : choice ∈ options place record := legal _ _ _ used
  refine (expect_move (place := place) timed choice _).trans ?_
  have running := D.running timed
  have missed (message : Option N.Message) :
      (if (miss (G.parent child) trail record message).1 =
          (⟨(child, .done seen :: trail), valid⟩ : N.Node) then
        g (miss (G.parent child) trail record message).2.own else 0) =
        if seen = visible (G.parent child) record.own message then
          if clock trail < N.patience then 0 else
            if child = D.fail (G.parent child) then
              g (D.quiet (G.parent child) record.own) else 0 else 0 := by
    unfold miss
    by_cases early : clock trail < N.patience
    · simp only [early, ite_true, ite_self]
      refine ite_eq_right fun same => ?_
      rw [spot_val (show N.Valid (G.parent child) (.wait _ :: trail) from
        ⟨valid.2, timed, early⟩)] at same
      simp at same
    · simp only [early, ite_false]
      have inside := valid_done (place := place) (D.fail_child timed).1 (D.fail_child timed).2
        (visible (G.parent child) record.own message)
      by_cases here : child = D.fail (G.parent child)
      · rw [ite_eq_left here]
        refine ite_congr (propext ((spot_val inside).trans ?_)) (fun _ => rfl) fun _ => rfl
        simp only [place, Prod.mk.injEq, List.cons.injEq, Step.done.injEq, and_true]
        exact ⟨fun same => same.2.symm, fun same => ⟨here.symm, same.symm⟩⟩
      · rw [ite_eq_right here, ite_self]
        refine ite_eq_right fun same => here ?_
        rw [spot_val inside] at same
        exact (congrArg Prod.fst same).symm
  cases flies : flight (G.parent child) trail record choice with
  | none =>
      simp only [place]
      exact missed none
  | some message =>
      simp only [place]
      rw [expect_arrive valid record message (flight_sends offered flies).1]
      refine (congrArg (_ + _ * ·) (missed (some message))).trans ?_
      simp only [ending, visible, Option.bind_some]
      split_ifs <;> ring

/-- All that reaches a node shows the same trace. -/
theorem exists_trace (N : Network D) {child : G.Node} (entered : child ≠ G.root) :
    ∃ shown, ∀ record action, D.Sends (G.parent child) record action →
      N.trace (G.parent child) record action = shown ∨ ∀ g : G.Record → ℝ,
        (expect (G.move (G.parent child) record action) fun next =>
          if next.1 = child then g next.2 else 0) = 0 := by
  classical
  let reaches (record : G.Record) (action : G.Action) : Prop :=
    D.Sends (G.parent child) record action ∧
      ∃ next ∈ (G.move (G.parent child) record action).support, next.1 = child
  have never {record : G.Record} {action : G.Action} (none : ¬ reaches record action)
      (sends : D.Sends (G.parent child) record action) (g : G.Record → ℝ) :
      (expect (G.move (G.parent child) record action) fun next =>
        if next.1 = child then g next.2 else 0) = 0 :=
    (expect_congr_on_support fun next reached => ite_eq_right fun here =>
      none ⟨sends, next, reached, here⟩).trans (expect_constant _ 0)
  by_cases some : ∃ record action, reaches record action
  · obtain ⟨record, action, sends, next, reached, here⟩ := some
    refine ⟨N.trace (G.parent child) record action, fun record' action' sends' => ?_⟩
    by_cases also : reaches record' action'
    · obtain ⟨-, next', reached', here'⟩ := also
      exact .inl (N.reveals (running_iff.mpr ⟨child, entered, rfl⟩) sends' sends reached' reached
        (here'.trans here.symm))
    · exact .inr (never also sends')
  · exact ⟨none, fun record action sends => .inr (never (fun also => some ⟨_, _, also⟩) sends)⟩

/-- The weights of a player's records are those of the original game, up to a scale. -/
def Scaled (table : G.Table) (play : N.game.Table) (who : G.Player) (place : N.Node) : Prop :=
  ∃ scale, 0 ≤ scale ∧ ∀ g : G.Record → ℝ,
    N.game.tally play who place (fun record => g record.own) =
      scale * G.tally table who place.1.1 g

/-- Without a deadline the turn ends at once. -/
theorem scaled_plain (legal' : G.Legal table)
    {trail : N.Trail} {seen : Option N.Trace} {child : G.Node}
    (valid : N.Valid child (.done seen :: trail)) (untimed : G.parent child ∉ D.timed)
    (plays : ∀ record, play ⟨(G.parent child, trail), valid.2⟩ record =
      (table (G.parent child) record.own).map some)
    (known : Scaled table play (G.mover (G.parent child)) ⟨(G.parent child, trail), valid.2⟩) :
    Scaled table play (G.mover (G.parent child)) ⟨(child, .done seen :: trail), valid⟩ := by
  classical
  obtain ⟨scale, nonneg, known⟩ := known
  obtain ⟨shown, shows⟩ := exists_trace N valid.1
  refine ⟨scale * if seen = shown then 1 else 0, mul_nonneg nonneg (by split_ifs <;> simp),
    fun g => ?_⟩
  have own := tally_own (G := N.game) play
    (node := (⟨(child, .done seen :: trail), valid⟩ : N.Node)) (fun same => by simp at same)
    fun record => g record.own
  rw [tally_own table valid.1, mul_assoc, ← tally_mul, ← known]
  refine own.trans (congrArg (N.game.tally play _ _) (funext fun record => ?_))
  change expect (play ⟨(G.parent child, trail), valid.2⟩ record) _ = _
  rw [plays, expect_map, ← expect_const_mul]
  refine expect_congr_on_support fun action chosen => ?_
  have offered := legal' _ _ _ chosen
  have idle : carried (G.parent child) record = none := by
    cases sent : carried (G.parent child) record with
    | none => rfl
    | some message => exact absurd (carried_eq_some.mp sent).2.1 untimed
  change expect (move ⟨(G.parent child, trail), valid.2⟩ record (some action)) _ = _
  simp only [move, flight, idle, Option.map_some, untimed, ite_false]
  refine (expect_arrive valid record (action, now trail) offered g).trans ?_
  rcases shows record.own action ⟨offered, fun timed => absurd timed untimed⟩ with same | never
  · rw [same, ite_mul, one_mul, zero_mul]
  · rw [never, ite_self, mul_zero]

include positive small in
/-- **An inclusion says nothing new.** The weights after an included message are those after
the action in the original game, up to a scale. -/
theorem scaled_sent (legal : N.game.Legal play) (legal' : G.Legal table) (nonneg : 0 ≤ scale)
    {trail : N.Trail} {seen : Option N.Trace} {child : G.Node}
    (valid : N.Valid child (.done seen :: trail)) (timed : G.parent child ∈ D.timed)
    (alive : child ≠ D.fail (G.parent child))
    (plays : play ⟨(G.parent child, trail), valid.2⟩ =
      N.lag table rate positive small ⟨(G.parent child, trail), valid.2⟩)
    (known : Tracked table rate play scale ⟨(G.parent child, trail), valid.2⟩) :
    Scaled table play (G.mover (G.parent child)) ⟨(child, .done seen :: trail), valid⟩ := by
  classical
  obtain ⟨shown, shows⟩ := exists_trace N valid.1
  let factor : ℝ := ∑ sent : Fin (N.patience + 1),
    N.share (G.parent child) (opening trail) rate sent *
      launched (G.parent child) shown sent trail * if seen = shown then
        N.chance (G.parent child) (opening trail) sent (clock trail) else 0
  refine ⟨scale * factor, mul_nonneg nonneg (Finset.sum_nonneg fun sent _ => ?_), fun g => ?_⟩
  · refine mul_nonneg (mul_nonneg (share_nonneg positive small _) (launched_mem trail).1) ?_
    split_ifs
    · exact N.chance_nonneg _ _ _ _
    · exact le_rfl
  · rw [tally_done positive small legal valid timed plays known, tally_own table valid.1, mul_assoc,
      ← tally_mul table _ _ factor]
    refine congrArg (scale * ·) (congrArg (G.tally table _ _) (funext fun record => ?_))
    simp only [flightWeight, spread, ending, alive, ite_false, ite_self, mul_zero, zero_add,
      add_zero]
    rw [← expect_const_mul]
    refine expect_congr_on_support fun action used => ?_
    by_cases passes : action = D.pass
    · subst passes
      rw [ite_eq_left rfl, D.move_pass timed, expect_pure, ite_eq_right (Ne.symm alive), mul_zero]
    · rw [ite_eq_right passes]
      rcases shows record action ⟨legal' _ _ _ used, fun _ => passes⟩ with same | never
      · rw [same, Finset.sum_mul]
        refine Finset.sum_congr rfl fun sent _ => ?_
        split_ifs <;> ring
      · simp [never]

theorem hushed_eq (trail : N.Trail) : hushed trail = 0 ∨ hushed trail = 1 := by
  induction trail with
  | nil => exact .inr rfl
  | cons step trail ih =>
      cases step with
      | done seen => exact .inr rfl
      | wait seen =>
          rw [hushed]
          split_ifs
          · exact ih
          · exact .inl rfl

/-- What is sent after the first chance. -/
theorem sum_share_late (node : G.Node) (before : N.Trail) (rate : ℝ) :
    (∑ sent : Fin (N.patience + 1), if sent.val = 0 then 0 else N.share node before rate sent) =
      N.unsent node before rate 1 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, ite_true, Fin.val_succ, Nat.succ_ne_zero, ite_false, zero_add, share_eq]
  rw [Fin.sum_univ_eq_sum_range (fun sent => N.unsent node before rate (sent + 1) -
      N.unsent node before rate (sent + 1 + 1)) N.patience,
    Finset.sum_range_sub' (fun sent => N.unsent node before rate (sent + 1)), unsent_end, sub_zero]

include positive small in
/-- **A failure looks like silence.** If the others saw no message, then the weights after a
failure are those of the players that meant to fail, up to a scale and a small error. -/
theorem exists_scale_failed (legal : N.game.Legal play) (nonneg : 0 ≤ scale)
    {trail : N.Trail} {child : G.Node} (valid : N.Valid child (.done none :: trail))
    (timed : G.parent child ∈ D.timed) (failed : child = D.fail (G.parent child))
    (legal' : G.Legal table)
    (plays : play ⟨(G.parent child, trail), valid.2⟩ =
      N.lag table rate positive small ⟨(G.parent child, trail), valid.2⟩)
    (known : Tracked table rate play scale ⟨(G.parent child, trail), valid.2⟩) :
    ∃ factor, 0 ≤ factor ∧ ∃ extra : G.Record → ℝ, (∀ record, 0 ≤ extra record) ∧
      (∀ record, extra record ≤ rate) ∧ ∀ g : G.Record → ℝ,
        N.game.tally play (G.mover (G.parent child)) ⟨(child, .done none :: trail), valid⟩
            (fun record => g record.own) =
          factor * G.tally table (G.mover (G.parent child)) (G.parent child) fun record =>
            ((table (G.parent child) record D.pass).toReal + extra record) *
              g (D.quiet (G.parent child) record) := by
  classical
  have acts {record : G.Record} {action : G.Action} (used : action ∈ (table _ record).support)
      (sends : action ≠ D.pass) (g : G.Record → ℝ) :
      (expect (G.move (G.parent child) record action) fun next =>
        if next.1 = child then g next.2 else 0) = 0 :=
    (expect_congr_on_support fun next reached => ite_eq_right fun same =>
      D.act_ne_fail timed (legal' _ _ _ used) sends reached (same.trans failed)).trans
        (expect_constant _ 0)
  by_cases early : clock trail < N.patience
  · refine ⟨0, le_rfl, 0, fun _ => le_rfl, fun _ => positive.le, fun g => ?_⟩
    rw [tally_done positive small legal valid timed plays known, zero_mul]
    refine mul_eq_zero_of_right _ ((congrArg (G.tally table _ _) (funext fun record => ?_)).trans
      ((tally_mul table _ _ 0 fun _ => 0).trans (zero_mul _)))
    simp only [flightWeight, spread, ending, early, ite_true, ite_self, mul_zero, zero_add,
      add_zero]
    refine (expect_congr_on_support fun action used => ?_).trans (expect_constant _ 0)
    by_cases passes : action = D.pass
    · rw [ite_eq_left passes]
    · rw [ite_eq_right passes]
      refine Finset.sum_eq_zero fun sent _ => ?_
      rw [acts used passes, mul_zero, ite_self, mul_zero]
  have last : clock trail = N.patience := le_antisymm (clock_le valid.2) (not_lt.mp early)
  let extra (record : G.Record) : ℝ := expect (table (G.parent child) record) fun action =>
    if action = D.pass then 0 else ∑ sent : Fin (N.patience + 1),
      N.share (G.parent child) (opening trail) rate sent *
        launched (G.parent child) (N.trace (G.parent child) record action) sent trail *
          if none = N.trace (G.parent child) record action then
            1 - N.chance (G.parent child) (opening trail) sent (clock trail) else 0
  have value (g : G.Record → ℝ) (record : G.Record) :
      flightWeight (G.parent child) trail table rate record (N.ending child none trail g record) =
        (hushed trail * (table (G.parent child) record D.pass).toReal + extra record) *
          g (D.quiet (G.parent child) record) := by
    have rest : reserve (N.unsent (G.parent child) (opening trail) rate (clock trail + 1))
        (table (G.parent child) record D.pass).toReal =
          (table (G.parent child) record D.pass).toReal := by
      rw [last, unsent_end, reserve, zero_add, sub_zero, one_mul]
    simp only [flightWeight, spread, ending, early, ← failed, ite_true, ite_false, rest, extra,
      add_mul]
    rw [← expect_mul_const]
    refine congrArg (_ + ·) (expect_congr_on_support fun action used => ?_)
    by_cases passes : action = D.pass
    · rw [ite_eq_left passes, ite_eq_left passes, zero_mul]
    · rw [ite_eq_right passes, ite_eq_right passes, Finset.sum_mul]
      refine Finset.sum_congr rfl fun sent _ => ?_
      rw [acts used passes, mul_zero, zero_add]
      split_ifs <;> ring
  have termMem (record : G.Record) (action : G.Action) (sent : Fin (N.patience + 1)) :
      0 ≤ N.share (G.parent child) (opening trail) rate sent *
          launched (G.parent child) (N.trace (G.parent child) record action) sent trail *
            (if none = N.trace (G.parent child) record action then
              1 - N.chance (G.parent child) (opening trail) sent (clock trail) else 0) ∧
        N.share (G.parent child) (opening trail) rate sent *
          launched (G.parent child) (N.trace (G.parent child) record action) sent trail *
            (if none = N.trace (G.parent child) record action then
              1 - N.chance (G.parent child) (opening trail) sent (clock trail) else 0) ≤
          if sent.val = 0 then 0 else N.share (G.parent child) (opening trail) rate sent := by
    have low := N.chance_nonneg (G.parent child) (opening trail) sent (clock trail)
    have high := N.chance_le_one (G.parent child) (opening trail) sent (clock trail)
    have sends := share_nonneg (N := N) (node := G.parent child) (before := opening trail)
      positive small sent
    have flies := launched_mem (node := G.parent child)
      (shown := N.trace (G.parent child) record action) (sent := sent) trail
    have product := mul_nonneg sends flies.1
    have below := mul_le_of_le_one_right sends flies.2
    refine ⟨mul_nonneg product (by split_ifs <;> linarith), ?_⟩
    by_cases first : sent.val = 0
    · rw [ite_eq_left first]
      obtain ⟨tick, inside, sure⟩ := N.prompt (G.parent child) (opening trail)
      by_cases final : tick = N.patience
      · rw [first, last, ← final, sure, sub_self, ite_self, mul_zero]
      · have gone : launched (G.parent child) (N.trace (G.parent child) record action) sent trail =
            0 := by
          rw [launched, ite_eq_right (by omega)]
          exact afloat_sure (by omega) (by omega) (first ▸ sure)
        rw [gone, mul_zero, zero_mul]
    · rw [ite_eq_right first]
      split_ifs
      · exact (mul_le_of_le_one_right product (by linarith)).trans below
      · rw [mul_zero]
        exact sends
  have extraNonneg (record : G.Record) : 0 ≤ extra record :=
    expect_nonneg _ _ fun action _ => by
      by_cases passes : action = D.pass
      · rw [ite_eq_left passes]
      · rw [ite_eq_right passes]
        exact Finset.sum_nonneg fun sent _ => (termMem record action sent).1
  have extraSmall (record : G.Record) : extra record ≤ rate := by
    refine (expect_mono (fun action _ => ?_) (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _)).trans_eq (expect_constant _ rate)
    by_cases passes : action = D.pass
    · rw [ite_eq_left passes]
      exact positive.le
    · rw [ite_eq_right passes]
      exact (Finset.sum_le_sum fun sent _ => (termMem record action sent).2).trans
        ((sum_share_late _ _ _).trans_le (unsent_le positive small 0))
  rcases hushed_eq trail with loud | quiet
  · refine ⟨0, le_rfl, 0, fun _ => le_rfl, fun _ => positive.le, fun g => ?_⟩
    rw [tally_done positive small legal valid timed plays known, zero_mul]
    refine mul_eq_zero_of_right _ ((congrArg (G.tally table _ _) (funext fun record => ?_)).trans
      ((tally_mul table _ _ 0 fun _ => 0).trans (zero_mul _)))
    have none : extra record = 0 := by
      refine (expect_congr_on_support fun action _ => ?_).trans (expect_constant _ 0)
      by_cases passes : action = D.pass
      · rw [ite_eq_left passes]
      · rw [ite_eq_right passes]
        refine Finset.sum_eq_zero fun sent _ => ?_
        split_ifs with hidden
        · have := launched_none (node := G.parent child) (sent := sent) trail
          rw [loud, hidden] at this
          rw [le_antisymm this (launched_mem trail).1, mul_zero, zero_mul]
        · rw [mul_zero]
    rw [value, loud, none]
    ring
  · refine ⟨scale, nonneg, extra, extraNonneg, extraSmall, fun g => ?_⟩
    rw [tally_done positive small legal valid timed plays known]
    simp only [value, quiet, one_mul]

end Turn

end Network

end RecordGame

end Vegas
