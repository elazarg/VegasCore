module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Network.Beliefs

@[expose] public section

/-! # Values over a network

If everybody sends at the first chance, then every message arrives, and a state is worth
what it is worth in the original game (`Vegas.RecordGame.Network.Passage.reads`).

At a later chance a message arrives with probability `Vegas.RecordGame.Network.arrival`.
For its sender it is worth a lottery between the value of the action and the exit payoff.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability Filter

namespace RecordGame

variable {G : RecordGame}

variable {payoff : G.Player → G.State → ℝ} {D : G.Deadlines payoff}

namespace Network

variable {N : Network D}

/-- The value of a payoff of the original game. -/
def reward (play : N.game.Table) (f : G.State → ℝ) : N.game.State → ℝ :=
  N.game.value play fun state => f (N.read state)

theorem reward_gone {play : N.game.Table} (legal : N.game.Legal play) {who : G.Player}
    {place : N.Node} (gone : who ∈ D.gone place.1.1) (records : G.Player → N.Record) :
    reward play (payoff who) (place, records) = D.exit who (records who).own := by
  refine value_absent legal (out := {place | who ∈ D.gone place.1.1}) (who := who)
    (pay := fun record => D.exit who record.own) ?_
    (fun gone running same => D.gone_mover (fun leaf => running (leaf_iff.mpr leaf)) (same ▸ gone))
    (fun gone stopped records => D.pays (leaf_iff.mp stopped) gone _) place gone records
  rintro ⟨⟨node, trail⟩, valid⟩ entered gone
  match trail, valid with
  | [], valid => exact absurd (eq_root valid) entered
  | .wait _ :: _, _ => exact gone
  | .done _ :: _, valid => exact D.gone_child valid.1 gone

/-! ## One chance -/

section Chance

variable (play : N.game.Table) (f : G.State → ℝ)

/-- The records after a player sent a message or did not. -/
def load (records : G.Player → N.Record) (who : G.Player) (message : Option N.Message) :
    G.Player → N.Record :=
  Function.update records who { records who with pending := message }

/-- The records after the mover failed. -/
def lose (node : G.Node) (records : G.Player → N.Record) (message : Option N.Message) :
    G.Player → N.Record :=
  Function.update records (G.mover node) ⟨D.quiet node (records (G.mover node)).own,
    Function.update (records (G.mover node)).notes node (failNote message), none⟩

/-- The value of an inclusion at the current chance. -/
def included (place : N.Node) (records : G.Player → N.Record) (message : N.Message) : ℝ :=
  expect (arrive place.1.1 place.1.2 (records (G.mover place.1.1)) message) fun child =>
    reward play f (N.game.next (place, records) child)

/-- The value if nothing is included at the current chance. -/
def missed (place : N.Node) (records : G.Player → N.Record) (message : Option N.Message) : ℝ :=
  reward play f (N.game.next (place, records)
    (miss place.1.1 place.1.2 (records (G.mover place.1.1)) message))

/-- The value after the mover's choice at a chance. -/
def onward (place : N.Node) (records : G.Player → N.Record) : Option N.Message → ℝ
  | none => missed play f place records none
  | some message =>
      N.chance place.1.1 (opening place.1.2) message.2 (clock place.1.2) *
          included play f place records message +
        (1 - N.chance place.1.1 (opening place.1.2) message.2 (clock place.1.2)) *
          missed play f place records (some message)

variable {play f}

theorem move_timed {place : N.Node} (timed : place.1.1 ∈ D.timed)
    (records : G.Player → N.Record) (choice : Option G.Action) :
    expect (N.game.move place (records (G.mover place.1.1)) choice)
        (fun child => reward play f (N.game.next (place, records) child)) =
      onward play f place records
        (flight place.1.1 place.1.2 (records (G.mover place.1.1)) choice) := by
  refine (expect_move timed choice _).trans ?_
  cases flight place.1.1 place.1.2 (records (G.mover place.1.1)) choice <;> rfl

theorem carried_untimed {node : G.Node} (untimed : node ∉ D.timed) (record : N.Record) :
    carried node record = none := by
  cases sent : carried node record with
  | none => rfl
  | some message => exact absurd (carried_eq_some.mp sent).2.1 untimed

/-- Without a deadline a message is included at once. -/
theorem move_plain {place : N.Node} (untimed : place.1.1 ∉ D.timed)
    (records : G.Player → N.Record) (action : G.Action) :
    expect (N.game.move place (records (G.mover place.1.1)) (some action))
        (fun child => reward play f (N.game.next (place, records) child)) =
      included play f place records (action, now place.1.2) := by
  change expect (move place _ _) _ = _
  rw [move, flight, carried_untimed untimed]
  simp only [Option.map_some, untimed, ite_false]
  rfl

theorem load_same {records : G.Player → N.Record} {who : G.Player} {message : Option N.Message}
    (same : (records who).pending = message) : load records who message = records := by
  subst same
  exact Function.update_eq_self _ _

theorem onward_load (place : N.Node) (records : G.Player → N.Record)
    (earlier message : Option N.Message) :
    onward play f place (load records (G.mover place.1.1) earlier) message =
      onward play f place records message := by
  cases message <;>
  simp only [onward, included, missed, load, next, Function.update_self, Function.update_idem] <;>
  rfl

theorem missed_early {place : N.Node} (timed : place.1.1 ∈ D.timed)
    (early : clock place.1.2 < N.patience) (records : G.Player → N.Record)
    (message : Option N.Message) : missed play f place records message =
      reward play f (⟨(place.1.1, .wait (visible place.1.1 (records (G.mover place.1.1)).own
        message) :: place.1.2), ⟨place.2, timed, early⟩⟩,
          load records (G.mover place.1.1) message) := by
  unfold missed miss
  rw [ite_eq_left early, spot_eq (show N.Valid place.1.1 (.wait _ :: place.1.2) from
    ⟨place.2, timed, early⟩)]
  rfl

theorem missed_last {place : N.Node} (timed : place.1.1 ∈ D.timed)
    (last : clock place.1.2 = N.patience) (records : G.Player → N.Record)
    (message : Option N.Message) : missed play f place records message =
      reward play f (⟨(D.fail place.1.1, .done (visible place.1.1 (records (G.mover place.1.1)).own
        message) :: place.1.2), valid_done (D.fail_child timed).1 (D.fail_child timed).2 _⟩,
          lose place.1.1 records message) := by
  unfold missed miss
  rw [ite_eq_right last.not_lt,
    spot_eq (valid_done (D.fail_child timed).1 (D.fail_child timed).2 _)]
  rfl

/-- A player with a pending message has to wait. -/
theorem reward_pending (legal : N.game.Legal play) {place : N.Node} (timed : place.1.1 ∈ D.timed)
    {records : G.Player → N.Record} {message : N.Message}
    (sends : D.Sends place.1.1 (records (G.mover place.1.1)).own message.1) :
    reward play f (place, load records (G.mover place.1.1) (some message)) =
      onward play f place records (some message) := by
  have sent : carried place.1.1 (load records (G.mover place.1.1) (some message)
      (G.mover place.1.1)) = some message := by
    rw [load, Function.update_self]
    exact carried_eq_some.mpr ⟨rfl, timed, sends⟩
  refine (value_step legal _ (state := (place, load records (G.mover place.1.1) (some message)))
    fun leaf => D.running timed (leaf_iff.mp leaf)).trans ?_
  refine (expect_congr_on_support fun choice used => ?_).trans (expect_constant _ _)
  refine (move_timed timed _ choice).trans ?_
  rw [flight, sent, onward_load]

open Classical in
/-- A player that sent nothing yet follows the limit of the delayed strategies. -/
theorem reward_idle (legal : N.game.Legal play) {table : G.Table} {place : N.Node}
    (timed : place.1.1 ∈ D.timed) (settles : play place = N.settle table place)
    (records : G.Player → N.Record) :
    reward play f (place, load records (G.mover place.1.1) none) =
      if clock place.1.2 = 0 ∨
          (D.pass ∉ (table place.1.1 (records (G.mover place.1.1)).own).support ∧
            N.Ripe place.1.1 (opening place.1.2) (clock place.1.2)) then
        expect (table place.1.1 (records (G.mover place.1.1)).own) fun action =>
          onward play f place records ((D.hold action).map (·, now place.1.2))
      else onward play f place records none := by
  have idle : carried place.1.1 (load records (G.mover place.1.1) none (G.mover place.1.1)) =
      none := by
    rw [load, Function.update_self]
    rfl
  have own : (load records (G.mover place.1.1) none (G.mover place.1.1)).own =
      (records (G.mover place.1.1)).own := by
    rw [load, Function.update_self]
  refine (value_step legal _ (state := (place, load records (G.mover place.1.1) none))
    fun leaf => D.running timed (leaf_iff.mp leaf)).trans ?_
  change expect (play place (load records (G.mover place.1.1) none (G.mover place.1.1))) _ = _
  have moves (choice : Option G.Action) := (move_timed (play := play) (f := f) timed
    (load records (G.mover place.1.1) none) choice).trans (by
      rw [flight, idle, onward_load])
  rw [settles, settle]
  simp only [idle, timed, ite_true, own]
  split_ifs
  · rw [expect_map]
    exact expect_congr_on_support fun action _ => moves _
  · rw [expect_pure]
    exact moves _

end Chance

/-! ## The chances of a turn -/

section Turn

variable {play : N.game.Table} {f : G.State → ℝ} {table : G.Table} {belief : G.Node → G.Law}
  {node : G.Node} {records : G.Player → N.Record}

/-- A message in flight is a lottery between an inclusion and a failure. -/
theorem onward_some (legal : N.game.Legal play) (timed : node ∈ D.timed) {message : N.Message}
    (sends : D.Sends node (records (G.mover node)).own message.1) {gain loss : ℝ}
    (gains : ∀ (trail : N.Trail) (valid : N.Valid node trail), ¬ N.Stray table belief node trail →
      included play f ⟨(node, trail), valid⟩ records message = gain) (left : ℕ) :
    ∀ (trail : N.Trail) (valid : N.Valid node trail), ¬ N.Stray table belief node trail →
      clock trail + left = N.patience →
      (N.odds node (opening trail) message.2 (left + 1) = 1 ∨
        ∀ place : N.Node, place.1.1 = D.fail node →
          reward play f (place, lose node records (some message)) = loss) →
      onward play f ⟨(node, trail), valid⟩ records (some message) =
        N.odds node (opening trail) message.2 (left + 1) * gain +
          (1 - N.odds node (opening trail) message.2 (left + 1)) * loss := by
  induction left with
  | zero =>
      intro trail valid path last losses
      have now : clock trail = N.patience := last
      simp only [onward, gains trail valid path, odds, Nat.sub_zero, mul_zero, add_zero, now]
      rcases losses with sure | losses
      · simp only [odds, Nat.sub_zero, mul_zero, add_zero] at sure
        rw [sure]
        ring
      · rw [missed_last (place := ⟨(node, trail), valid⟩) timed now, losses _ rfl]
  | succ left ih =>
      intro trail valid path last losses
      have now : N.patience - (left + 1) = clock trail := by omega
      simp only [onward, gains trail valid path]
      rw [odds, now] at losses ⊢
      by_cases surely : N.chance node (opening trail) message.2 (clock trail) = 1
      · rw [surely]
        ring
      · have early : clock trail < N.patience := by omega
        have later := ih (.wait (visible node (records (G.mover node)).own (some message)) :: trail)
          ⟨valid, timed, early⟩ path (by simp only [clock]; omega) (losses.imp_left fun sure => by
            have rest : 1 - N.chance node (opening trail) message.2 (clock trail) ≠ 0 :=
              sub_ne_zero.mpr (Ne.symm surely)
            have : (1 - N.chance node (opening trail) message.2 (clock trail)) *
                (N.odds node (opening trail) message.2 (left + 1) - 1) = 0 := by linarith
            exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left rest))
        rw [missed_early (place := ⟨(node, trail), valid⟩) timed early,
          reward_pending (place := ⟨(node, .wait _ :: trail), _⟩) legal timed sends, later]
        simp only [opening]
        ring

/-- A player that means to fail sends nothing. -/
theorem onward_none (legal : N.game.Legal play) (timed : node ∈ D.timed)
    (settles : ∀ place : N.Node, ¬ N.Stray table belief place.1.1 place.1.2 →
      play place = N.settle table place)
    (passes : D.pass ∈ (table node (records (G.mover node)).own).support) {loss : ℝ}
    (losses : ∀ (trail : N.Trail) (valid : N.Valid (D.fail node) (.done none :: trail)),
      ¬ N.Stray table belief node trail →
        reward play f (⟨(D.fail node, .done none :: trail), valid⟩, lose node records none) = loss)
    (left : ℕ) :
    ∀ (trail : N.Trail) (valid : N.Valid node trail), ¬ N.Stray table belief node trail →
      clock trail + left = N.patience →
        onward play f ⟨(node, trail), valid⟩ records none = loss := by
  classical
  induction left with
  | zero =>
      intro trail valid path last
      exact (missed_last (place := ⟨(node, trail), valid⟩) timed last records none).trans
        (losses trail _ path)
  | succ left ih =>
      intro trail valid path last
      have early : clock trail < N.patience := by omega
      refine (missed_early (place := ⟨(node, trail), valid⟩) timed early records none).trans ?_
      refine (reward_idle (place := ⟨(node, .wait none :: trail), ⟨valid, timed, early⟩⟩) legal
        timed (settles _ path) records).trans ?_
      rw [ite_eq_right (by simp [clock, passes])]
      exact ih _ _ path (by simp only [clock]; omega)

/-- A player that surely acts sends its message at the best of the later chances. -/
theorem onward_wait (legal : N.game.Legal play) (timed : node ∈ D.timed)
    (settles : ∀ place : N.Node, ¬ N.Stray table belief place.1.1 place.1.2 →
      play place = N.settle table place)
    (surely : D.pass ∉ (table node (records (G.mover node)).own).support) {gain : G.Action → ℝ}
    {loss : ℝ}
    (losses : ∀ place : N.Node, place.1.1 = D.fail node →
      reward play f (place, lose node records none) = loss)
    (sent : ∀ action ∈ (table node (records (G.mover node)).own).support,
      ∀ (trail : N.Trail) (valid : N.Valid node trail), ¬ N.Stray table belief node trail →
        onward play f ⟨(node, trail), valid⟩ records (some (action, now trail)) =
          N.arrival node (opening trail) (clock trail) * gain action +
            (1 - N.arrival node (opening trail) (clock trail)) * loss) (left : ℕ) :
    ∀ (trail : N.Trail) (valid : N.Valid node trail), ¬ N.Stray table belief node trail →
      clock trail + left = N.patience →
        onward play f ⟨(node, trail), valid⟩ records none =
          N.prospect node (opening trail) left *
              expect (table node (records (G.mover node)).own) gain +
            (1 - N.prospect node (opening trail) left) * loss := by
  classical
  induction left with
  | zero =>
      intro trail valid path last
      rw [prospect]
      refine (missed_last (place := ⟨(node, trail), valid⟩) timed last records none).trans ?_
      rw [losses _ rfl]
      ring
  | succ left ih =>
      intro trail valid path last
      have early : clock trail < N.patience := by omega
      have now : N.patience - left = clock (.wait none :: trail : N.Trail) := by
        simp only [clock]
        omega
      refine (missed_early (place := ⟨(node, trail), valid⟩) timed early records none).trans ?_
      refine (reward_idle (place := ⟨(node, .wait none :: trail), ⟨valid, timed, early⟩⟩) legal
        timed (settles _ path) records).trans ?_
      rw [prospect, now]
      by_cases ripe : N.Ripe node (opening trail) (clock (.wait none :: trail : N.Trail))
      · refine (ite_eq_left (.inr ⟨surely, ripe⟩)).trans ?_
        rw [ite_eq_left ripe, ← expect_affine]
        refine expect_congr_on_support fun action used => ?_
        rw [show D.hold action = some action from
          Deadlines.hold_eq_some.mpr ⟨rfl, fun same => surely (same ▸ used)⟩]
        exact sent action used _ _ path
      · rw [ite_eq_right ripe]
        refine (ite_eq_right (not_or.mpr ⟨Nat.succ_ne_zero _, fun both => ripe both.2⟩)).trans ?_
        exact ih _ _ path (by simp only [clock]; omega)

end Turn

/-! ## Values of the original game -/

theorem own_update (records : G.Player → N.Record) (who : G.Player) (record : N.Record) :
    (fun other => (Function.update records who record other).own) =
      Function.update (fun other => (records other).own) who record.own := by
  funext other
  by_cases same : other = who
  · subst same
    simp
  · simp [same]

/-- The others may expect the records of all players, except those of the players `spared`. -/
def Likely (belief : G.Node → G.Law) (spared : G.Player → Prop) (node : G.Node)
    (records : G.Player → G.Record) : Prop :=
  ∀ who, spared who ∨ 0 < belief node who (records who)

namespace Passage

variable {early : ℕ → G.Table} {late : ℕ → N.game.Table} {table : G.Table} {limit : N.game.Table}
  {belief : G.Node → G.Law} {belief' : N.Node → N.game.Law} {rates : ℕ → ℝ}
  (passage : N.Passage early late table limit belief belief' rates)
  {f : G.State → ℝ} {spared : G.Player → Prop}

/-- At the start of a turn the network is worth what the original game is worth. -/
def Reads (limit : N.game.Table) (table : G.Table) (belief : G.Node → G.Law) (f : G.State → ℝ)
    (spared : G.Player → Prop) (node : G.Node) : Prop :=
  ∀ (trail : N.Trail) (valid : N.Valid node trail), ¬ N.Stray table belief node trail →
    clock trail = 0 → ∀ records : G.Player → N.Record, (∀ who, (records who).pending = none) →
      Likely belief spared node (fun who => (records who).own) →
        reward limit f (⟨(node, trail), valid⟩, records) =
          G.value table f (node, fun who => (records who).own)

include passage

theorem likely_child {node : G.Node} (running : ¬ G.Leaf node) {records : G.Player → G.Record}
    (likely : Likely belief spared node records) {action : G.Action} {child : G.Node × G.Record}
    (offered : action ∈ G.menu node (records (G.mover node)))
    (used : spared (G.mover node) ∨ action ∈ (table node (records (G.mover node))).support)
    (reached : child ∈ (G.move node (records (G.mover node)) action).support) :
    Likely belief spared child.1 (Function.update records (G.mover node) child.2) := by
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) offered reached
  intro who
  by_cases acts : who = G.mover node
  · subst acts
    rw [Function.update_self]
    rcases used with fine | used
    · exact .inl fine
    · exact (likely _).imp_right fun positive =>
        passage.before.approach.belief_own running positive used reached
  · rw [Function.update_of_ne acts, passage.before.approach.belief_other entered
      (parent.symm ▸ Ne.symm acts), parent]
    exact likely who

/-- An included message is worth what the action is worth in the original game. -/
theorem included_read {node : G.Node} (running : ¬ G.Leaf node)
    (children : ∀ child, child ≠ G.root → G.parent child = node →
      Reads limit table belief f spared child) {trail : N.Trail} (valid : N.Valid node trail)
    (path : ¬ N.Stray table belief node trail) {records : G.Player → N.Record}
    (idle : ∀ who ≠ G.mover node, (records who).pending = none)
    (likely : Likely belief spared node (fun who => (records who).own)) {message : N.Message}
    (sends : D.Sends node (records (G.mover node)).own message.1)
    (used : spared (G.mover node) ∨
      message.1 ∈ (table node (records (G.mover node)).own).support) :
    included limit f ⟨(node, trail), valid⟩ records message =
      expect (G.move node (records (G.mover node)).own message.1) fun child =>
        G.value table f (G.next (node, fun who => (records who).own) child) := by
  unfold included arrive
  rw [expect_map]
  refine expect_congr_on_support fun child reached => ?_
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp running) sends.1 reached
  have inside : N.Valid child.1 (.done (visible node (records (G.mover node)).own (some message)) ::
      trail) := ⟨entered, parent.symm ▸ valid⟩
  simp only [Function.comp_apply, spot_eq inside, next]
  have fine := passage.likely_child running likely sends.1 used reached
  refine (children child.1 entered parent _ inside ?_ rfl _ (fun who => ?_) ?_).trans ?_
  · rintro (stray | ⟨timed, failed, -⟩)
    · exact path (parent ▸ stray)
    · rw [parent] at timed failed
      exact D.act_ne_fail timed sends.1 (sends.2 timed) reached failed
  · by_cases acts : who = G.mover node
    · subst acts
      rw [Function.update_self]
    · rw [Function.update_of_ne acts]
      exact idle who acts
  · rw [own_update]
    exact fine
  · rw [own_update]

/-- **Values over the network are those of the original game** as long as the others may expect
the records of all players. A player may have a record that they do not expect if the value is
its own payoff. -/
theorem reads (exits : ∀ who, spared who → f = payoff who) (node : G.Node) :
    Reads limit table belief f spared node := by
  classical
  refine children_induction G (motive := Reads limit table belief f spared)
    (fun node ih trail valid path first records idle likely => ?_) node
  have legal := passage.after.legal
  have legal' := passage.before.legal
  by_cases stopped : G.Leaf node
  · rw [value_leaf table f stopped]
    exact value_leaf (G := N.game) limit _ (state := (⟨(node, trail), valid⟩, records))
      (leaf_iff.mpr stopped)
  have includes (trail : N.Trail) (valid : N.Valid node trail)
      (path : ¬ N.Stray table belief node trail) {message : N.Message}
      (used : message.1 ∈ (table node (records (G.mover node)).own).support)
      (sends : D.Sends node (records (G.mover node)).own message.1) :=
    passage.included_read stopped ih valid path (fun who _ => idle who) likely sends (.inr used)
  rw [value_step legal' f (state := (node, _)) stopped]
  by_cases timed : node ∈ D.timed
  · refine (congrArg (fun records => reward limit f (⟨(node, trail), valid⟩, records))
      (load_same (idle _)).symm).trans ((reward_idle (place := ⟨(node, trail), valid⟩) legal timed
        (passage.settles _ path) records).trans ?_)
    rw [ite_eq_left (.inl first)]
    refine expect_congr_on_support fun action used => ?_
    by_cases passes : action = D.pass
    · subst passes
      rw [show D.hold D.pass = none from Deadlines.hold_eq_none.mpr rfl, D.move_pass timed,
        expect_pure]
      refine onward_none legal timed passage.settles used (fun trail valid path => ?_)
        N.patience trail valid path (by omega)
      by_cases fine : spared (G.mover node)
      · rw [exits _ fine, reward_gone legal (D.gone_fail timed)]
        refine Eq.trans ?_ (D.value_gone legal' (D.gone_fail timed) _).symm
        simp [lose]
      obtain ⟨entered, parent⟩ := D.fail_child timed
      refine (ih _ entered parent _ valid ?_ rfl _ (fun who => ?_) ?_).trans ?_
      · rintro (stray | ⟨-, -, seen | surprise⟩)
        · exact path (parent ▸ stray)
        · exact seen rfl
        · rw [parent] at surprise
          exact surprise ⟨_, (likely _).resolve_left fine, used⟩
      · by_cases acts : who = G.mover node
        · subst acts
          simp [lose]
        · simpa only [lose, Function.update_of_ne acts] using idle who
      · rw [lose, own_update]
        exact passage.likely_child stopped likely (D.pass_offered timed _) (.inr used)
          (child := (D.fail node, D.quiet node _)) (by
            rw [D.move_pass timed, PMF.mem_support_pure_iff])
      · rw [lose, own_update]
        rfl
    · rw [show D.hold action = some action from Deadlines.hold_eq_some.mpr ⟨rfl, passes⟩]
      have sends : D.Sends node (records (G.mover node)).own action :=
        ⟨legal' _ _ _ used, fun _ => passes⟩
      have sure : N.odds node (opening trail) (now trail) (N.patience + 1) = 1 := by
        rw [now_val valid, first]
        exact arrival_zero
      refine (onward_some legal timed sends (fun trail valid path =>
        includes trail valid path (message := (action, now _)) used sends) N.patience trail valid
          path (by omega) (loss := 0) (.inl sure)).trans ?_
      rw [sure]
      ring
  · refine (value_step (G := N.game) legal _ (state := (⟨(node, trail), valid⟩, records))
      fun leaf => stopped (leaf_iff.mp leaf)).trans ?_
    change expect (limit ⟨(node, trail), valid⟩ (records (G.mover node))) _ = _
    rw [passage.settles _ path, settle]
    simp only [carried_untimed timed, timed, ite_false]
    rw [expect_map]
    refine expect_congr_on_support fun action used => ?_
    exact (move_plain (place := ⟨(node, trail), valid⟩) timed records action).trans
      (includes trail valid path (message := (action, now trail)) used
        ⟨legal' _ _ _ used, fun inside => absurd inside timed⟩)

end Passage

end Network

end RecordGame

end Vegas
