module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerBlockEffect
public import GameTheoryExtensions.Analysis.Protocol.DisclosureObstruction
public import GameTheoryExtensions.Protocol.ContinuationHorizon
public import GameTheory.Math.Probability.FiniteUniform
public import Vegas.Examples.CommitTimingInformationSource

@[expose] public section

/-! # A shared-payoff disclosure obstruction on the tick ledger

A sender knows a private bit. The recipient can submit one guess in the
second slot. Both parties are paid for a correct guess. A sender-authored
packet can disclose the bit before the guess. All requests, including
relays and other submissions, remain in the target menu.
-/

noncomputable section

namespace VegasExperiments.TickLedgerDisclosure

open TickLedger Interaction GameTheory GameTheory.Protocol ExecutionProtocol
  GameTheory.Math.Probability

abbrev sender : Bool := false
abbrev recipient : Bool := true

abbrev App := Bool × Bool
abbrev Body := Option Bool
abbrev World := TickLedger.State Bool Unit Unit Body App
abbrev Move := Request Bool Unit Bool
abbrev Packet := Envelope Bool Unit Body

/-- The ledger itself authenticates the author. Only the owner's own
submission can expose the private value in this ideal codec. -/
def encode : AdmissionCodec Bool Unit Bool Body App := fun app author _ input =>
  (app, match author with
    | .inl false => some app.1
    | .inl true => some input
    | .inr _ => none)

def accept (slot : Nat) (app : App) (packet : Packet) : Option App :=
  if slot = 1 ∧ packet.sender = .inl recipient then
    packet.payload.body.map fun guess => (app.1, guess == app.1)
  else none

def application : Contract Bool Unit Bool Body App where
  initial := (uniformLaw Bool).map (fun secret => (secret, false))
  encode := encode
  accept := accept
  advance := fun _ app => PMF.pure app

def routes : Transport Bool Unit Unit Body := fun _ => PMF.pure []
def watchers : Unit → WatcherView Bool Unit Unit Body → PMF Move := fun _ _ => PMF.pure .wait
def service : Service Bool Unit Unit Bool Body := cutoffService 2 2 3 none routes watchers

def ownView (app : App) (who : Bool) : Option Bool :=
  if who = sender then some app.1 else none

abbrev machine := protocol service application
abbrev model := information service application (fun _ => ()) ownView
abbrev memory := decisionRecall service application (fun _ => ()) ownView
abbrev horizon := bounded service application

def readout (history : machine.History) : Bool :=
  history.state.any fun state => state.app.2

def reward (correct : Bool) : ℝ :=
  if correct then 1 else 0

private theorem reward_bounded (correct : Bool) : |reward correct| ≤ 1 := by
  cases correct <;> norm_num [reward]

private theorem capacity : Fintype.card Bool + Fintype.card Unit ≤ 3 := by decide

private def requestedGuess : Move → Option Bool
  | .send _ guess => some guess
  | .wait | .relay _ => none

private theorem physical_slot (state next : World) (trace : machine.Trace (some state))
    (joint : Bool → Move) (ran : next ∈ (tick service application state joint).support) :
    ∃ packets : List Packet,
      next.app = (applyBlock application state.clock state.app packets).1 ∧
      next.chain.flatMap Block.transactions = state.chain.flatMap Block.transactions ++ packets ∧
      (∀ packet ∈ packets,
        (packet.sender = .inl sender → packet.payload.body = some state.app.1) ∧
        (packet.sender = .inl recipient →
          packet.payload.body = requestedGuess (joint recipient))) ∧
      ∀ who (fee : Nat) (input : Bool), joint who = .send fee input →
        ∃ packet ∈ packets, packet.sender = .inl who := by
  obtain ⟨closed, closedSupport, advanced⟩ := (PMF.mem_support_bind_iff _ _ _).mp ran
  obtain ⟨app, support, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp advanced
  have sameApp : app = closed.app := (PMF.mem_support_pure_iff _ _).mp support
  obtain ⟨submitted, sent, packets, effect, chain, origins⟩ :=
    cutoff_resolve_fresh_packets application 2 2 3 none routes watchers capacity
      state closed trace joint closedSupport
  have preserves : submitted.app = state.app := by
    apply service.submit_preserves application (fun world => world.app = state.app) _
      state joint rfl submitted sent
    intro world author request valid
    cases request with
    | wait | send => exact valid
    | relay => simp only [TickLedger.State.request]; split <;> exact valid
  refine ⟨packets, sameApp.trans (effect.trans (by rw [preserves])), chain, ?_, ?_⟩
  · intro packet member
    obtain ⟨entry, registered, fresh, envelope⟩ := origins packet member
    obtain ⟨before, author, known, fee, input, prior, authored, encoded, move⟩ :=
      service.newAdmission_encoding application id (fun _ _ _ _ => rfl)
        state submitted joint sent entry registered fresh
    rw [envelope] at authored encoded
    constructor
    · intro bySender
      have sentBy : author = .inl sender := authored.symm.trans bySender
      rw [encoded, sentBy]
      exact congrArg some (congrArg Prod.fst (show before = state.app from prior))
    · intro byRecipient
      have sentBy : author = .inl recipient := authored.symm.trans byRecipient
      rw [encoded, sentBy, move recipient sentBy]
      rfl
  · intro who fee input sends
    have published := cutoff_publishes_send (contract := application) 2 2 3 none routes watchers
      state _ joint who fee input sends trace capacity ran
    change ((.inl who, state.serial (.inl who)) : Id Bool Unit) ∈
      (closed.chain.flatMap Block.transactions).map Message.id at published
    rw [chain, List.map_append] at published
    rcases List.mem_append.mp published with old | new
    · obtain ⟨packet, recorded, identity⟩ := List.mem_map.mp old
      have auth := authenticated_trace service application trace state rfl
      obtain ⟨entry, enrolled, equality⟩ := auth.chain packet recorded
      have serial := auth.serial entry enrolled
      rw [equality, identity] at serial
      exact (Nat.lt_irrefl _ serial).elim
    · obtain ⟨packet, member, identity⟩ := List.mem_map.mp new
      exact ⟨packet, member, congrArg Prod.fst identity⟩

private theorem init_slot_unchanged (app : App) (packets : List Packet) :
    (applyBlock application 0 app packets).1 = app := by
  rw [applyBlock_filter_app application 0 app packets (fun _ => false) (fun _ => True)
    trivial (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => rfl), List.filter_false]
  rfl

private theorem first_slot_discloses (state next : World) (trace : machine.Trace (some state))
    (atStart : state.clock = 0) (joint : Bool → Move)
    (send : joint sender = .send 0 false)
    (ran : next ∈ (tick service application state joint).support) :
    next.clock = 1 ∧ next.app = state.app ∧
      ∃ packet ∈ next.chain.flatMap Block.transactions,
        packet.sender = .inl sender ∧ packet.payload.body = some next.app.1 := by
  obtain ⟨packets, effect, chain, bodies, included⟩ := physical_slot state next trace joint ran
  have unchanged := effect.trans (by rw [atStart, init_slot_unchanged])
  obtain ⟨packet, member, authentic⟩ := included sender 0 false send
  refine ⟨(tick_clock service application state next joint ran).trans (by rw [atStart]),
    unchanged, packet, ?_, authentic, ?_⟩
  · rw [chain]
    exact List.mem_append_right _ member
  · rw [unchanged]
    exact (bodies packet member).1 authentic

private theorem apply_guess_block (app : App) (packets : List Packet)
    (picked : Option Bool)
    (code : ∀ packet ∈ packets, packet.sender = .inl recipient → packet.payload.body = picked)
    (hasGuess : picked ≠ none → ∃ packet ∈ packets, packet.sender = .inl recipient) :
    (applyBlock application 1 app packets).1 =
      (app.1, picked.elim app.2 fun guess => guess == app.1) := by
  let keep (packet : Packet) := decide (packet.sender = .inl recipient)
  rw [applyBlock_filter_app application 1 app packets keep (fun _ => True)
    trivial (fun _ _ _ _ _ => trivial) (by
      intro state _ packet _ ignore
      have other : packet.sender ≠ .inl recipient := of_decide_eq_false ignore
      simp only [application, accept, true_and, ite_eq_right other])]
  have only (packet : Packet) (member : packet ∈ packets.filter keep) :
      packet.sender = .inl recipient ∧ packet.payload.body = picked := by
    have selected : packet.sender = .inl recipient :=
      of_decide_eq_true (List.mem_filter.mp member).2
    exact ⟨selected, code packet (List.mem_filter.mp member).1 selected⟩
  have exactFold (traffic : List Packet) (subset : traffic ⊆ packets.filter keep)
      (current : App) :
      (traffic.foldl (fun state packet => (application.accept 1 state packet).getD state)
        current) =
      (current.1, if traffic.isEmpty then current.2
        else picked.elim current.2 fun guess => guess == current.1) := by
    induction traffic generalizing current with
    | nil => rfl
    | cons packet rest induction =>
        obtain ⟨whose, encoded⟩ := only packet (subset (List.mem_cons_self ..))
        rw [List.foldl_cons, induction (fun later member => subset (List.mem_cons_of_mem _ member))]
        have accepts : application.accept 1 current packet =
            picked.map fun guess => (current.1, guess == current.1) := by
          simp [application, accept, whose, encoded]
        rw [accepts]
        cases picked <;> cases rest <;> rfl
  have entered : (packets.filter keep).isEmpty = true → picked = none := by
    intro empty
    by_contra has
    obtain ⟨packet, present, chosen⟩ := hasGuess has
    have member : packet ∈ packets.filter keep :=
      List.mem_filter.mpr ⟨present, decide_eq_true chosen⟩
    rw [List.isEmpty_iff.mp empty] at member
    cases member
  rw [applyBlock_app, exactFold _ (fun _ member => member)]
  cases empty : (packets.filter keep).isEmpty
  · rfl
  · rw [entered empty]
    rfl

private theorem reply_slot (state next : World) (trace : machine.Trace (some state))
    (reply : state.clock = 1) (uncharged : state.app.2 = false)
    (joint : Bool → Move) (ran : next ∈ (tick service application state joint).support) :
    next.app.2 = (requestedGuess (joint recipient)).any (· == state.app.1) := by
  obtain ⟨packets, effect, _, body, included⟩ := physical_slot state next trace joint ran
  rw [effect, reply, apply_guess_block _ _ (requestedGuess (joint recipient))
    (fun packet member => (body packet member).2) ?_]
  · cases joint recipient <;> simp [requestedGuess, uncharged]
  · intro planned
    cases sends : joint recipient with
    | wait | relay => exact (planned (by rw [sends]; rfl)).elim
    | send fee bit => exact included recipient fee bit sends

private theorem zero_clock_initial :
    ∀ {current : machine.State}, (trace : machine.Trace current) →
      ∀ world : World, current = some world → world.clock = 0 →
        ∃ secret : Bool, world = State.start (secret, false) := by
  intro current trace
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal realized _ =>
      intro world reached clock
      subst after
      cases before with
      | none =>
          obtain ⟨initial, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
          obtain ⟨secret, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
          exact ⟨secret, (Option.some.inj same).symm⟩
      | some previous =>
          obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
          cases Option.some.inj same
          have after := tick_clock service application previous _ _ stepped
          omega

private theorem reply_history :
    ∀ {current : machine.State}, (trace : machine.Trace current) →
      ∀ world : World, current = some world → world.clock = 1 →
        world.app.2 = false ∧
        ∀ packet ∈ world.chain.flatMap Block.transactions,
          packet.sender = .inl sender → packet.payload.body = some world.app.1 := by
  intro current trace
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal realized _ =>
      intro world reached clock
      subst after
      cases before with
      | none =>
          obtain ⟨initial, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
          cases Option.some.inj same
          cases clock
      | some previous =>
          obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff _ _ _).mp realized
          cases Option.some.inj same
          let requests (who : Bool) := (joint who).getD Request.wait
          have advanced := tick_clock service application previous _ requests stepped
          have earlier : previous.clock = 0 := by omega
          obtain ⟨secret, atStart⟩ := zero_clock_initial prior previous rfl earlier
          obtain ⟨packets, effect, chain, bodies, _⟩ :=
            physical_slot previous _ prior requests stepped
          have sameApp := effect.trans (by rw [earlier, init_slot_unchanged, atStart])
          refine ⟨congrArg Prod.snd sameApp, ?_⟩
          intro packet published owner
          rw [chain, atStart] at published
          change packet ∈ packets at published
          have reveals := (bodies packet published).1 owner
          rw [atStart] at reveals
          simpa only [sameApp] using reveals

private theorem running_has_menu (world : World) (trace : machine.Trace (some world))
    (running : world.clock < service.settle) (who : Bool) (move : Move) :
    some move ∈ model.menu who (model.infoOf who trace) :=
  (model.menu_adequate who trace _).mpr ⟨running, trivial⟩

private def broadcasting : model.BehavioralPolicy sender := by
  intro info
  by_cases running : info.1.any (fun view => view.clock < service.settle) = true
  · exact PMF.pure ⟨some (.send 0 false), running.symm⟩
  · exact PMF.pure ⟨none, (Bool.eq_false_of_not_eq_true running).symm⟩

private theorem broadcasting_active (world : World) (trace : machine.Trace (some world))
    (running : world.clock < service.settle) :
    (broadcasting (model.infoOf sender trace)).map (fun choice => choice.1.getD .wait) =
      PMF.pure (.send 0 false) := by
  have seen := current_view service application (fun _ => ()) ownView sender trace
  have acts : ((model.infoOf sender trace).1.any (fun view => view.clock < service.settle)) =
      true := by
    rw [show (model.infoOf sender trace).1 =
      localView service application (fun _ => ()) ownView sender (some world) from seen]
    exact decide_eq_true running
  simp only [broadcasting, dite_eq_left acts, PMF.pure_map]
  rfl

private theorem initialized (profile : Profile model.behavioralSignature)
    (history : machine.History) (reached : history ∈ (model.runBehavioral profile 1).support) :
    ∃ secret : Bool, history.state = some (State.start (secret, false)) := by
  change history ∈ (model.runBehavioralFrom profile 1 machine.initHistory).support at reached
  rw [model.runBehavioralFrom_succ_of_not_terminal profile 0 (by exact not_false),
    PMF.mem_support_bind_iff] at reached
  obtain ⟨draw, _, stepped⟩ := reached
  rw [PMF.mem_support_bindOnSupport_iff] at stepped
  obtain ⟨target, moved, reached⟩ := stepped
  change history ∈ (PMF.pure _).support at reached
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
  change target ∈ (application.initial.map (some ∘ State.start)).support at moved
  obtain ⟨app, drawn, same⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
  obtain ⟨secret, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
  exact ⟨secret, same.symm⟩

private theorem disclosed_before_reply (profile : Profile model.behavioralSignature)
    (history : machine.History)
    (reached : history ∈ (model.runBehavioral (Profile.update profile sender broadcasting)
      2).support) :
    ∃ world : World, history.state = some world ∧ world.clock = 1 ∧
      ∃ packet ∈ world.chain.flatMap Block.transactions,
        packet.sender = .inl sender ∧ packet.payload.body = some world.app.1 := by
  let deviated := Profile.update (sig := model.behavioralSignature) profile sender broadcasting
  change history ∈ (model.runBehavioralFrom deviated (1 + 1) machine.initHistory).support
    at reached
  rw [model.runBehavioralFrom_add, PMF.mem_support_bind_iff] at reached
  obtain ⟨prior, priorSupport, stepped⟩ := reached
  obtain ⟨secret, start⟩ := initialized deviated prior priorSupport
  rcases prior with ⟨state, trace⟩
  change state = some (State.start (secret, false)) at start
  subst state
  let world : World := State.start (secret, false)
  let laws (who : Bool) :=
    (deviated who (model.infoOf who trace)).map (fun choice => choice.1.getD Request.wait)
  have step := behavioral_tick_bind service application (fun _ => ()) ownView deviated
    world trace (by change 0 < 2; decide : world.clock < service.settle) PMF.pure
  have projected : history.state ∈
      ((model.runBehavioralFrom deviated 1 ⟨some world, trace⟩).bind
        (fun hist => PMF.pure hist.state)).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨history, stepped,
      (PMF.mem_support_pure_iff _ _).mpr rfl⟩
  rw [step, PMF.mem_support_bind_iff] at projected
  obtain ⟨joint, sampled, physical⟩ := projected
  obtain ⟨next, ran, state⟩ := (PMF.mem_support_bind_iff _ _ _).mp physical
  have sends : joint sender = .send 0 false := by
    have draw : joint sender ∈ (laws sender).support := by
      rw [← independentProduct_map_eval laws sender]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨joint, sampled, rfl⟩
    have law : laws sender = PMF.pure (.send 0 false) := by
      change (deviated sender (model.infoOf sender trace)).map _ = _
      rw [show deviated sender = broadcasting from Profile.update_same _ _ _]
      exact broadcasting_active world trace (by change 0 < 2; decide)
    rwa [law, PMF.mem_support_pure_iff] at draw
  obtain ⟨clock, _, certificate⟩ :=
    first_slot_discloses world next trace rfl joint sends ran
  exact ⟨next, (PMF.mem_support_pure_iff _ _).mp state, clock, certificate⟩

private def correctGuess (secret : Bool) (move : Move) : Bool :=
  (requestedGuess move).any (· == secret)

private theorem readout_from_reply (profile : Profile model.behavioralSignature)
    (world : World) (trace : machine.Trace (some world)) (clock : world.clock = 1)
    (unscored : world.app.2 = false) :
    ((model.runBehavioralTerminalFrom horizon.wellFoundedHistories profile
      ⟨some world, trace⟩).map readout) =
      (profile recipient (model.infoOf recipient trace)).map
        (fun choice => correctGuess world.app.1 (choice.1.getD .wait)) := by
  have running : world.clock < service.settle := by rw [clock]; decide
  have remains : service.settle + 1 - trace.length = 1 := by
    rw [trace_clock service application trace]
    change 3 - (world.clock + 1) = 1
    omega
  rw [model.runBehavioralTerminalFrom_eq_remaining horizon.wellFoundedHistories profile horizon]
  change ((model.runBehavioralFrom profile (service.settle + 1 - trace.length)
    ⟨some world, trace⟩).map readout) = _
  rw [remains, ← PMF.bind_pure_comp]
  let read (state : machine.State) := PMF.pure (state.any (·.app.2))
  change ((model.runBehavioralFrom profile 1 ⟨some world, trace⟩).bind
    (fun history => read history.state)) = _
  rw [behavioral_tick_bind service application (fun _ => ()) ownView profile world trace
    running read]
  let laws (who : Bool) : PMF Move :=
    (profile who (model.infoOf who trace)).map (fun choice => choice.1.getD Request.wait)
  change (independentProduct laws).bind (fun joint =>
    (tick service application world joint).bind (fun next => PMF.pure next.app.2)) = _
  calc
    _ = (independentProduct laws).bind (fun joint =>
        PMF.pure (correctGuess world.app.1 (joint recipient))) := by
      apply bind_congr_on_support _
      intro joint _
      rw [← PMF.bind_const (tick service application world joint)
        (PMF.pure (correctGuess world.app.1 (joint recipient)))]
      exact bind_congr_on_support _ fun next ran =>
        congrArg PMF.pure (reply_slot world next trace clock unscored joint ran)
    _ = (laws recipient).map (correctGuess world.app.1) := by
      change (independentProduct laws).bind
        (PMF.pure ∘ correctGuess world.app.1 ∘ fun joint => joint recipient) = _
      rw [PMF.bind_pure_comp, ← PMF.map_comp, independentProduct_map_eval]
    _ = _ := by rw [PMF.map_comp]; rfl

private theorem certification_guarantees_reward
    (world : World) (trace : machine.Trace (some world)) (clock : world.clock = 1)
    (packet : Packet) (seen : packet ∈ world.chain.flatMap Block.transactions)
    (authored : packet.sender = .inl sender) (body : packet.payload.body = some world.app.1) :
    ∃ site : model.InformationSite recipient,
      model.infoOf recipient trace = site.1 ∧
      Nonempty (model.ObservedPayoffChoice horizon.wellFoundedHistories
        (reward ∘ readout) 1 recipient site) := by
  let root : machine.History := ⟨some world, trace⟩
  let secret := world.app.1
  have running : world.clock < service.settle := by rw [clock]; decide
  let site := model.informationSite recipient root (.send 0 secret)
    (Nat.not_le_of_lt running)
    (running_has_menu world trace running recipient (.send 0 secret))
  let score (choice : model.Choice recipient site.1) :=
    reward (correctGuess secret (choice.1.getD .wait))
  let chosen : model.Choice recipient site.1 :=
    ⟨some (.send 0 secret), running_has_menu world trace running recipient _⟩
  refine ⟨site, rfl, ⟨⟨score, chosen, ?_, ?_⟩⟩⟩
  · change reward ((some secret).any (· == secret)) = 1
    simp [reward]
  · intro profile h
    have shared : (model.infoOf recipient h.1.trace).1 = (model.infoOf recipient trace).1 :=
      congrArg Prod.fst h.2
    have visible : localView service application (fun _ => ()) ownView recipient h.1.state =
        localView service application (fun _ => ()) ownView recipient (some world) :=
      (current_view service application _ _ _ h.1.trace).symm.trans
        (shared.trans (current_view service application _ _ _ trace))
    rcases h with ⟨⟨current, prior⟩, same⟩
    cases current with
    | none => cases visible
    | some actual =>
        have localEq := Option.some.inj visible
        have time : actual.clock = 1 := (congrArg PlayerView.clock localEq).trans clock
        have sameChain : actual.chain = world.chain := congrArg PlayerView.chain localEq
        have inChain : packet ∈ actual.chain.flatMap Block.transactions := by
          rwa [sameChain]
        obtain ⟨unscored, observed⟩ := reply_history prior actual rfl time
        have bit : actual.app.1 = secret :=
          Option.some.inj ((observed packet inChain authored).symm.trans body)
        let scoreAt (info : model.InfoState recipient) :=
          expect (profile recipient info) (fun choice => reward (correctGuess secret
            (choice.1.getD .wait)))
        calc
          _ = scoreAt (model.infoOf recipient prior) := by
            rw [← expect_map, readout_from_reply profile actual prior time unscored,
              expect_map, bit]
            rfl
          _ = scoreAt site.1 := congrArg scoreAt same
          _ = _ := rfl

private theorem fair_reward : expect (uniformLaw Bool) reward = 1 / 2 := by
  norm_num [expect_eq_sum, Fintype.sum_bool, ENNReal.toReal_inv, reward]

/-- On the actual local-view tick ledger, every assessment realizing a fair
guess law fails sequential equilibrium. The sender can post the true bit
before the paid guess, and both parties benefit when the guess is correct. -/
theorem no_sequential_fair_forecast :
    IsEmpty (model.SequentialImplementation horizon.wellFoundedHistories readout memory
      (fun result _ => reward result) (uniformLaw Bool)) := by
  apply model.no_sequential_implementation_of_disclosure readout reward 1 reward_bounded
    memory horizon sender recipient (by decide) (uniformLaw Bool) 1
    (by rw [fair_reward]; norm_num) 2
  intro profile
  refine ⟨broadcasting, ?_⟩
  intro history reached
  obtain ⟨world, state, clock, packet, seen, authored, body⟩ :=
    disclosed_before_reply profile history reached
  rcases history with ⟨actual, trace⟩
  change actual = some world at state
  subst actual
  exact certification_guarantees_reward world trace clock packet seen authored body

section Source

open Vegas.Examples.CommitTimingInformation

/-- The two players receive the same reward for the guess in the intended
source game. The parameter is private when that guess is bound. -/
def sourceGuess (history : setup.intendedProtocol.History) : Bool :=
  decide (honestPayoff alice history = 1)

private theorem sourceGuess_reward (history : setup.intendedProtocol.History) :
    reward (sourceGuess history) = honestPayoff alice history := by
  unfold sourceGuess honestPayoff
  cases value : setup.protocolReadout history.state with
  | none => norm_num [reward]
  | some terminal =>
      cases publication : terminal.state.get alicePublication with
      | failure => norm_num [utility, publication, reward]
      | success guess =>
          by_cases correct : guess = terminalParameter terminal <;>
            norm_num [utility, publication, correct, reward]

/-- The intended typed source has an SE inducing the fair guess law when
both players are paid for a correct guess. -/
theorem source_sequential_fair_forecast :
    Nonempty (setup.intendedModel.SequentialImplementation
      setup.intended_bounded.wellFoundedHistories sourceGuess honest_decisionRecall
      (fun result _ => reward result) (uniformLaw Bool)) := by
  let payoff (_ : Vegas.Examples.CommitTimingInformation.Player) := honestPayoff alice
  have : Finite setup.intendedProtocol.History := setup.intended_finite_history finiteBindingTypes
  obtain ⟨assessment, rational, consistent⟩ :=
    setup.intendedModel.exists_sequentialEquilibrium honest_decisionRecall honestFallback
      payoff setup.intended_bounded.wellFoundedHistories
  let law := (setup.intendedModel.runBehavioralTerminalFrom
    setup.intended_bounded.wellFoundedHistories assessment.strategy
    setup.intendedProtocol.initHistory).map sourceGuess
  have half : expect law reward = 1 / 2 := by
    dsimp only [law]
    rw [expect_map]
    simpa only [Function.comp_apply, sourceGuess_reward, Function.comp_def]
      using honest_alice_value assessment.strategy
  have total : (law true).toReal + (law false).toReal = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using pmf_weight_tsum_one law
  have success : (law true).toReal = 1 / 2 := by
    simpa [expect_eq_sum, Fintype.sum_bool, reward] using half
  refine ⟨⟨assessment, ?_, ⟨?_, consistent⟩⟩⟩
  · change law = uniformLaw Bool
    apply pmf_ext_toReal
    intro bit
    cases bit <;> norm_num [ENNReal.toReal_inv] <;> linarith
  · change assessment.IsSequentiallyRational setup.intended_bounded.wellFoundedHistories
      (fun _ history => reward (sourceGuess history))
    have same : (fun (_ : Vegas.Examples.CommitTimingInformation.Player)
        (history : setup.intendedProtocol.History) => reward (sourceGuess history)) = payoff :=
      funext fun _ => funext sourceGuess_reward
    rwa [same]

end Source

end VegasExperiments.TickLedgerDisclosure
