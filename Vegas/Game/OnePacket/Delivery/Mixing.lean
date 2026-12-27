module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Waiting
public import Vegas.Game.RecordForm.ProgramOutlineWeights

@[expose] public section

/-! # What the delivery forgets

A record fits many plays of the program. When the delivery goes on, the next record fits other
plays, and their weights come from the plays before (`Vegas.delivery_mixes`). If the program makes a
step in which nobody leaves, then every play brings its whole weight. If a player leaves, then what
it knew is forgotten, and the other plays keep their proportions.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime
open scoped ENNReal

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {x x' y : (setup.offeredProtocol omits).History} {who : Player}
  {d : DeliveryRecord setup timeouts leaks}
  {p : Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks)}
  {back : (setup.offeredProtocol omits).History → (setup.offeredProtocol omits).History}
  {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}

local notation "D" => delivery O timeouts leaks bounds horizon scheduler
local notation "M" => setup.offeredModel omits

section Weights

variable (program : (i : Player) → (setup.offeredModel omits).BehavioralPolicy i) {rest : ℝ≥0∞}

/-- A step of the program carries the weight along. -/
theorem delivery_flows (possible : (D).Possible x' d (.moves next))
    (same : O.outline.spot x' = O.outline.spot x)
    (place : (D).Spot × DeliveryRecord setup timeouts leaks) :
    (M).historyReachWeight program x * (D).flow program rest d x place (.moves next) =
      ∑' y, {y | O.Moves x y ∧ ((D).spot y, next y) = place}.indicator
        ((M).historyReachWeight program) y := by
  classical
  have rests := delivery_rests
    (delivery_fits_spot same (delivery_fits (bounds := bounds) possible.1.choose_spec.1))
  cases turn : d.turn with
  | none =>
      have chance := O.outline.isChance same (delivery_chance turn possible)
      simp only [Delivery.flow, show (D).turn d = none from turn, Option.elim_none]
      refine (congrArg ((M).historyReachWeight program x * ·) (PMF.map_apply _ _ _)).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [Set.indicator_apply]
      have carried := O.weight_mul_chance program chance rests y
      split_ifs with here member member
      · exact carried.trans (ite_eq_left member.1)
      · exact carried.trans (ite_eq_right fun moves => member ⟨moves, here.symm⟩)
      · exact (here member.2.symm).elim
      · exact mul_zero _
  | some i =>
      obtain ⟨h, placed, _⟩ := possible.1
      have acts := O.outline.active same (delivery_acting ⟨placed, turn⟩).2.2.2
      simp only [Delivery.flow, show (D).turn d = some i from turn, Option.elim_some,
        Delivery.sending]
      have inner (choice : (M).Choice i ((M).infoOf i x.trace)) :
          (if (D).omission i ((M).infoOf i x.trace) = some choice then 0 else
            program i ((M).infoOf i x.trace) choice * ((D).advance x
              ((setup.offeredProtocol omits).singletonJoint i choice.1)).map
                (fun y => ((D).spot y, next y)) place) =
          ∑' y, if place = ((D).spot y, next y) then
            (if O.omission i ((M).infoOf i x.trace) = some choice then 0 else
              program i ((M).infoOf i x.trace) choice * O.outline.advance x
                ((setup.offeredProtocol omits).singletonJoint i choice.1) y) else 0 := by
        by_cases omitted : O.omission i ((M).infoOf i x.trace) = some choice
        · rw [ite_eq_left (show (D).omission i _ = some choice from omitted)]
          simp only [ite_eq_left omitted, ite_self, tsum_zero]
        · rw [ite_eq_right (show ¬ (D).omission i _ = some choice from omitted)]
          refine (congrArg (program i ((M).infoOf i x.trace) choice * ·)
            (PMF.map_apply _ _ _)).trans ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [ite_eq_right omitted, mul_ite, mul_zero]
          split_ifs <;> rfl
      refine (congrArg ((M).historyReachWeight program x * ·) (tsum_congr inner)).trans ?_
      rw [tsum_comm, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun y => ?_
      rw [Set.indicator_apply]
      by_cases here : place = ((D).spot y, next y)
      · simp only [ite_eq_left here]
        exact (O.weight_mul_choices program acts y).trans
          (if_congr (and_iff_left here.symm).symm rfl rfl)
      · simp only [ite_eq_right here, tsum_zero, mul_zero]
        exact (ite_eq_right fun member => here member.2.symm).symm

/-- **When the program goes on**, every play brings its whole weight, or nothing. -/
private theorem mixes_moves
    (occurs : ∀ x, (D).Fits x d → ∃ x', (D).Possible x' d (.moves next) ∧
      O.outline.spot x' = O.outline.spot x)
    (d' : DeliveryRecord setup timeouts leaks) :
    ∃ share, ∀ y, (D).Fits y d' → ∑' x, {x | (D).Fits x d}.indicator (fun x =>
      (M).historyReachWeight program x *
        (D).flow program rest d x ((D).spot y, d') (.moves next)) x =
          (D).reach program ((D).spot y) * share := by
  classical
  have rests (x : (setup.offeredProtocol omits).History) (fits : x ∈ {x | (D).Fits x d}) :
      ¬ O.outline.skips x := delivery_rests (show (D).Fits x d from fits)
  have collected (y : (setup.offeredProtocol omits).History) :
      ∑' x, {x | (D).Fits x d}.indicator (fun x => (M).historyReachWeight program x *
        (D).flow program rest d x ((D).spot y, d') (.moves next)) x =
      ∑' z, {z | (∃ x ∈ {x | (D).Fits x d}, O.Moves x z) ∧
        z ∈ {z | ((D).spot z, next z) = ((D).spot y, d')}}.indicator
          ((M).historyReachWeight program) z := by
    rw [← O.tsum_moves rests]
    refine tsum_congr fun x => ?_
    by_cases fits : x ∈ {x | (D).Fits x d}
    · rw [Set.indicator_of_mem fits, Set.indicator_of_mem fits]
      obtain ⟨_, possible, same⟩ := occurs x fits
      exact delivery_flows program possible same _
    · rw [Set.indicator_of_notMem fits, Set.indicator_of_notMem fits]
  by_cases found : ∃ x z, (D).Fits x d ∧ O.Moves x z ∧ next z = d'
  · obtain ⟨x₀, z₀, fits₀, moves₀, rfl⟩ := found
    refine ⟨1, fun y fits => ?_⟩
    refine (collected y).trans (Eq.trans ?_ (mul_one _).symm)
    refine tsum_congr fun z => congrFun (congrArg (Set.indicator · _) ?_) z
    ext z
    refine ⟨fun member => congrArg Prod.fst member.2, fun same => ?_⟩
    obtain ⟨_, possible, spot⟩ := occurs x₀ fits₀
    obtain ⟨here, x', fits', moves'⟩ := delivery_reached possible spot fits₀ moves₀.1
      (delivery_fits_spot (Eq.symm same) fits)
    exact ⟨⟨x', fits', moves'⟩, Prod.ext same here⟩
  · refine ⟨0, fun y _ => ?_⟩
    refine (collected y).trans (Eq.trans ?_ (mul_zero _).symm)
    refine tsum_eq_zero_iff.mpr fun z => Set.indicator_of_notMem (fun member => found ?_) _
    obtain ⟨⟨x', fits', moves'⟩, same⟩ := member
    exact ⟨x', z, fits', moves', congrArg Prod.snd same⟩

open Classical in
/-- **When a player leaves**, the plays keep their proportions. -/
private theorem mixes_drops
    (mixed : ∀ i (site : (M).InformationSite i), FullSupport (program i site.1))
    (possible : (D).Possible x d (.drops back next)) (whole : d.waited = [] → rest = 1)
    (d' : DeliveryRecord setup timeouts leaks) :
    ∃ share, ∀ y, (D).Fits y d' → ∑' x, {x | (D).Fits x d}.indicator (fun x =>
      (M).historyReachWeight program x *
        (D).flow program rest d x ((D).spot y, d') (.drops back next)) x =
          (D).reach program ((D).spot y) * share := by
  rcases possible_shape possible with ⟨_, same⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ |
    ⟨_, _, _, _, same⟩ | ⟨may, r, who, renews, acts, same⟩
  · cases same
  · cases same
  · split_ifs at same
  · cases same
  cases same
  let start : Set (setup.offeredProtocol omits).History :=
    {z | ¬ O.outline.skips z ∧ shown setup z.state = d.shown}
  let omitting (info : (M).InfoState who) : ℝ≥0∞ :=
    Delivery.omits (O.omission who info) (program who info)
  let sends (info : (M).InfoState who) : ℝ≥0∞ :=
    if d.Sent then 1 - omitting info else
      Delivery.unsent rest (d.late.elim 0 fun _ => omitting info)
  have collected (place : (D).Spot × DeliveryRecord setup timeouts leaks) :
      ∑' x, {x | (D).Fits x d}.indicator (fun x => (M).historyReachWeight program x *
        (D).flow program rest d x place (.drops (fun x => O.left (if d.Sent then O.before x else x))
          (reaching r))) x =
      ∑' z, {z | z ∈ start ∧ ((D).spot (O.left z), reaching r (O.left z)) = place}.indicator
        (fun z => (M).historyReachWeight program z * sends ((M).infoOf who z.trace)) z := by
    by_cases sent : d.Sent
    · obtain rfl := whole (DeliveryRecord.waited_eq_nil (Or.inl sent))
      have before {z : (setup.offeredProtocol omits).History}
          (member : z ∈ {z | z ∈ start ∧ ((D).spot (O.left z), reaching r (O.left z)) = place}) :
          (M).historyReachWeight program z * sends ((M).infoOf who z.trace) =
            ∑' y, {y | O.Moves z y ∧ y ∈ Set.univ}.indicator
              ((M).historyReachWeight program) y := by
        simp only [sends, ite_eq_left sent, omitting, Set.mem_univ, and_true]
        exact (O.tsum_stays program (acts _ member.1.2)).symm
      rw [show (∑' z, {z | z ∈ start ∧ _}.indicator (fun z => (M).historyReachWeight program z *
          sends ((M).infoOf who z.trace)) z) = ∑' z, {z | z ∈ start ∧ ((D).spot (O.left z),
            reaching r (O.left z)) = place}.indicator (fun z => ∑' y,
              {y | O.Moves z y ∧ y ∈ Set.univ}.indicator ((M).historyReachWeight program) y) z from
        tsum_congr fun z => congrFun (Set.indicator_congr fun z member => before member) z,
        O.tsum_moves fun z (member : z ∈ start ∧ _) => member.1.1]
      refine tsum_congr fun z => ?_
      by_cases fits : (D).Fits z d
      · obtain ⟨reached, rests, shows, here⟩ := fits
        have moves := (ite_eq_left sent).mp here
        rw [Set.indicator_of_mem (show z ∈ {z | (D).Fits z d} from ⟨reached, rests, shows, here⟩)]
        simp only [Delivery.flow, ite_eq_left sent, O.before_eq rests moves, Delivery.unsent,
          tsub_self, zero_mul, add_zero, mul_ite, mul_one, mul_zero]
        rw [Set.indicator_apply]
        refine if_congr
          ⟨fun same => ⟨⟨reached, ⟨⟨rests, shows⟩, same⟩, moves⟩, trivial⟩, ?_⟩ rfl rfl
        rintro ⟨⟨other, ⟨⟨rests', _⟩, same⟩, moves'⟩, _⟩
        exact (Outline.Onward.unique rests' rests moves'.1 moves.1) ▸ same
      · rw [Set.indicator_of_notMem fits, Set.indicator_of_notMem]
        rintro ⟨⟨reached, ⟨⟨rests, shows⟩, _⟩, moves⟩, _⟩
        exact fits ⟨reached, rests, shows, (ite_eq_left sent).mpr moves⟩
    · refine tsum_congr fun z => ?_
      have fits_iff : (D).Fits z d ↔ z ∈ start := by
        constructor
        · rintro ⟨reached, rests, shows, here⟩
          exact (ite_eq_right sent).mp here ▸ ⟨rests, shows⟩
        · exact fun ⟨rests, shows⟩ => ⟨z, rests, shows, (ite_eq_right sent).mpr rfl⟩
      by_cases member : z ∈ start
      · rw [Set.indicator_of_mem (fits_iff.mpr member), Set.indicator_apply]
        simp only [Delivery.flow, ite_eq_right sent, mul_ite, mul_zero]
        refine if_congr (and_iff_right member).symm ?_ rfl
        refine congrArg _ ?_
        simp only [sends, ite_eq_right sent, Delivery.omitted, show (D).late d = d.late from rfl]
        cases late : d.late with
        | none => rfl
        | some i =>
            obtain ⟨h, placed, _⟩ := possible.1
            obtain ⟨reached, rests, shows, here⟩ := delivery_fits placed
            obtain rfl := (ite_eq_right sent).mp here
            obtain rfl := setup.protocol_singleMover (.values setup.program) _
              (delivery_late_acts placed late shows) (acts _ shows)
            rfl
      · rw [Set.indicator_of_notMem (mt fits_iff.mp member),
          Set.indicator_of_notMem fun (both : z ∈ start ∧ _) => member both.1]
  by_cases found : ∃ z ∈ start, reaching r (O.left z) = d'
  · obtain ⟨z₀, ⟨rests₀, shows₀⟩, rfl⟩ := found
    have acts₀ := acts _ shows₀
    obtain ⟨share, shares⟩ := O.exists_share program may mixed acts₀ fun info =>
      if ∃ z ∈ start, (M).infoOf who z.trace = info then sends info else 0
    refine ⟨share, fun y fits => ?_⟩
    refine (collected _).trans ?_
    obtain ⟨y, _, shows, after⟩ := fits
    obtain rfl := (ite_eq_right (renews.reaching_new shows₀ (O.onward_left may acts₀)).1).mp after
    rw [renews.shown_reaching] at shows
    refine Eq.trans (tsum_congr fun z => ?_) (shares _ (shown_eq_iff.mp shows).1)
    rw [Set.indicator_apply, Set.indicator_apply]
    by_cases spot : O.outline.spot (O.left z) = O.outline.spot y
    · by_cases member : z ∈ start
      · have shown_ : shown setup (O.left z).state = shown setup y.state :=
          O.shown_eq spot
        rw [ite_eq_left ⟨member, Prod.ext spot (by simp only [reaching, shown_, shows])⟩,
          ite_eq_left ⟨(shown_eq_iff.mp (member.2.trans shows₀.symm)).1, spot⟩,
          ite_eq_left ⟨z, member, rfl⟩]
      · rw [ite_eq_right fun both => member both.1]
        split_ifs with both known
        · obtain ⟨other, ⟨_, shows'⟩, same⟩ := known
          have same := (setup.offered_info who other.trace).symm.trans
            (same.trans (setup.offered_info who z.trace))
          have shown_ := (shown_of_active (acts _ shows') same.symm).trans shows'
          exact (member ⟨O.rests_of_active (acts _ shown_), shown_⟩).elim
        · exact (mul_zero _).symm
        · rfl
    · rw [ite_eq_right fun both => spot (congrArg Prod.fst both.2),
        ite_eq_right fun both => spot both.2]
  · refine ⟨0, fun y _ => ?_⟩
    refine (collected _).trans (Eq.trans ?_ (mul_zero _).symm)
    exact tsum_eq_zero_iff.mpr fun z => Set.indicator_of_notMem
      (fun (both : z ∈ start ∧ _) => found ⟨z, both.1, congrArg Prod.snd both.2⟩) _

/-- **The delivery forgets only what is independent of what it keeps.** So the plays of the program
that fit the next record have the proportions that they have in the program. -/
theorem delivery_mixes
    (mixed : ∀ i (site : (M).InformationSite i), FullSupport (program i site.1))
    (possible : (D).Possible x d p)
    (occurs : ∀ x, (D).Fits x d → ∃ x', (D).Possible x' d p ∧
      O.outline.spot x' = O.outline.spot x) (moves : ∀ next, p ≠ .stays next)
    (whole : d.waited = [] → rest = 1) (d' : DeliveryRecord setup timeouts leaks) :
    ∃ share, ∀ y, (D).Fits y d' → ∑' x, {x | (D).Fits x d}.indicator (fun x =>
      (M).historyReachWeight program x * (D).flow program rest d x ((D).spot y, d') p) x =
        (D).reach program ((D).spot y) * share := by
  cases p with
  | fails => exact ⟨0, fun y _ => by simp [Delivery.flow]⟩
  | stays next => exact (moves next rfl).elim
  | moves next => exact mixes_moves program occurs d'
  | drops back next => exact mixes_drops program mixed possible whole d'

end Weights

end Vegas
