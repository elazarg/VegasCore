module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.NormalRecall
public import Vegas.Game.OnePacket.Raw.AssessmentExtension

@[expose] public section

/-! # Every one-packet decision occurs in the raw ledger

A recall of the one-packet game is normal
(`Vegas.Ledger.MessageBounds.onePacket_history_info_normal`). So each of its decision
sites is the canonical image of a site of the raw ledger
(`Vegas.Ledger.MessageBounds.exists_raw_site_of_onePacket_site`).
-/

noncomputable section

namespace Vegas.Ledger.MessageBounds

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph) (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (builder : (reactiveApplication timeouts leaks).Builder)

/-- Every retained ledger decision has a raw decision whose normalization returns exactly the
same embedded information site. No reachability under an equilibrium profile is required. -/
theorem exists_raw_site_of_onePacket_site
    (who : Player)
    (sourceSite : ((bounds.onePacketMenu timeouts leaks).information initial horizon
      builder).InformationSite who) :
    ∃ rawSite : ((bounds.rawMenu timeouts leaks).information initial horizon
        builder).InformationSite who,
      (reactiveNormalization timeouts leaks).site (bounds.rawMenu timeouts leaks)
        (bounds.rawMenu_recall timeouts leaks) initial horizon builder who rawSite =
      (bounds.onePacketRestriction timeouts leaks initial horizon builder).site who
        sourceSite := by
  let rawSite := ((bounds.onePacketMenu_in_raw timeouts leaks).actionRestriction initial horizon
    builder).site who sourceSite
  exact ⟨rawSite, Subtype.ext
    (onePacket_site_info_normal bounds timeouts leaks initial horizon builder who sourceSite)⟩

end Vegas.Ledger.MessageBounds
