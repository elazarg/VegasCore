module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Packet.Evidence
public import Interaction.Packet.Publication
public import Interaction.Packet.Allocation
public import Interaction.Packet.LatestInclusion
public import Interaction.Packet.Identity
public import Interaction.Packet.Receipts
public import Interaction.Packet.ReceiptIdentity
public import Interaction.Packet.OwnerSelection
public import Interaction.Packet.Monitoring
public import Interaction.Packet.PendingResult

/-! # The life of a packet

A packet has one author and one identifier, is included at most once and gets one receipt.
-/
