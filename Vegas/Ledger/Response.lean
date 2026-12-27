module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.ActivationRecall
public import Vegas.Ledger.Response.AuthenticatedPacket
public import Vegas.Ledger.Response.BoundedCanonicalSlot
public import Vegas.Ledger.Response.CandidateBudget
public import Vegas.Ledger.Response.CanonicalDecision
public import Vegas.Ledger.Response.CanonicalResolution
public import Vegas.Ledger.Response.CanonicalTransmission
public import Vegas.Ledger.Response.CertifiedBinding
public import Vegas.Ledger.Response.CompiledResolution
public import Vegas.Ledger.Response.Decision
public import Vegas.Ledger.Response.DecisionFacts
public import Vegas.Ledger.Response.CertificateNormalization
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Response.FreshPacketAcceptance
public import Vegas.Ledger.Response.Normalization
public import Vegas.Ledger.Response.OpeningWindow
public import Vegas.Ledger.Response.OwnerActivation
public import Vegas.Ledger.Response.PacketConformance
public import Vegas.Ledger.Response.RecordedBinding
public import Vegas.Ledger.Response.RecordedPacket
public import Vegas.Ledger.Response.ResponseOrigin
public import Vegas.Ledger.Response.SilentAction
public import Vegas.Ledger.Response.SubmissionRecall

/-! # What a player sends for a choice

The packet that a client sends for a choice of the program, when the contract accepts it, and what
the player remembers of it afterwards.
-/
