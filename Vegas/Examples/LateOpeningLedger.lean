module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Model
public import Vegas.Examples.LateOpeningLedger.Clock
public import Vegas.Examples.LateOpeningLedger.Completion
public import Vegas.Examples.LateOpeningLedger.CrossSite
public import Vegas.Examples.LateOpeningLedger.Decision
public import Vegas.Examples.LateOpeningLedger.DrawIncentives
public import Vegas.Examples.LateOpeningLedger.EquilibriumProtection
public import Vegas.Examples.LateOpeningLedger.Expiry
public import Vegas.Examples.LateOpeningLedger.Externality
public import Vegas.Examples.LateOpeningLedger.FailureSupport
public import Vegas.Examples.LateOpeningLedger.Forfeit
public import Vegas.Examples.LateOpeningLedger.Inclusion
public import Vegas.Examples.LateOpeningLedger.Interim
public import Vegas.Examples.LateOpeningLedger.LabelGuess
public import Vegas.Examples.LateOpeningLedger.LastSend
public import Vegas.Examples.LateOpeningLedger.MatchingReceipt
public import Vegas.Examples.LateOpeningLedger.Opportunity
public import Vegas.Examples.LateOpeningLedger.OptimalGuess
public import Vegas.Examples.LateOpeningLedger.Paths
public import Vegas.Examples.LateOpeningLedger.PosteriorBound
public import Vegas.Examples.LateOpeningLedger.PreservingPosterior
public import Vegas.Examples.LateOpeningLedger.Protected
public import Vegas.Examples.LateOpeningLedger.Receipt
public import Vegas.Examples.LateOpeningLedger.ReceiptAncestry
public import Vegas.Examples.LateOpeningLedger.ReceiptReach
public import Vegas.Examples.LateOpeningLedger.ReceiptTiming
public import Vegas.Examples.LateOpeningLedger.Receiver
public import Vegas.Examples.LateOpeningLedger.ReceiverContinuation
public import Vegas.Examples.LateOpeningLedger.ReceiverDecision
public import Vegas.Examples.LateOpeningLedger.ReceiverInformation
public import Vegas.Examples.LateOpeningLedger.ReceiverPrivacy
public import Vegas.Examples.LateOpeningLedger.ReceiverRationality
public import Vegas.Examples.LateOpeningLedger.ReceiverRounds
public import Vegas.Examples.LateOpeningLedger.ReceiverSignals
public import Vegas.Examples.LateOpeningLedger.Reply
public import Vegas.Examples.LateOpeningLedger.SenderContinuation
public import Vegas.Examples.LateOpeningLedger.SenderDecision
public import Vegas.Examples.LateOpeningLedger.SenderPacket
public import Vegas.Examples.LateOpeningLedger.Separation
public import Vegas.Examples.LateOpeningLedger.ReadoutDistance
public import Vegas.Examples.LateOpeningLedger.Settlement
public import Vegas.Examples.LateOpeningLedger.TimingChoice
public import Vegas.Examples.LateOpeningLedger.TimingDeviation
public import Vegas.Examples.LateOpeningLedger.TimingPreference
public import Vegas.Examples.LateOpeningLedger.Source
public import Vegas.Examples.LateOpeningLedger.SourceContinuation
public import Vegas.Examples.LateOpeningLedger.SafeEquilibrium

/-! # A late opening

A player opens late. The other player sees the opening while it is still pending, and it may or
may not be included. The files compute what this is worth and which deposit prevents it.
-/
