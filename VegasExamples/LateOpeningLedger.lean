module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateOpeningLedger.Model
public import VegasExamples.LateOpeningLedger.Clock
public import VegasExamples.LateOpeningLedger.Completion
public import VegasExamples.LateOpeningLedger.CrossSite
public import VegasExamples.LateOpeningLedger.Decision
public import VegasExamples.LateOpeningLedger.DrawIncentives
public import VegasExamples.LateOpeningLedger.EquilibriumProtection
public import VegasExamples.LateOpeningLedger.Expiry
public import VegasExamples.LateOpeningLedger.Externality
public import VegasExamples.LateOpeningLedger.FailureSupport
public import VegasExamples.LateOpeningLedger.Forfeit
public import VegasExamples.LateOpeningLedger.Inclusion
public import VegasExamples.LateOpeningLedger.Interim
public import VegasExamples.LateOpeningLedger.LabelGuess
public import VegasExamples.LateOpeningLedger.LastSend
public import VegasExamples.LateOpeningLedger.MatchingReceipt
public import VegasExamples.LateOpeningLedger.ReactionBound
public import VegasExamples.LateOpeningLedger.OptimalGuess
public import VegasExamples.LateOpeningLedger.Paths
public import VegasExamples.LateOpeningLedger.PosteriorBound
public import VegasExamples.LateOpeningLedger.PreservingPosterior
public import VegasExamples.LateOpeningLedger.Protected
public import VegasExamples.LateOpeningLedger.Receipt
public import VegasExamples.LateOpeningLedger.ReceiptAncestry
public import VegasExamples.LateOpeningLedger.ReceiptReach
public import VegasExamples.LateOpeningLedger.ReceiptTiming
public import VegasExamples.LateOpeningLedger.Receiver
public import VegasExamples.LateOpeningLedger.ReceiverContinuation
public import VegasExamples.LateOpeningLedger.ReceiverDecision
public import VegasExamples.LateOpeningLedger.ReceiverInformation
public import VegasExamples.LateOpeningLedger.ReceiverPrivacy
public import VegasExamples.LateOpeningLedger.ReceiverRationality
public import VegasExamples.LateOpeningLedger.ReceiverRounds
public import VegasExamples.LateOpeningLedger.ReceiverSignals
public import VegasExamples.LateOpeningLedger.Reply
public import VegasExamples.LateOpeningLedger.SenderContinuation
public import VegasExamples.LateOpeningLedger.SenderDecision
public import VegasExamples.LateOpeningLedger.SenderPacket
public import VegasExamples.LateOpeningLedger.Separation
public import VegasExamples.LateOpeningLedger.OutcomeDistance
public import VegasExamples.LateOpeningLedger.Settlement
public import VegasExamples.LateOpeningLedger.TimingChoice
public import VegasExamples.LateOpeningLedger.TimingDeviation
public import VegasExamples.LateOpeningLedger.TimingPreference
public import VegasExamples.LateOpeningLedger.Source
public import VegasExamples.LateOpeningLedger.SourceContinuation
public import VegasExamples.LateOpeningLedger.SafeEquilibrium

/-! # A late opening

A player opens late. The other player sees the opening while it is still pending, and it may or
may not be included. The files compute what this is worth and which deposit prevents it.
-/
