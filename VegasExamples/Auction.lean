module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Auction.BoundedAuctionRoster
public import VegasExamples.Auction.BoundedAuctionLedger
public import VegasExamples.Auction.BoundedPaymentAuction
public import VegasExamples.Auction.BoundedPrivateAuctionConditions
public import VegasExamples.Auction.BoundedPrivateValueAuction
public import VegasExamples.Auction.BoundedPrivateValueAuctionEconomic
public import VegasExamples.Auction.BoundedPrivateValueAuctionSequential
public import VegasExamples.Auction.CommitRevealAuction
public import VegasExamples.Auction.CommitRevealAuctionLedger
public import VegasExamples.Auction.PrivateValueAuction

/-! # An auction

Bidders with private values submit bounded bids. Truthful bids are an equilibrium on the ledger
for every law of the values. They are not dominant, because another bidder may withhold its bid
depending on what it sees.
-/
