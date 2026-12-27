module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Auction.BoundedAuctionRoster
public import Vegas.Examples.Auction.BoundedAuctionLedger
public import Vegas.Examples.Auction.BoundedPaymentAuction
public import Vegas.Examples.Auction.BoundedPrivateAuctionConditions
public import Vegas.Examples.Auction.BoundedPrivateValueAuction
public import Vegas.Examples.Auction.BoundedPrivateValueAuctionEconomic
public import Vegas.Examples.Auction.BoundedPrivateValueAuctionSequential
public import Vegas.Examples.Auction.CommitRevealAuction
public import Vegas.Examples.Auction.CommitRevealAuctionLedger
public import Vegas.Examples.Auction.PrivateValueAuction

/-! # An auction

Bidders with private values submit bounded bids. Truthful bids are an equilibrium on the ledger
for every law of the values. They are not dominant, because another bidder may withhold its bid
depending on what it sees.
-/
