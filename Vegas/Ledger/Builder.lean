module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.ReadyOrigin
public import Vegas.Ledger.Builder.Timely
public import Vegas.Ledger.Builder.Opportunity
public import Vegas.Ledger.Builder.Progress
public import Vegas.Ledger.Builder.Reserved

/-! # Conditions on the builder

What a builder must guarantee: every player gets a turn in time, and a packet that is sent in time
is included in time.
-/
