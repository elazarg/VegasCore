module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Tools.CheckFiniteClientWitness
public import Tools.FiniteClientReplay
public import Tools.FiniteClientReplayTests
public import Tools.FiniteClientRows
public import Tools.FiniteClientTables
public import Tools.FiniteClientWitness
public import Tools.PaperAudit

-- Load both command implementations in the interpreter used by `lean --run`.
meta import Tools.CheckFiniteClientWitness
meta import Tools.PaperAudit

@[expose] public section

/-- Dispatch witness replay and paper header inspection. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | "--check-finite-client-witness" :: files =>
    Tools.CheckFiniteClientWitness.run files
    pure 0
  | _ => PaperAudit.main args
