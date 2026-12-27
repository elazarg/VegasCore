module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Tools.FiniteClientReplay

@[expose] public section

namespace Tools.CheckFiniteClientWitness

/-- Replay a rational witness against its input table and print the accepted counts. The answer is
about the supplied tables, and says nothing about whether they describe a particular game. -/
def run (args : List String) : IO Unit := do
  let [input, witness] := args | throw (IO.userError "expected INPUT.json WITNESS.json")
  let parse (path : String) := do IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let checked ← IO.ofExcept (Tools.IndexedClientWitness.check (← parse input) (← parse witness))
  let count (n : Nat) (noun : String) := s!"{n} {noun}{if n = 1 then "" else "s"}"
  IO.println s!"Accepted {count checked.games.size "game table"} and \
    {count checked.clients.size "activation row"}, relative to the supplied tables."

end Tools.CheckFiniteClientWitness
