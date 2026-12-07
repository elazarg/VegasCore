import Tools.FiniteClientReplay

def main (args : List String) : IO Unit := do
  let [input, witness] := args | throw (IO.userError "expected INPUT.json WITNESS.json")
  let parse (path : String) := do IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let checked ← IO.ofExcept (Tools.IndexedClientWitness.check (← parse input) (← parse witness))
  let count (n : Nat) (noun : String) := s!"{n} {noun}{if n = 1 then "" else "s"}"
  IO.println s!"Accepted {count checked.games.size "game table"} and \
    {count checked.clients.size "callback row"}."
