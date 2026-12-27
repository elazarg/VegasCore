module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Tools.FiniteClientReplay
meta import Tools.FiniteClientReplay

@[expose] public section

/-! # Regression checks for replaying submitted assessments -/

namespace Tools.FiniteClientReplayTests

open Lean Tools.IndexedClientWitness

def accepts (spec witness : String) : Bool := (do
  let input ← Json.parse spec
  let entry ← Json.parse witness
  let _ ← check input entry
  return () : Except String Unit).isOk

private def retained := include_str "../scripts/finite_clients/examples/retained-row.json"

private def submitted := r#"{"clients":[["2/3"]],"games":[
  [{"action":["1/3","2/3"],"belief":[1],"order":[0,0],"weight":["1/3","2/3"],"minimum":0}],
  [{"action":["1/3","2/3"],"belief":[1]}],
  [{"action":["2/3","1/3"],"belief":[1],"order":[0,0],"weight":["2/3","1/3"],"minimum":0}]]}"#

#guard accepts retained submitted
#guard !accepts retained (submitted.replace "[[\"2/3\"]]" "[[\"1/2\"]]")
#guard !accepts (retained.replace "0, 0, 0" "0, 0, 1") submitted
#guard !accepts (retained.replace "\"forbidden\": [0]" "\"forbidden\": [1]") submitted
#guard !accepts (retained.replace "[[0, [1, 0], [0]]]" "[[0, [0, 1], [0]]]") submitted
#guard !accepts (retained.replace "\"constants\": []" "\"constants\": [], \"equalities\":[[1,0]]")
  submitted

private def unreached := r#"{"constants":[],"clients":[],"games":[{"equilibrium":true,
  "rows":[{"player":0,"choices":3,"histories":[0]},{"player":1,"choices":1,"histories":[2,3]}],
  "reach":[[],[["a",0,0]],[["a",0,1]],[["a",0,2]]],
  "runs":[[[1,[["a",0,0]]],[2,[["a",0,1]]],[3,[["a",0,2]]]],[[1,[]]],[[2,[]]],[[3,[]]]],
  "payoffs":[[0,0,0,0],[0,0,0,0]]}]}"#

private def weighted := r#"{"clients":[],"games":[[
  {"action":[1,0,0],"order":[0,1,1],"weight":[1,1,3],"minimum":0,"belief":[1]},
  {"action":[1],"order":[0],"weight":[1],"minimum":1,"belief":["1/4","3/4"]}]]}"#

#guard accepts unreached weighted
#guard !accepts unreached (weighted.replace "\"1/4\",\"3/4\"" "\"1/2\",\"1/2\"")
#guard !accepts unreached (weighted.replace "[1,1,3]" "[1,1,1]")
#guard !accepts unreached (weighted.replace "\"minimum\":1" "\"minimum\":0")
#guard !accepts (unreached.replace "\"player\":1" "\"player\":0") weighted
#guard accepts unreached ((weighted.replace "[0,1,1]" "[0,1,2]").replace "\"1/4\",\"3/4\"" "1,0")

-- The best action must not disappear from the table: without its continuation it scores nothing.
private def choice := r#"{"constants":[],"clients":[[0,0]],"games":[{"equilibrium":true,
  "rows":[{"player":0,"choices":2,"histories":[0]}],
  "reach":[[],[["a",0,0]],[["a",0,1]]],
  "runs":[[[1,[["a",0,0]]],[2,[["a",0,1]]]],[[1,[]]],[[2,[]]]],"payoffs":[[0,0,1]]}]}"#

private def first := r#"{"clients":[[1]],"games":[[
  {"action":[1,0],"order":[0,1],"weight":[1,1],"minimum":0,"belief":[1]}]]}"#

#guard !accepts choice first
#guard accepts (choice.replace "[0,0,1]" "[0,0,0]") first
#guard !accepts (choice.replace ",[2,[[\"a\",0,1]]]" "") first
#guard !accepts ((choice.replace "[0,0,1]" "[0,0,0]").replace ",[2,[[\"a\",0,1]]]" "") first

end Tools.FiniteClientReplayTests
