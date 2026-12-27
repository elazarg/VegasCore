#!/usr/bin/env python3
"""Report modules none of whose declarations the paper, tests, examples or tools use.

From every declaration of Paper.lean, the tools, test libraries and `VegasExamples`
(which apply the theorems to concrete programs), follow the constants each
declaration uses through the project libraries. A module with declarations but
none reached is reported with its line count. Generated names, aggregators and
the roots themselves are skipped.

`example` commands leave no declaration behind, so the walk also starts from
every project constant uniquely named by a distinctive identifier in those
sources (outside comments and strings). Ambiguous suffixes are ignored: an
anonymous example must qualify a name when its short spelling has several
owners. Uses through notation or tactics in other modules stay invisible.

The script elaborates a small Lean program against the built project with
`lake env lean`, so run it after `lake --wfail build`. It reports only; `--strict`
makes a nonempty report fail. `--check-review` compares the union of this
report and the modules outside paper/test imports with the retention guide.
"""

import argparse
import importlib.util
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
ROOT_SOURCES = ["Paper.lean", "VegasTests", "InteractionTests", "GameTheoryExtensionsTests",
                "VegasExamples", "Tools.lean", "Tools"]
IDENTIFIER = re.compile(
    r"(?:(?<![\w'.!?])|(?<=[)\]}]\.))[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*")

IMPORT_ROOTS = ["Paper", "VegasTests", "InteractionTests", "GameTheoryExtensionsTests"]


def load_script(filename):
    path = pathlib.Path(__file__).with_name(filename)
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


OPTIONS = load_script("check-lean-options.py")
BOUNDARIES = load_script("check-module-boundaries.py")

LEAN = r'''
import Paper
import Tools
import Vegas
import VegasExamples
import Interaction
import GameTheoryExtensions
import VegasTests
import InteractionTests
import GameTheoryExtensionsTests

open Lean Elab Command

def projectPrefixes : List Name :=
  [`Vegas, `Interaction, `GameTheoryExtensions, `Paper, `Tools, `VegasExamples, `VegasTests,
    `InteractionTests, `GameTheoryExtensionsTests]

def rootPrefixes : List Name :=
  [`Paper, `Tools, `VegasExamples, `VegasTests, `InteractionTests, `GameTheoryExtensionsTests]

def mentionsFile : System.FilePath := "MENTIONS_FILE"

/-- The name and every proper suffix of it, by components. -/
def nameSuffixes (name : Name) : List Name :=
  (name.components.tails.filter (!·.isEmpty)).map
    fun parts => parts.foldl (fun acc part => acc ++ part) Name.anonymous

/-- Unique declaration owners for public-name suffixes, including private names. -/
def uniqueMentionOwners (names : List (Name × Name)) : Std.HashMap Name (Option Name) := Id.run do
  let mut owners : Std.HashMap Name (Option Name) := {}
  for (actual, user) in names do
    for suffix in nameSuffixes user do
      if !owners.contains suffix then owners := owners.insert suffix (some actual)
      else if owners.getD suffix none != some actual then owners := owners.insert suffix none
  return owners

run_cmd do
  let names := [`Left.same_name, `Right.same_name, `Left.unique_name]
  let owners := uniqueMentionOwners (names.map fun name => (name, name))
  unless owners.getD `same_name none == none do
    throwError "an ambiguous suffix must not count either declaration as used"
  unless owners.getD `Left.same_name none == some `Left.same_name do
    throwError "a qualified mention must resolve its exact declaration"
  unless owners.getD `unique_name none == some `Left.unique_name do
    throwError "a unique suffix must resolve its declaration"

run_cmd liftTermElabM do
  let env ← getEnv
  let moduleNames := env.header.moduleNames
  let moduleOf (name : Name) : Option Name :=
    (env.getModuleIdxFor? name).map fun index => moduleNames[index.toNat]!
  let within (prefixes : List Name) (name : Name) : Bool :=
    match moduleOf name with
    | some module => prefixes.any (·.isPrefixOf module)
    | none => false
  let mentions : NameSet :=
    (← IO.FS.lines mentionsFile).foldl (fun set text => set.insert text.toName) {}
  let projectNames := env.constants.toList.filterMap fun (name, _) =>
    let user := (privateToUserName? name).getD name
    if within projectPrefixes name && !user.isInternal then some (name, user) else none
  let owners := uniqueMentionOwners projectNames
  let mut stack : List Name := []
  for (name, _) in env.constants.toList do
    if within rootPrefixes name then stack := name :: stack
  for mention in mentions.toList do
    if let some name := owners.getD mention none then stack := name :: stack
  let mut reached : NameSet := {}
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | name :: rest =>
      stack := rest
      if reached.contains name then continue
      reached := reached.insert name
      if let some info := env.find? name then
        let mut successors := info.getUsedConstantsAsSet.toList
        if let .inductInfo ind := info then successors := successors ++ ind.ctors
        for next in successors do
          if within projectPrefixes next && !reached.contains next then stack := next :: stack
  let mut declared : Std.HashMap Name Nat := {}
  let mut used : Std.HashMap Name Nat := {}
  for (name, _) in env.constants.toList do
    if ((privateToUserName? name).getD name).isInternal then continue
    if !within projectPrefixes name || within rootPrefixes name then continue
    if let some module := moduleOf name then
      declared := declared.insert module (declared.getD module 0 + 1)
      if reached.contains name then used := used.insert module (used.getD module 0 + 1)
  for (module, count) in declared.toList do
    IO.println s!"{module}\t{used.getD module 0}\t{count}"
'''


def distinctive(identifier: str) -> bool:
    """Long enough or shaped enough that it is unlikely to be a local name or tactic."""
    return identifier != "_" and (
        "_" in identifier or any(c.isupper() for c in identifier[1:]) or len(identifier) >= 10)


def mentions_in(text: str) -> set[str]:
    """Preserve qualified references; local receivers contribute their member.

    Resolution against declarations later requires a unique suffix. Keeping a
    qualified reference intact prevents its short name from rooting other owners.
    """
    names = set()
    for identifier in IDENTIFIER.findall(OPTIONS.strip_lean_comments_and_strings(text)):
        parts = identifier.split(".")
        if len(parts) > 1:
            names.add(identifier if parts[0][:1].isupper() else ".".join(parts[1:]))
        elif distinctive(identifier):
            names.add(identifier)
    return names


def mentioned_names() -> list[str]:
    """Mentions across the root sources."""
    paths = []
    for entry in ROOT_SOURCES:
        path = ROOT / entry
        paths += [path] if path.is_file() else sorted(path.rglob("*.lean"))
    names = set()
    for path in paths:
        names |= mentions_in(path.read_text(encoding="utf-8"))
    return sorted(names)


def is_entry(name: str, code: str, modules: dict) -> bool:
    """A file with nothing but imports that opens a folder. The boundary check covers it."""
    rest = [line for line in code.splitlines() if " import " not in f" {line} "
            and line.strip() not in ("", "module", "public section", "@[expose] public section")]
    return not rest and any(other.startswith(name + ".") for other in modules)


def outside_imports(root: pathlib.Path) -> set[str]:
    """Modules that no test or paper build imports, except the entry files of folders.

    Uses the same tracked source set and import parser as the proof inventory."""
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=root, text=True
    ).split("\0")
    modules, code = {}, {}
    for path in filter(None, paths):
        source = (root / path).read_text(encoding="utf-8-sig")
        name = path.removesuffix(".lean").replace("/", ".")
        code[name] = OPTIONS.strip_lean_comments_and_strings(source)
        modules[name] = BOUNDARIES.imports(code[name])
    outside = modules.keys() - BOUNDARIES.reachable(modules, IMPORT_ROOTS)
    return {name for name in outside if not is_entry(name, code[name], modules)}


def review_errors(candidates: set[str], guide: str) -> list[str]:
    """Each local Lean link in the guide identifies a retained module."""
    listed = {p.replace("/", ".") for p in re.findall(r"\]\(\.\./([\w/]+)\.lean\)", guide)}
    return ([f"Unreviewed module: {m}" for m in sorted(candidates - listed)] +
            [f"Stale review entry: {m}" for m in sorted(listed - candidates)])


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--strict", action="store_true", help="fail on any unreached module")
    parser.add_argument("--check-review", action="store_true",
                        help="check both review queues against docs/module-review.md")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        mentions = pathlib.Path(directory) / "mentions.txt"
        mentions.write_text("\n".join(mentioned_names()) + "\n", encoding="utf-8")
        program = pathlib.Path(directory) / "ReportUnreached.lean"
        program.write_text(LEAN.replace("MENTIONS_FILE", mentions.as_posix()), encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(program)], cwd=ROOT,
                                capture_output=True, text=True, encoding="utf-8")
    if result.returncode != 0:
        print(result.stdout + result.stderr, file=sys.stderr)
        return 2
    rows = []
    total_modules = 0
    for line in result.stdout.splitlines():
        module, used, declared = line.split("\t")
        total_modules += 1
        if int(used) == 0:
            path = ROOT / (module.replace(".", "/") + ".lean")
            lines = len(path.read_text(encoding="utf-8").splitlines()) if path.exists() else 0
            rows.append((lines, module, int(declared)))
    rows.sort(reverse=True)
    for lines, module, declared in rows:
        print(f"{lines:>7} lines  {declared:>4} declarations  {module}")
    print(f"{len(rows)} of {total_modules} modules with declarations are unreached from "
          f"Paper, tests, examples and tools ({sum(row[0] for row in rows):,} lines).")
    if args.check_review:
        candidates = outside_imports(ROOT) | {module for _, module, _ in rows}
        guide = (ROOT / "docs/module-review.md").read_text(encoding="utf-8")
        errors = review_errors(candidates, guide)
        if errors:
            print("\n".join(errors), file=sys.stderr)
            return 1
        print(f"All {len(candidates)} candidates from both audits have review entries.")
    return 1 if args.strict and rows else 0


if __name__ == "__main__":
    sys.exit(main())
