"""Regression checks for Lean docstring references."""

from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).with_name("check-doc-references.py").resolve()


class DocReferenceTests(unittest.TestCase):
    def run_markdown_checker(self, text, extra_files=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "README.md").write_text(text, encoding="utf-8")
            for name, contents in (extra_files or {}).items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(contents, encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md"], check=True)
            return subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                  capture_output=True, text=True)

    def run_checker(self, text, extra_files=None):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas").mkdir()
            (root / "Vegas/Test.lean").write_text(text, encoding="utf-8")
            for name, contents in (extra_files or {}).items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(contents, encoding="utf-8")
            return subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                  capture_output=True, text=True)

    def test_unicode_declaration_and_namespace_citations(self):
        declaration = "namespace Vegas.Δ\ntheorem isεNash : True := by trivial\nend Vegas.Δ\n"
        valid = self.run_checker(declaration + "/-! `Vegas.Δ.isεNash` exists. -/\n")
        self.assertEqual(valid.returncode, 0, valid.stdout)
        missing = self.run_checker(declaration + "/-! `Vegas.Δ.isεNashMissing` exists. -/\n")
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("Vegas.Δ.isεNashMissing", missing.stdout)

    def test_markdown_unicode_citation_breaks_when_its_declaration_is_renamed(self):
        valid = self.run_markdown_checker("`Vegas.isεNash_result`", {
            "Vegas/Test.lean": "theorem Vegas.isεNash_result : True := by trivial\n"})
        self.assertEqual(valid.returncode, 0, valid.stdout)
        missing = self.run_markdown_checker("`Vegas.isεNash_result`", {
            "Vegas/Test.lean": "theorem Vegas.isεNash_renamed : True := by trivial\n"})
        self.assertNotEqual(missing.returncode, 0)
        self.assertIn("Vegas.isεNash_result", missing.stdout)

    def test_tools_declarations_can_be_cited(self):
        result = self.run_checker("/-! `PaperAudit.inspect` exists. -/\n", {
            "Tools/PaperAudit.lean": "def PaperAudit.inspect : Nat := 0\n"})
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_tools_docstrings_reject_missing_names(self):
        result = self.run_checker("def existing := 0\n", {
            "Tools/PaperAudit.lean": "/-! `Vegas.unknown_tool_reference` is absent. -/\n"})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unknown_tool_reference", result.stdout)

    def test_regression_library_declarations_can_be_cited(self):
        result = self.run_checker(
            "/-! `VegasTests.Scope.conditional_scope` exists. -/\n",
            {"VegasTests/Scope.lean": "namespace VegasTests.Scope\n"
             "theorem conditional_scope : True := by trivial\nend VegasTests.Scope\n"})
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_regression_library_docstrings_reject_missing_names(self):
        result = self.run_checker(
            "def existing := 1\n",
            {"VegasTests/Scope.lean": "/-! `VegasTests.Scope.missing_result` is stale. -/\n"})
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("VegasTests.Scope.missing_result", result.stdout)

    def test_mixed_case_namespace_does_not_hide_stale_reference(self):
        result = self.run_checker("/-! `SomeNamespace.missing` -/\n")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SomeNamespace.missing", result.stdout)

    def test_declaration_docstrings_are_checked(self):
        result = self.run_checker(
            "/-- Uses `Vegas.missingDeclaration`. -/\n"
            "def actualResult := 1\n"
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Vegas.missingDeclaration", result.stdout)

    def test_question_mark_and_bang_names_are_checked(self):
        result = self.run_checker(
            "namespace Vegas\n"
            "def lookup? := 1\n"
            "def lookup! := 1\n"
            "/-- `Vegas.lookup?` and `Vegas.lookup!` exist; `Vegas.missing?` does not. -/\n"
            "end Vegas\n"
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Vegas.missing?", result.stdout)
        self.assertNotIn("unknown name `Vegas.lookup", result.stdout)

    def test_qualified_name_must_resolve_in_its_namespace(self):
        result = self.run_checker(
            "namespace Actual\n"
            "def existing_name := 1\n"
            "end Actual\n"
            "/-! `Wrong.existing_name` is stale. -/\n"
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Wrong.existing_name", result.stdout)

    def test_relative_namespace_and_unqualified_camel_case_resolve(self):
        result = self.run_checker(
            "namespace Vegas.Example\n"
            "def usefulResult := 1\n"
            "/-! `Example.usefulResult` and `usefulResult` are current. -/\n"
            "end Vegas.Example\n"
        )
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_module_doc_uses_parent_namespace_without_arbitrary_suffixes(self):
        result = self.run_checker(
            "namespace Vegas\n"
            "def usefulResult := 1\n"
            "end Vegas\n"
            "/-! `usefulResult` is current, but `Wrong.usefulResult` is not. -/\n"
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("unknown name `usefulResult`", result.stdout)
        self.assertIn("unknown name `Wrong.usefulResult`", result.stdout)

    def test_receiver_notation_resolves_the_complete_member_suffix(self):
        result = self.run_checker(
            "namespace Vegas.Setup\n"
            "def eventSimulation := 1\n"
            "end Vegas.Setup\n"
            "/-! `graph.Setup.eventSimulation` is current; "
            "`graph.Wrong.eventSimulation` is not. -/\n"
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("unknown name `graph.Setup.eventSimulation`", result.stdout)
        self.assertIn("unknown name `graph.Wrong.eventSimulation`", result.stdout)

    def test_top_level_paper_file_is_indexed(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas").mkdir()
            (root / "Vegas/Test.lean").write_text(
                "/-! `Vegas.Paper.mainResult` is current. -/\n", encoding="utf-8"
            )
            (root / "Paper.lean").write_text(
                "namespace Vegas.Paper\n"
                "theorem mainResult : True := by trivial\n"
                "end Vegas.Paper\n", encoding="utf-8"
            )
            result = subprocess.run(
                [sys.executable, str(SCRIPT)], cwd=root,
                capture_output=True, text=True,
            )
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_constructor_and_source_filename_are_accepted(self):
        result = self.run_checker(
            "inductive Participant where\n  | scheduler\n"
            "/-! `Participant.scheduler` in `Paper.lean`. -/\n"
        )
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_field_declared_with_binders_is_indexed(self):
        result = self.run_checker(
            "class ResultTypes where\n"
            "  result : Nat\n"
            "  valueEquiv (n : Nat) :\n"
            "    Nat\n"
            "/-! `ResultTypes.valueEquiv` names a field. -/\n"
        )
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_foundation_names_and_links_resolve_in_the_pinned_package(self):
        package = {
            "lake-manifest.json":
                '{"packages": [{"name": "GameTheory", "inputRev": "v2.0.0"}]}',
            ".lake/packages/GameTheory/GameTheory/Core.lean":
                "namespace GameTheory\ntheorem core_result : True := trivial\nend GameTheory\n",
        }
        source = "https://github.com/elazarg/GameTheory/blob/"
        valid = f"`GameTheory.core_result` in [Core]({source}v2.0.0/GameTheory/Core.lean#L2)\n"
        result = self.run_markdown_checker(valid, package)
        self.assertEqual(result.returncode, 0, result.stdout)
        for stale in ("v1.0.0/GameTheory/Core.lean", "v2.0.0/GameTheory/Missing.lean"):
            with self.subTest(stale=stale):
                result = self.run_markdown_checker(f"[Core]({source}{stale})\n", package)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("absent from the pinned revision", result.stdout)

    def test_foundation_commit_links_still_check_revision_file_and_declaration(self):
        commit = "a" * 40
        package = {
            "lake-manifest.json":
                '{"packages": [{"name": "GameTheory", "inputRev": "' + commit + '"}]}',
            ".lake/packages/GameTheory/GameTheory/Core.lean":
                "namespace GameTheory\ntheorem core_result : True := trivial\nend GameTheory\n",
        }
        valid = (f"[`GameTheory.core_result`](https://github.com/elazarg/GameTheory/blob/"
                 f"{commit}/GameTheory/Core.lean#L2)\n")
        result = self.run_markdown_checker(valid, package)
        self.assertEqual(result.returncode, 0, result.stdout)
        for needle, replacement, error in (
            (commit, "b" * 40, "absent from the pinned revision"),
            ("GameTheory/blob/" + commit, "gametheory/blob/" + "b" * 40,
             "absent from the pinned revision"),
            ("Core.lean", "Missing.lean", "absent from the pinned revision"),
            ("core_result", "missing_result", "unknown Lean name"),
        ):
            with self.subTest(needle=needle):
                result = self.run_markdown_checker(valid.replace(needle, replacement), package)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(error, result.stdout)

    def test_unfetched_foundation_is_reported(self):
        result = self.run_markdown_checker("No citations.\n", {
            "lake-manifest.json":
                '{"packages": [{"name": "GameTheory", "inputRev": "v2.0.0"}]}',
        })
        self.assertEqual(result.returncode, 2)
        self.assertIn("No GameTheory package", result.stdout)

    def test_field_assignment_is_not_indexed(self):
        result = self.run_checker(
            "structure Config where\n"
            "  size : Nat\n"
            "/-! `Config.build` is not a field. -/\n"
            "def sample : Config where\n"
            "  build (n : Nat) := n\n"
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Config.build", result.stdout)

    def test_stale_lowercase_dotted_reference_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas").mkdir()
            (root / ".lake/packages/GameTheory/GameTheory").mkdir(parents=True)
            (root / "Vegas/Test.lean").write_text(
                "/-! A stale citation to `missing.name`. -/\n", encoding="utf-8"
            )
            result = subprocess.run(
                [sys.executable, str(SCRIPT)], cwd=root,
                capture_output=True, text=True,
            )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unknown name `missing.name`", result.stdout)

    def test_tracked_markdown_rejects_nonexistent_exact_project_path(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas/Ledger").mkdir(parents=True)
            (root / "Vegas/Ledger/EventApplication.lean").write_text(
                "namespace Vegas.EventGraphRuntime\nend Vegas.EventGraphRuntime\n", encoding="utf-8"
            )
            (root / "README.md").write_text(
                "See `Vegas/Ledger/EventGraphRuntime.lean`.", encoding="utf-8"
            )
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md"], check=True)
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing local file `Vegas/Ledger/EventGraphRuntime.lean`", result.stdout)

    def test_markdown_checks_lean_names_and_unqualified_camel_case(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas").mkdir()
            (root / "Vegas/Sample.lean").write_text(
                "namespace Vegas.Sample\n"
                "def actualResult := 1\n"
                "end Vegas.Sample\n", encoding="utf-8"
            )
            (root / "README.md").write_text(
                "Valid: `Vegas.Sample.actualResult`, `actualResult`. "
                "Stale: `Vegas.Sample.missingResult`.\n", encoding="utf-8"
            )
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md"], check=True)
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Markdown cites unknown Lean name `Vegas.Sample.missingResult`",
                      result.stdout)
        self.assertNotIn("unknown Lean name `actualResult`", result.stdout)

    def test_citations_linked_to_the_retired_tree_are_not_current_names(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas").mkdir()
            (root / "Vegas/Sample.lean").write_text(
                "namespace Vegas.Sample\ndef actualResult := 1\nend Vegas.Sample\n",
                encoding="utf-8")
            tag = "https://github.com/elazarg/VegasCore/blob/research-tree/"
            (root / "README.md").write_text(
                f"Retired: [`Vegas.Sample.retiredResult`]({tag}Vegas/Sample.lean#L2), "
                f"[`Vegas/Retired.lean`]({tag}Vegas/Retired.lean). "
                "Stale: `Vegas.Sample.missingResult`, `Vegas/Missing.lean`.\n",
                encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md"], check=True)
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("unknown Lean name `Vegas.Sample.missingResult`", result.stdout)
        self.assertIn("missing local file `Vegas/Missing.lean`", result.stdout)
        self.assertNotIn("retiredResult", result.stdout)
        self.assertNotIn("Vegas/Retired.lean", result.stdout)

    def test_pinned_external_lean_citations_are_nonlocal(self):
        source = "https://github.com/elazarg/multitubes/blob/" + "a" * 40
        result = self.run_markdown_checker(
            f"[`Maths.Transport.external_result`]({source}/Maths/Transport.lean), "
            f"[`Vegas/External.lean`]({source}/Examples/External.lean#L12).\n")
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_external_link_does_not_exempt_adjacent_citations(self):
        source = "https://github.com/elazarg/multitubes/blob/" + "a" * 40
        result = self.run_markdown_checker(
            f"[`Maths.Transport.linked_result`]({source}/Maths/Transport.lean). "
            "`Maths.Transport.linked_result`, `Vegas.missingResult`, "
            "`Vegas/Missing.lean`.\n")
        self.assertNotEqual(result.returncode, 0)
        for cited in ("Maths.Transport.linked_result", "Vegas.missingResult"):
            self.assertIn(f"unknown Lean name `{cited}`", result.stdout)
        self.assertEqual(result.stdout.count("unknown Lean name `Maths.Transport.linked_result`"), 1)
        self.assertIn("missing local file `Vegas/Missing.lean`", result.stdout)

    def test_only_full_commit_external_lean_links_are_exempt(self):
        commit = "a" * 40
        destinations = (
            "https://github.com/elazarg/multitubes/blob/main/Maths/Transport.lean",
            "https://github.com/elazarg/multitubes/blob/v4.35.0/Maths/Transport.lean",
            "https://github.com/elazarg/multitubes/blob/a58f906/Maths/Transport.lean",
            f"https://github.com/elazarg/VegasCore/blob/{commit}/Vegas/Transport.lean",
            f"https://github.com/ELAZARG/vegascore/blob/{commit}/Vegas/Transport.lean",
            f"https://github.com/elazarg/multitubes/blob/{commit}/README.md",
            f"https://github.com.example/elazarg/multitubes/blob/{commit}/Maths/Transport.lean",
        )
        for destination in destinations:
            with self.subTest(destination=destination):
                result = self.run_markdown_checker(
                    f"[`External.missing_result`]({destination}).\n")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unknown Lean name `External.missing_result`", result.stdout)

    def test_relative_markdown_links_resolve_from_source_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "docs").mkdir()
            (root / "docs/guide.md").write_text(
                "[root](../README.md) [missing](missing.md)", encoding="utf-8"
            )
            (root / "README.md").write_text("root", encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md", "docs/guide.md"],
                           check=True)
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing local file `missing.md`", result.stdout)
        self.assertNotIn("missing local file `../README.md`", result.stdout)

    def test_untracked_markdown_is_excluded(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "README.md").write_text("No local paths.", encoding="utf-8")
            (root / "notes.md").write_text(
                "See `Vegas/Ledger/DoesNotExist.lean`.", encoding="utf-8"
            )
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md"], check=True)
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stdout)

    def test_non_git_run_announces_markdown_omission(self):
        result = self.run_checker("/-! No cited declarations. -/\n")
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertIn("Markdown path inventory was not checked", result.stdout)

    def test_tracked_documentation_has_no_directory_exemption(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            reference = root / "archive" / "notes.md"
            reference.parent.mkdir()
            reference.write_text("See [missing](absent.md).", encoding="utf-8")
            (root / "README.md").write_text(
                "[Reference material](archive/missing.md)", encoding="utf-8"
            )
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md", "archive/notes.md"],
                           check=True)
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("archive/missing.md", result.stdout)
            self.assertIn("absent.md", result.stdout)

    def test_broken_git_inventory_is_a_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / ".git").mkdir()
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Cannot enumerate tracked Markdown", result.stdout)

    def test_markdown_rejects_ambiguous_preservation_suffix(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lakefile.toml").write_text("", encoding="utf-8")
            (root / "Vegas").mkdir()
            declarations = "".join(
                f"namespace Vegas.{namespace}\n"
                "theorem abstract_sequentialEquilibrium_preserved : True := by trivial\n"
                f"end Vegas.{namespace}\n"
                for namespace in ("Setup", "RecoveryOnePacket", "SequentialPhase"))
            (root / "Vegas/Test.lean").write_text(declarations, encoding="utf-8")
            reference = root / "README.md"
            reference.write_text("`abstract_sequentialEquilibrium_preserved`", encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            subprocess.run(["git", "-C", str(root), "add", "README.md"], check=True)
            ambiguous = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                       capture_output=True, text=True)
            self.assertNotEqual(ambiguous.returncode, 0)
            self.assertIn("unknown Lean name", ambiguous.stdout)
            reference.write_text("`Vegas.SequentialPhase.abstract_sequentialEquilibrium_preserved`",
                                 encoding="utf-8")
            qualified = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                       capture_output=True, text=True)
            self.assertEqual(qualified.returncode, 0, qualified.stdout)


    def test_run_outside_a_repository_root_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Vegas").mkdir()
            (root / "Vegas/Test.lean").write_text("/-! `Vegas.missing` -/\n", encoding="utf-8")
            result = subprocess.run([sys.executable, str(SCRIPT)], cwd=root,
                                    capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("repository root", result.stdout)


if __name__ == "__main__":
    unittest.main()
