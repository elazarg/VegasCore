import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location(
    "report_unreached", Path(__file__).with_name("report-unreached.py")
)
REPORT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REPORT)


class MentionTests(unittest.TestCase):
    def test_example_uses_are_mentions(self):
        text = ("example : True :=\n"
                "  scheduled_terminalState_distribution program scheduler profile\n")
        self.assertIn("scheduled_terminalState_distribution", REPORT.mentions_in(text))

    def test_qualified_name_does_not_root_other_suffix_owners(self):
        names = REPORT.mentions_in("EventGraphRuntime.State.initial_privateInput_candidate _\n")
        self.assertEqual(names, {"EventGraphRuntime.State.initial_privateInput_candidate"})

    def test_fully_qualified_theorem_does_not_count_its_twins(self):
        names = REPORT.mentions_in(
            "Vegas.SequentialPhase.intended_sequentialEquilibrium_preserved _\n")
        self.assertEqual(names, {"Vegas.SequentialPhase.intended_sequentialEquilibrium_preserved"})

    def test_unicode_names_are_not_split(self):
        name = "Vegas.AsyncServiceSpec.isεNash_firstTurnClientProfile_iff"
        self.assertEqual(REPORT.mentions_in("#print axioms " + name), {name})

    def test_every_actual_paper_pin_is_a_root_mention(self):
        text = (Path(__file__).resolve().parent.parent / "Paper.lean").read_text(encoding="utf-8")
        pins = {line.split()[-1] for line in text.splitlines() if line.startswith("#print axioms ")}
        self.assertTrue(pins)
        self.assertLessEqual(pins, REPORT.mentions_in(text))

    def test_comments_and_strings_are_not_mentions(self):
        text = ('/-- See `forceDisclose_expect_le`. -/\n'
                '-- scheduled_terminalState_distribution\n'
                'def note := "openingCompiled_eq_intended"\n')
        self.assertEqual(REPORT.mentions_in(text), set())

    def test_tactics_and_short_local_names_are_not_mentions(self):
        names = REPORT.mentions_in("theorem t : True := by\n  intro h\n  exact rfl\n")
        for word in ("intro", "exact", "rfl", "h", "by"):
            with self.subTest(word=word):
                self.assertNotIn(word, names)

    def test_short_field_uses_after_a_dot_are_mentions(self):
        names = REPORT.mentions_in("example : terminal.outcome done 0 = 1 := rfl\n")
        self.assertIn("outcome", names)
        self.assertNotIn("terminal", names)

    def test_field_after_parenthesized_receiver_is_a_mention(self):
        text = "(service bonus).firstTurnClientProfile_outcome_distribution admission"
        self.assertIn("firstTurnClientProfile_outcome_distribution", REPORT.mentions_in(text))

    def test_qualified_names_after_a_dot_are_not_split_out(self):
        self.assertNotIn("alice", REPORT.mentions_in("(.alice) x.lookup\n"))


class ReviewTests(unittest.TestCase):
    def test_import_walk_follows_imports_and_skips_packages_and_entry_files(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            sources = {"Paper": "public import Middle", "Middle": "import Leaf Mathlib",
                       "Leaf": "", "StandAlone": "-- import Paper", "VegasTests": "",
                       "Folder": "module\n/-! doc -/\npublic import Folder.Part",
                       "Folder.Part": "import Leaf\ndef part := 1"}
            for module, text in sources.items():
                path = root / f"{module.replace('.', '/')}.lean"
                path.parent.mkdir(exist_ok=True)
                path.write_text(text)
            tracked = "".join(f"{m.replace('.', '/')}.lean\0" for m in sources)
            with patch.object(REPORT.subprocess, "check_output", return_value=tracked):
                self.assertEqual(REPORT.outside_imports(root), {"StandAlone", "Folder.Part"})

    def test_missing_and_stale_reviews_are_both_reported(self):
        guide = "[First](../Vegas/First.lean) and [Old](../Vegas/Old.lean)"
        self.assertEqual(REPORT.review_errors({"Vegas.First", "Vegas.New"}, guide),
                         ["Unreviewed module: Vegas.New", "Stale review entry: Vegas.Old"])

    def test_repeated_references_and_non_source_links_do_not_change_coverage(self):
        guide = "[X](../Vegas/Game.lean) [Y](../Vegas/Game.lean) [guide](guide.md)"
        self.assertEqual(REPORT.review_errors({"Vegas.Game"}, guide), [])


if __name__ == "__main__":
    unittest.main()
