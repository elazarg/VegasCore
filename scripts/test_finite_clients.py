"""Exact synthesis and runtime regressions on small finite tables."""

import copy
import importlib.util
import json
import os
import shutil
import unittest
from fractions import Fraction
from pathlib import Path

from finite_clients.cuts import below, read

QEP = os.environ.get("VEGAS_QEPCAD") or shutil.which("qepcad")
SOLVER = bool(QEP and importlib.util.find_spec("sympy"))
ROOT = {"coefficients": [-1, 0, 2], "lower": "1/2", "upper": "3/4"}


class CutRuntimeTests(unittest.TestCase):
    def test_orientation_and_boundaries(self):
        reversed_sign = dict(ROOT, coefficients=[1, 0, -2])
        for cut in [ROOT, reversed_sign]:
            for k in range(17):
                q = Fraction(k, 16)
                self.assertEqual(below(q, cut), 2 * q * q < 1)
        self.assertEqual(read(["0", "1/2", "1/2", "1"], [0, 0]), 1)
        self.assertEqual(read(["0", "1/2", "1/2", "1"], [1, 1]), 3)
        self.assertIsNone(read([ROOT], [1, 0]))
        self.assertEqual(read([ROOT], [0]), 0)
        self.assertEqual(read([], []), 0)
        self.assertEqual(read(["0", "1"], []), 1)


class SolverTests(unittest.TestCase):
    def test_required_solver_is_present(self):
        if os.environ.get("VEGAS_REQUIRE_SOLVER"):
            self.assertTrue(SOLVER, "QEPCAD B or SymPy is missing")


@unittest.skipUnless(SOLVER, "requires QEPCAD B and SymPy")
class ExactCompilerTests(unittest.TestCase):
    def compile(self, data, **options):
        from finite_clients.compiler import compile_tables
        return compile_tables(data, QEP, timeout=25, **options)

    @staticmethod
    def binary():
        a, b = ["a", 0, 0], ["a", 0, 1]
        return {"rows": [{"player": 0, "choices": 2, "histories": [0]}],
                "reach": [[], [a], [b]], "runs": [[[1, [a]], [2, [b]]], [[1, []]], [[2, []]]],
                "payoffs": [[0, 0, 0]], "equilibrium": True}

    def test_joint_algebraic_selection(self):
        game = self.binary()
        atom = ["action", 0, 0, 0]
        data = {"constants": [ROOT], "games": [game, game], "clients": [[0, 0], [1, 0]],
                "equalities": [[["*", 2, atom, atom], 1],
                               [["+", atom, ["run", 1, 0, 1]], 1],
                               [atom, ["c", 0]]]}
        first, second = self.compile(data)
        for k in range(33):
            q = Fraction(k, 32)
            self.assertEqual(below(q, first[0]), 2*q*q < 1)
            self.assertEqual(below(q, second[0]), 2*(1-q)*(1-q) > 1)

    def test_missing_continuation_is_rejected(self):
        game = self.binary()
        game["payoffs"] = [[0, 0, 1]]
        data = {"constants": [], "games": [game], "clients": [[0, 0]]}
        self.assertEqual(self.compile(data), [["0"]])
        game["runs"][0].pop()
        with self.assertRaisesRegex(ValueError, "history 0 do not have mass one"):
            self.compile(data)

    def test_algebraic_chance_must_have_mass_one(self):
        game = {"rows": [], "reach": [[], [["c", 0]], [["c", 1]]],
                "runs": [[[1, [["c", 0]]], [2, [["c", 1]]]], [[1, []]], [[2, []]]],
                "payoffs": [], "equilibrium": True}
        other = {"coefficients": [1, -4, 2], "lower": "1/4", "upper": "1/2"}
        data = {"constants": [ROOT, other], "games": [game], "clients": []}
        self.assertEqual(self.compile(data), [])
        data["constants"][1] = "1/4"
        with self.assertRaisesRegex(ValueError, "no solution"):
            self.compile(data)

    def test_off_path_posterior(self):
        # Entering is strictly dominated. Conditional on entry, nature chooses
        # one of two histories in the next player's single information set.
        a, b = ["a", 0, 0], ["a", 0, 1]
        c, d = ["c", 0], ["c", 1]
        g = {"rows": [{"player": 0, "choices": 2, "histories": [0]},
                      {"player": 1, "choices": 1, "histories": [3, 4]}],
             "reach": [[], [a], [b], [b, c], [b, d], [b, c], [b, d]],
             "runs": [[[1, [a]], [5, [b, c]], [6, [b, d]]], [[1, []]], [[5, [c]], [6, [d]]],
                      [[5, []]], [[6, []]], [[5, []]], [[6, []]]],
             "payoffs": [[0, 1, 0, 0, 0, 0, 0], [0]*7], "equilibrium": True}
        data = {"games": [g], "constants": ["1/3", "2/3"], "clients": [[0, 0], [0, 1]],
                "equalities": [[["belief", 0, 1, 0], "1/3"]]}
        self.assertEqual(self.compile(data), [["1"], []])
        wrong = copy.deepcopy(data)
        wrong["equalities"][0][1] = "1/2"
        with self.assertRaisesRegex(ValueError, "no solution"):
            self.compile(wrong)

    def test_two_off_path_posteriors_share_one_tremble(self):
        stop, left, right = (["a", 0, j] for j in range(3))
        g = {"rows": [{"player": 0, "choices": 3, "histories": [0]},
                      {"player": 1, "choices": 1, "histories": [2, 3]},
                      {"player": 2, "choices": 1, "histories": [2, 3]}],
             "reach": [[], [stop], [left], [right], [left], [right]],
             "runs": [[[1, [stop]], [4, [left]], [5, [right]]], [[1, []]], [[4, []]],
                      [[5, []]], [[4, []]], [[5, []]]],
             "payoffs": [[0]*6 for _ in range(3)], "equilibrium": True}
        data = {"games": [g], "constants": [], "clients": [],
                "equalities": [[["action", 0, 0, 0], 1], [["belief", 0, 1, 0], "1/4"],
                               [["belief", 0, 2, 0], "3/4"]]}
        # Both limits are attainable individually. The two observers see the
        # same pair of hidden histories, so the limits must agree jointly.
        with self.assertRaisesRegex(ValueError, "no solution"):
            self.compile(data)
        data["equalities"][-1][1] = "1/4"
        self.assertEqual(self.compile(data), [])

    def test_ledger_fidelity_maps(self):
        path = Path(__file__).parent / "finite_clients/examples/retained-row.json"
        data = json.loads(path.read_text())
        self.assertEqual(self.compile(data), [["2/3"]])
        data["fidelity"]["root"]["forbidden"].append(1)
        with self.assertRaisesRegex(ValueError, "no solution"):
            self.compile(data)

    def test_joint_rational_witness_preserves_projection(self):
        path = Path(__file__).parent / "finite_clients/examples/retained-row.json"
        data = json.loads(path.read_text())
        result = self.compile(data, rational_witness=True)
        self.assertEqual(result["clients"], [["2/3"]])
        native, effective, raw = (g[0] for g in result["games"])
        self.assertEqual(native["action"], effective["action"])
        self.assertEqual(raw["action"], list(reversed(native["action"])))
        self.assertEqual(raw["weight"], raw["action"])
        self.assertEqual(raw["belief"], ["1"])
        self.assertNotIn("order", effective)

    def test_weighted_and_ranked_off_path_witness(self):
        stop, left, right = (["a", 0, j] for j in range(3))
        game = {"rows": [{"player": 0, "choices": 3, "histories": [0]},
                         {"player": 1, "choices": 1, "histories": [2, 3]}],
                "reach": [[], [stop], [left], [right]],
                "runs": [[[1, [stop]], [2, [left]], [3, [right]]], [[1, []]], [[2, []]], [[3, []]]],
                "payoffs": [[0]*4 for _ in range(2)], "equilibrium": True}
        data = {"games": [game], "constants": [], "clients": [],
                "equalities": [[["action", 0, 0, 0], 1], [["belief", 0, 1, 0], "1/4"]]}
        first, second = self.compile(data, rational_witness=True)["games"][0]
        _, a, b = map(Fraction, first["weight"])
        self.assertGreater(a, 0)
        self.assertEqual(b, 3*a)
        self.assertEqual(second["minimum"], 1)

        data["equalities"][-1][1] = 1
        with self.assertRaisesRegex(ValueError, "supplied orders"):
            self.compile(data, rational_witness=True)
        game["trembleOrders"] = [[0, 1, 2], [0]]
        first, second = self.compile(data, rational_witness=True)["games"][0]
        self.assertEqual(first["order"], [0, 1, 2])
        self.assertEqual(second["belief"], ["1", "0"])

    def test_empty_request_still_checks_constraints(self):
        with self.assertRaisesRegex(ValueError, "no solution"):
            self.compile({"games": [], "constants": [], "equalities": [[1, 2]], "clients": []})
