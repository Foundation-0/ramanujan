#!/usr/bin/env python3
"""Unit tests for certificates/reversible_circuit_parity_wall/verify_reversible_circuit_parity_wall.py.

Pure stdlib unittest, zero bare asserts. Run with:
    python3 -I -B tests/test_reversible_circuit_parity_wall.py
"""

from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "certificates" / "reversible_circuit_parity_wall" / "verify_reversible_circuit_parity_wall.py"

_spec = importlib.util.spec_from_file_location("verify_reversible_circuit_parity_wall", VERIFIER)
mod = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(mod)


class TestHelpers(unittest.TestCase):
    def test_perm_sign_and_cycle_type(self) -> None:
        self.assertEqual(mod.perm_sign([0, 1, 2, 3]), 1)
        self.assertEqual(mod.perm_sign([1, 0, 2, 3]), -1)
        self.assertEqual(mod.perm_sign([1, 2, 0, 3]), 1)
        self.assertEqual(mod.cycle_type([1, 2, 0, 4, 3]), (2, 3))

    def test_fwht_matches_direct_sum(self) -> None:
        a = [3, -1, 4, 1, -5, 9, 2, -6]
        direct = [sum(a[d] * (-1) ** mod.popcount(d & s) for d in range(8)) for s in range(8)]
        self.assertEqual(mod.fwht(a), direct)

    def test_t1_row_closed_form(self) -> None:
        for n in range(3, 9):
            row = mod.t1_row(n)
            self.assertEqual(sum(row), 1)
            self.assertEqual(row[0], Fraction(1, 8))
            self.assertEqual(row[1], Fraction(3, 8 * n))
            self.assertEqual(sum(1 for r in row if r != 0), sum(mod.comb(n, k) for k in range(4)))

    def test_step_weights_are_a_distribution(self) -> None:
        wires = mod.all_wires(4)
        y = (0, 5, 9)
        total = sum(k for _, k in mod.step_weights(4, 3, wires, y))
        self.assertEqual(total, len(wires) * mod.falling(8, 3))

    def test_fmt_fraction_rounds_half_up(self) -> None:
        self.assertEqual(mod.fmt_fraction(Fraction(1, 8), 2), "0.13")
        self.assertEqual(mod.fmt_fraction(Fraction(85, 2), 1), "42.5")
        self.assertEqual(mod.fmt_fraction(Fraction(3, 1), 0), "3")


class TestRefusals(unittest.TestCase):
    def test_require_raises_on_false_and_non_bool(self) -> None:
        with self.assertRaises(mod.CheckFailed):
            mod.require(False, "must fail")
        with self.assertRaises(mod.CheckFailed):
            mod.require(1, "truthy int is not accepted as a pass")

    def test_parity_mutation_is_detected(self) -> None:
        swap = (1, 0, 2, 3, 4, 5, 6, 7)  # an odd sigma
        g3 = mod.Wires(3, (0, 1, 2)).gate_perm(3, swap)
        g4 = mod.Wires(4, (0, 1, 2)).gate_perm(4, swap)
        self.assertEqual(mod.perm_sign(g3), -1)
        self.assertEqual(mod.perm_sign(g4), 1)

    def test_wrong_gap_claim_is_rejected(self) -> None:
        n = 6
        spec = mod.fwht([int(r * 8 * mod.comb(n, 3)) for r in mod.t1_row(n)])
        top = max(Fraction(v, 8 * mod.comb(n, 3)) for v in spec[1:])
        self.assertEqual(1 - top, Fraction(3, n))
        self.assertNotEqual(1 - top, Fraction(2, n))


class TestFullRun(unittest.TestCase):
    def test_verifier_exits_zero(self) -> None:
        proc = subprocess.run([sys.executable, "-I", "-B", str(VERIFIER)],
                              capture_output=True, text=True, check=False)
        self.assertEqual(proc.returncode, 0, proc.stdout[-2000:] + proc.stderr[-2000:])
        self.assertEqual(proc.stdout.strip().splitlines()[-1],
                         f"RESULT: ALL {mod.EXPECTED_CHECKS} CHECKS PASSED")


if __name__ == "__main__":
    unittest.main()
