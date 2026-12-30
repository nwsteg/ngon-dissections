"""Run with python -m unittest discover -s tests from the project root."""

import json
import sys
import unittest
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from boards import cells, expand, missing, tile
from build import EXAMPLES, FIXED, construct, directory
from cyclo import ring
from odd import word
from verify import simple, verify


def example(n):
    return json.loads((directory(n) / "bars.json").read_text())


class Geometry(unittest.TestCase):
    def test_regeneration_and_exact_checks(self):
        for n in EXAMPLES:
            with self.subTest(n=n):
                data = example(n)
                self.assertEqual(data, construct(n))
                self.assertEqual(6 * n, data["k"])
                verify(data)

    def test_same_count(self):
        for n in FIXED:
            with self.subTest(n=n):
                saved = json.loads((directory(n, 42) / "bars.json").read_text())
                self.assertEqual(saved, construct(n, 42))
                self.assertEqual(saved["k"], 42)
                verify(saved)

    def test_uniform_seven(self):
        data = construct(7, use_uniform=True)
        path = Path(__file__).resolve().parents[1] / "proof" / "uniform-7-42.json"
        self.assertEqual(data, json.loads(path.read_text()))
        self.assertNotEqual(data["loops"], example(7)["loops"])
        self.assertEqual(data["k"], 42)
        self.assertEqual(verify(data), (152, 611))

    def test_uniform_domain(self):
        for n in (3, 4, 8):
            with self.assertRaisesRegex(ValueError, "odd side count"):
                construct(n, use_uniform=True)

    def test_ring(self):
        for n in range(3, 25):
            Z = ring(n)
            r = Z.roots[1]
            self.assertEqual(sum(Z.roots), Z())
            self.assertEqual(r * r.conj(), Z(1))
            self.assertEqual(r.imag_sign(), 1)
            self.assertEqual((r - r.conj()).real_sign(), 0)
            self.assertEqual((r + r.conj()).imag_sign(), 0)
            for j in range(n):
                self.assertEqual(Z.roots[j] * r, Z.roots[(j + 1) % n])
                self.assertEqual(
                    Z.roots[j].imag_sign(),
                    0 if (2 * j) % n == 0 else 1 if 2 * j < n else -1,
                )

    def test_triple_rule(self):
        # Joins can see only two places into the next word, always 02.
        for h in range(1, 10):
            digits = list(map(int, word(h) + "02"))
            self.assertEqual(len(digits), 2 * h + 3)
            self.assertEqual(digits[:2], [0, 2])
            self.assertLess(digits[2 * h - 1], 5)
            carries = [0, 1] * h + [1, 0]
            for j in range(2 * h + 1):
                for delta in (1, 2):
                    gap = digits[j] + sum(carries[j : j + delta]) - digits[j + delta]
                    self.assertGreaterEqual(abs(gap), 2, (h, j, delta))

    def test_board_words(self):
        # All orders of M notches and M-1 single columns.
        for k in range(2, 8):
            for m in range(1, 8):
                length = k * m
                board = cells(length - 1)
                for pattern in combinations(range(2 * m - 1), m):
                    starts = tuple(i + j * (k - 2) for j, i in enumerate(pattern))
                    occupied = expand(k, tile(length, k, starts))
                    self.assertEqual(len(set(occupied)), len(occupied))
                    self.assertEqual(set(occupied), board - missing(length, k, starts))

    def test_invalid_board(self):
        for starts in [(0, 1, 6), (-1, 3, 6), (0, 3, 7), (0, 6)]:
            with self.assertRaises(ValueError):
                tile(9, 3, starts)

    def test_reject_displaced_whole_part(self):
        # Counts, congruence and area all survive this corruption.
        data = example(7)
        data["motions"][0][3].append([0, 1])
        with self.assertRaisesRegex(ValueError, "Boundary mismatch"):
            verify(data)

    def test_reject_reversed_loop(self):
        data = example(5)
        data["loops"][0].reverse()
        with self.assertRaisesRegex(ValueError, "positive area"):
            verify(data)

    def test_reject_self_intersections(self):
        Z = ring(4)
        i = Z.roots[1]
        with self.assertRaisesRegex(ValueError, "Self-intersection"):
            simple([Z(), Z(3), 3 * i, 3 + 3 * i])


if __name__ == "__main__":
    unittest.main()
