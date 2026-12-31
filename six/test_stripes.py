"""Run with python six/test_stripes.py from the repository root."""

import json
import unittest
from pathlib import Path

from boundary import check
from stripes import Plan, percent


class Stripes(unittest.TestCase):
    def test_area(self):
        for m, count, pc in [
            (1, 7, "31.8159964"),
            (4, 49, "73.5748813"),
            (128, 1883, "99.0886756"),
            (100000000, 1476941375, "99.9999988"),
        ]:
            with self.subTest(scale=m):
                plan = Plan(m)
                self.assertEqual(count, plan.count)
                self.assertEqual(pc, percent(plan.coverage))

    def test_certificate(self):
        path = Path(__file__).with_name("exact") / "stripes-7-4.json"
        data = json.loads(path.read_text())
        self.assertEqual(data, Plan(4).export())
        self.assertEqual(check(data, allow_gaps=True), "73.5748813")
        with self.assertRaisesRegex(ValueError, "declares gaps"):
            check(data)
        for field in ("prototype", "gaps"):
            with self.subTest(remove=field):
                missing = {**data, field: data[field][:-1]}
                with self.assertRaisesRegex(ValueError, "unbalanced endpoint"):
                    check(missing, allow_gaps=True)


if __name__ == "__main__":
    unittest.main()
