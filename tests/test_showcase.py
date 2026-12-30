"""The four grids share timing but show different prototypes."""

import sys
import unittest
from importlib.util import find_spec
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from scene import load_scene

if find_spec("skia"):
    from showcase import FOUR, FPS, SECONDS, Polygon, panel


@unittest.skipUnless(find_spec("skia"), "Install skia-python for the film tests")
class ShowcaseMotion(unittest.TestCase):
    def test_fan_and_return(self):
        for n in FOUR:
            poly = Polygon(load_scene(n))
            fan = dict(poly.fan(8.0))
            self.assertEqual(set(fan), set(range(6 * n)))
            for p in poly.parts:
                error = max(
                    abs(fan[p.i].point(z) - p.home.point(z))
                    for loop in poly.scene.loops
                    for z in loop
                )
                self.assertLess(error, 1e-12, (n, p.i))
                self.assertEqual(poly.pose(p, 14), p.home)
        self.assertEqual(panel(7, 0), panel(7, SECONDS - 1 / FPS))

    def test_grid_and_stack(self):
        for n in FOUR:
            poly = Polygon(load_scene(n))
            grid = [poly.pose(p, 10) for p in poly.parts]
            self.assertEqual(len({p.center for p in grid}), 6 * n)
            self.assertEqual(len({p.center.real for p in grid}), n)
            self.assertEqual(len({p.center.imag for p in grid}), 6)
            self.assertEqual(
                {(p.angle, p.scale, p.flip) for p in grid},
                {(poly.target, poly.grid_scale, 1)},
            )
            stack = {poly.pose(p, 11.7) for p in poly.parts}
            self.assertEqual(len(stack), 1)
            self.assertEqual(stack.pop().center, 0j)


if __name__ == "__main__":
    unittest.main()
