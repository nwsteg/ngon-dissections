"""The hull of every patch must stay on screen in all 540 frames."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from build import EXAMPLES
from scene import load_scene


def hull(points):
    pts = sorted(set(points), key=lambda z: (z.real, z.imag))

    def chain(seq):
        out = []
        for z in seq:
            while (
                len(out) > 1
                and ((out[-1] - out[-2]).conjugate() * (z - out[-1])).imag <= 0
            ):
                out.pop()
            out.append(z)
        return out

    return chain(pts)[:-1] + chain(reversed(pts))[:-1]


class Motion(unittest.TestCase):
    def test_frame_and_stack(self):
        for n in EXAMPLES:
            scene = load_scene(n)
            pieces = scene.pieces
            self.assertEqual(len({p.color for p in pieces}), 6 * n)
            self.assertEqual(len({p.grid for p in pieces}), 6 * n)
            self.assertEqual(len({scene.pose(p, 5.83) for p in pieces}), 1)
            self.assertTrue(
                all(scene.pose(p, 0) == scene.pose(p, 539 / 60) for p in pieces)
            )
            poly = hull(z for loop in scene.loops for z in loop)
            for i in range(540):
                poses = [scene.pose(p, i / 60) for p in pieces]
                self.assertEqual(len({pose.scale for pose in poses}), 1)
                extent = max(
                    max(abs(x.real), abs(x.imag))
                    for pose in poses
                    for x in (pose.point(z) for z in poly)
                )
                self.assertLess(extent, 0.48, (n, i, extent))


if __name__ == "__main__":
    unittest.main()
