"""The hull of every patch must stay on screen in all 540 frames."""

import json
import sys
import unittest
from cmath import exp, pi
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from build import EXAMPLES, FIXED, directory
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


CASES = [(n, 6 * n) for n in EXAMPLES] + [(n, 42) for n in FIXED]


class Motion(unittest.TestCase):
    def test_home_pose_matches_certificate(self):
        # Compare every rendered corner against an independent evaluation
        # of its cyclotomic coordinate and the motion in the JSON file.
        for n, k in CASES:
            scene = load_scene(n, k)
            data = json.loads((directory(n, k) / "bars.json").read_text())
            r = exp(2j * pi / n)

            def value(terms, r=r):
                return sum((c * r**j for j, c in terms), 0j)

            v = value(data["first_vertex"])
            scale = (scene.frame[0] - scene.frame[1]) / (v * (1 - r))
            origin = scene.frame[0] - scale * v
            points = [
                (value(pt), z)
                for l, verts in zip(data["loops"], scene.loops, strict=True)
                for pt, z in zip(l, verts, strict=True)
            ]
            for part in scene.pieces:
                turn, flip, sign, offset = data["motions"][part.i]
                a, b = scale * sign * r**turn, origin + scale * value(offset)
                error = max(
                    abs(part.home.point(z) - (a * (p.conjugate() if flip else p) + b))
                    for p, z in points
                )
                self.assertLess(error, 1.0e-12, (n, k, part.i))

    def test_frame_and_stack(self):
        for n, k in CASES:
            scene = load_scene(n, k)
            pieces = scene.pieces
            self.assertEqual(len({p.color for p in pieces}), k)
            self.assertEqual(len({p.grid for p in pieces}), k)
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
