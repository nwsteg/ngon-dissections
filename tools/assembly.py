"""The heptagon's three motions, in the same coordinates as the other films."""

from cmath import exp, phase
from dataclasses import dataclass
from math import cos, pi

from scene import Pose, blend, bounds, ease, load_scene


@dataclass(frozen=True)
class Camera:
    at: complex = 0j
    angle: float = 0.0
    zoom: float = 1.0

    def mix(self, other, u):
        return Camera(
            blend(self.at, other.at, u),
            blend(self.angle, other.angle, u),
            blend(self.zoom, other.zoom, u),
        )

    def point(self, z):
        return (z - self.at) * self.zoom * exp(1j * self.angle)

    def project(self, pose):
        return Pose(
            self.point(pose.center),
            pose.angle + self.angle,
            pose.scale * self.zoom,
            pose.flip,
        )


class Assembly:
    """Isolate the middle translate, make three, reflect and turn the six."""

    def __init__(self):
        self.scene = load_scene(7)
        self.parts = sorted(self.scene.pieces, key=lambda p: p.i)
        # The centroid need not coincide with the center of the bounding box.
        self.origin = sum(self.scene.frame) / 7
        self.direction = phase(self.parts[2].home.center - self.parts[1].home.center)
        self.wide = Camera()
        self.close = self.fit(3, 0.794)
        self.pair = self.fit(6, 0.87)

    def fit(self, count, extent):
        unit = exp(1j * self.direction)
        c, w, h = bounds(
            part.home.point(z) / unit
            for part in self.parts[:count]
            for loop in self.scene.loops
            for z in loop
        )
        return Camera(c * unit, -self.direction, extent / max(w, h))

    def camera(self, t):
        if t < 3.3:
            return self.wide.mix(self.close, ease(t, 1.1, 1.99))
        if t < 5.26:
            return self.close.mix(self.pair, ease(t, 3.3, 4.08))
        # Center the circumcircle while the vertices sweep past the sides.
        turning = Camera(self.origin, 0, 0.968)
        if t < 5.98:
            return self.pair.mix(turning, ease(t, 5.26, 5.98))
        return turning.mix(self.wide, ease(t, 7.96, 8.44))

    def mirror(self, j, u):
        # Reflection reverses the order of the translates. In coordinates
        # along the translation direction, the turning sheet projects with
        # horizontal factor cos(pi*u) about the line x = 0.
        source = self.parts[2 - j].home
        a = exp(1j * self.direction)
        c = (source.center - self.origin) / a
        f = cos(pi * u)
        center = self.origin + a * complex(c.real * f, c.imag)
        return Pose(center, source.angle, source.scale, f)

    def rotate(self, j, turns):
        source = self.parts[j].home
        a = turns * 2 * pi / 7
        return Pose(
            self.origin + (source.center - self.origin) * exp(1j * a),
            source.angle + a,
            source.scale,
            source.flip,
        )

    def copies(self, t):
        """Yield (index, world pose, opacity), back to front."""
        if t <= 1.1 or t >= 8.03:
            fade = 1 - ease(t, 0.55, 1.1) if t < 2 else 1.0
            for part in self.scene.pieces:
                if part.i == 1 or fade > 0:
                    yield part.i, part.home, 1.0 if part.i == 1 else fade
            return
        if t > 5.9:
            # The moving group leaves a copy at each seventh of a turn.
            # Newly exposed copies start exactly under the preceding one.
            angle = 0
            for i in range(1, 7):
                start = 5.9 + (i - 1) * 0.29
                if t <= start:
                    break
                angle += ease(t, start, start + 0.68)
                for j in range(6):
                    yield 6 * i + j, self.rotate(j, angle), 1.0
        if t > 4.08:
            u = ease(t, 4.08, 5.04)
            for j in range(3):
                yield 3 + j, self.mirror(j, u), 1.0
        middle = self.parts[1].home
        if t > 2.34:
            shift = ease(t, 2.34, 3.16)
            for j in (0, 2):
                target = self.parts[j].home
                p = blend(middle.center, target.center, shift)
                yield j, Pose(p, middle.angle, middle.scale, 1), 1.0
        yield 1, middle, 1.0
