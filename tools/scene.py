"""Shared scene description for the SVG figures and animated dissections."""

import json
from cmath import exp, phase
from colorsys import hsv_to_rgb, rgb_to_hsv
from dataclasses import dataclass
from math import cos, pi, sin
from pathlib import Path

# Accent, lighter and deeper shades of two hues per sector.
INKS = (
    ("A91447", "E52B57", "FF7991"),
    ("174793", "236ED8", "65ADFA"),
    ("057059", "0DA686", "5ED9A6"),
    ("B34714", "F26430", "FF9F61"),
    ("48308B", "7B51CE", "B692FA"),
    ("006E8B", "009FBE", "56D4E1"),
    ("B06D0D", "F0A614", "FFD457"),
    ("862C82", "BD45AF", "EB89D4"),
    ("116648", "58A143", "A3CD50"),
    ("193487", "5157DA", "8F99FE"),
    ("A83425", "E64535", "FF8C73"),
    ("59256D", "8A4C9B", "C591CA"),
)
ORDER = {
    3: [0, 1, 6],
    4: [1, 0, 5, 6],
    5: [0, 5, 3, 4, 2],
    6: [0, 5, 3, 4, 2, 6],
    7: [0, 1, 3, 4, 5, 6, 2],
    8: [0, 1, 3, 4, 2, 7, 5, 6],
    9: [0, 1, 3, 4, 2, 7, 5, 6, 9],
    10: [0, 1, 3, 4, 2, 7, 5, 6, 9, 8],
    11: [0, 1, 3, 4, 2, 7, 5, 6, 9, 8, 10],
    12: [0, 1, 3, 4, 2, 7, 5, 6, 9, 8, 10, 11],
}


def bounds(points):
    pts = list(points)
    l, r = min(z.real for z in pts), max(z.real for z in pts)
    b, t = min(z.imag for z in pts), max(z.imag for z in pts)
    return complex((l + r) / 2, (b + t) / 2), r - l, t - b


def compressed(x):
    return (x + pi) % (2 * pi) - pi


def ease(x, a, b):
    x = max(0, min(1, (x - a) / (b - a)))
    return x * x * x * (10 + x * (6 * x - 15))


def blend(a, b, u):
    return a + (b - a) * u


@dataclass(frozen=True)
class Pose:
    center: complex
    angle: float
    scale: float
    flip: float

    def point(self, z):
        return self.center + self.scale * exp(1j * self.angle) * complex(
            z.real * self.flip, z.imag
        )


@dataclass(frozen=True)
class Piece:
    i: int
    color: str
    home: Pose
    grid: complex
    wave: float
    row: int
    col: int


class Scene:
    """World space is y-up, with canvas corners at ±0.5 ±0.5i."""

    def __init__(self, data):
        self.n = n = data["n"]
        self.k = k = data["k"]
        roots = [exp(2j * pi * i / n) for i in range(n)]

        def val(terms):
            return sum((c * roots[j % n] for j, c in terms), 0j)

        loops = [[val(pt) for pt in loop] for loop in data["loops"]]
        v = val(data["first_vertex"])
        roll = (pi / 2 if n % 2 else pi / 2 - pi / n) - phase(v)
        factor = exp(1j * roll)
        frame = [v * r * factor for r in roots]
        center, width, height = bounds(frame)
        self.scale = scale = 0.898 / max(width, height)
        self.frame = [scale * (x - center) for x in frame]
        points = [z for l in loops for z in l]
        target = {5: pi / 3, 7: pi / 2, 9: pi / 6, 11: pi / 7}.get(n, 0)
        if n == 3:
            target = pi
        self.target = target
        c, w, h = bounds(z * exp(1j * target) for z in points)
        pivot = c * exp(-1j * target)
        self.loops = [[z - pivot for z in loop] for loop in loops]
        radius = max(abs(z - pivot) for z in points)
        self.spot = 0.775 / max(w, h)
        self.radius = radius
        if k == 42:
            cols = 7
        elif n % 2:
            cols = n if n > 3 else 6
        else:
            cols = max(
                (u for u in range(2, k) if k % u == 0),
                key=lambda u: min(1 / (u * w), u / (k * h)),
            )
        rows = k // cols
        self.cols, self.rows = cols, rows
        self.grid_scale = min(0.84 / (cols * w), 0.84 / (rows * h))
        self.turn_scale = min(0.865 / max(cols, rows) / (2 * radius), self.grid_scale)
        self.pieces = []
        used = set()
        for i, (turn, ref, sign, offset) in enumerate(data["motions"]):
            q = roots[turn] * sign * (-1 if ref else 1) * factor
            angle = target + compressed(phase(q) - target)
            x = q * (-pivot.conjugate() if ref else pivot) + factor * val(offset)
            home = Pose((x - center) * scale, angle, scale, 1 - 2 * ref)
            # Assign row by offset and column by sector. Mirrored rows alternate.
            ix = i // 6 if n != 3 else i % cols
            j = i % 6
            if k == 42 and n != 7:
                if n == 14:
                    row, col = 2 * (i % 3) + (i // 3) % 2, i // 6
                else:
                    row, col = divmod(i, 7)
            elif n > 3 and cols == n:
                row, col = (2 * (j % 3) + ref if n % 2 else j), ix
            elif n > 3 and cols == n * 2:
                row, col = j // 2, 2 * ix + j % 2
            else:
                row, col = divmod(i, cols)
            grid = complex(
                0.924 * ((col + 0.5) / cols - 0.5), 0.916 * (0.5 - (row + 0.5) / rows)
            )
            wave = (col / max(cols - 1, 1) + row / max(rows - 1, 1)) / 2
            palette = 7 if k == 42 else n
            if palette not in ORDER:
                # Successive sectors take well-separated hues.
                h = (ix * 0.6180339887498949 + 0.956 + 0.075 * (j // 3)) % 1
                rgb = hsv_to_rgb(
                    h, [0.87, 0.79, 0.61][j % 3], [0.70, 0.87, 0.98][j % 3]
                )
                value = int.from_bytes(bytes(round(x * 255) for x in rgb), "big")
                while f"{value:06X}" in used:
                    value = (value + 1) % 16777216
                color = f"{value:06X}"
            elif palette > 3:
                color_group = (ix + (j // 3) * ((palette - 1) // 2)) % palette
                ink = ORDER[palette][color_group]
                shade = [0, 1, 2, 2, 1, 0][j]
                color = INKS[ink][shade]
                if palette % 2 == 0 and palette <= 6:
                    color = INKS[ORDER[n][(ix + (j // 3)) % n]][shade]
            else:
                color = INKS[[0, 1, 2, 3, 4, 6][col]][row]
            if j >= 3 and palette > 3 and palette in ORDER:
                # A nearby hue for the other half of each sector.
                h, sat, v = rgb_to_hsv(*(c / 255 for c in bytes.fromhex(color)))
                rgb = hsv_to_rgb((h + 0.031) % 1, sat * 0.96, min(1, v * 0.98))
                color = bytes(round(x * 255) for x in rgb).hex().upper()
            if color in used:
                raise ArithmeticError("A color was assigned twice")
            used.add(color)
            self.pieces.append(Piece(i, color, home, grid, wave, row, col))
        self.focus = next(
            (p for p in self.pieces if p.color == "E52B57"), self.pieces[1]
        )
        self.pieces.sort(key=lambda p: (p == self.focus, p.wave, p.i))

    def pose(self, p, t):
        """One rigid local frame per copy. Only the camera scale is shared.

        A flip rotates a flat sheet about its local y-axis. Its orthographic
        projection has width cos(angle) times its original width.
        """
        home = p.home
        if t <= 0.52 or t >= 8.48:
            return home
        if t < 2.32:
            a = ease(t, 0.52, 2.20)
            s = ease(t, 0.52, 1.99)
            push = 0.072 * sin(pi * a)
            center = blend(home.center, p.grid, a) + push * home.center
            scale = blend(home.scale, self.turn_scale, s)
            return Pose(center, home.angle, scale, home.flip)
        if t < 4.02:
            wave = p.wave
            angle = blend(
                home.angle, self.target, ease(t, 2.32 + 0.19 * wave, 3.35 + 0.17 * wave)
            )
            flip = (
                home.flip
                if home.flip == 1
                else -cos(pi * ease(t, 2.75 + 0.18 * wave, 3.55 + 0.16 * wave))
            )
            size = blend(self.turn_scale, self.grid_scale, ease(t, 3.10, 3.82))
            return Pose(p.grid, angle, size, flip)
        if t < 5.50:
            # Gather rigid copies into one stack as the camera closes in.
            a = ease(t, 4.02, 5.50)
            b = ease(t, 4.10, 5.47)
            center = p.grid * (1 - a) * exp(1j * 0.24 * sin(pi * a))
            scale = blend(self.grid_scale, self.spot, b)
            return Pose(center, self.target, scale, 1)
        if t < 6.22:
            return Pose(0j, self.target, self.spot, 1)
        # The mirrored pieces turn over and the sectors fan back into place.
        a = ease(t, 6.22, 8.48)
        turn = ease(t, 6.48, 8.44)
        flip = 1 if home.flip == 1 else cos(pi * ease(t, 6.22, 7.34))
        size = blend(self.spot, home.scale, ease(t, 6.22, 8.05))
        angle = blend(self.target, home.angle, turn)
        center = home.center * a * exp(1j * (angle - home.angle))
        # Extra room for the corners of the square during the final turn.
        slack = {3: 0.026, 5: 0.05}.get(self.n, 0)
        zoom = 1 - slack * sin(pi * ease(t, 6.74, 8.48)) ** 2
        if self.n == 4:
            zoom = 1 - 0.22 * sin(pi * max(0, (t - 6.97) / (8.48 - 6.97))) ** 2
        return Pose(center * zoom, angle, size * zoom, flip)


def load_scene(n, k=None):
    root = Path(__file__).resolve().parents[1]
    return Scene(
        json.loads(
            (
                root / "gallery" / f"{n}-{6 * n if k is None else k}" / "bars.json"
            ).read_text()
        )
    )
