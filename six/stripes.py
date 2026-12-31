"""Exact seven-step packings, using only Python and tools/cyclo.py.

Compute the coverage and number of patches without enumerating the
stripes. With --save, also export every polygon and have boundary.py
verify the six congruent images and every gap independently.
"""

import json
from argparse import ArgumentParser
from functools import cmp_to_key
from math import lcm
from pathlib import Path

from algebraic import clip, difference, field, mirror
from boundary import check, require

Z, Q = field(7)
D = [Q(w) for w in Z.roots]
G = (D[3] + D[4]) / 2
M = (1 + D[1]) / 2
ZERO, ONE = Q(0), Q(1)


def real(z):
    return (z + z.conj()) / 2


def sign(x):
    require(x == x.conj(), "expected a real value")
    return x.n.real_sign()


def compare(x, y):
    return sign(x - y)


def floor(x):
    # Find a bracket without floating point, even at a stripe boundary.
    a, b = -1, 1
    while sign(x - a) < 0:
        a *= 2
    while sign(x - b) >= 0:
        b *= 2
    while a + 1 < b:
        mid = (a + b) // 2
        if sign(x - mid) < 0:
            b = mid
        else:
            a = mid
    return a


def percent(x, digits=7):
    ten = 10**digits
    q = floor(x * (100 * ten))
    return f"{q // ten}.{q % ten:0{digits}d}"


def minima(orientation):
    """Largest common triangle allowed by the 21 sector tests.

    Coordinates are in the basis (1, M) of the unrotated wedge.
    For each perturbation y (per unit d), lambda(z)+d lambda(y)
    must stay nonnegative in all three barycentric coordinates.
    """
    w = D[orientation]
    lower = [ZERO, ZERO, ZERO]
    for i in range(7):
        for j in range(3):
            s = sum(D[(4 - h) % 7] for h in range(1, j + 1))
            t = sum(D[(4 - j - h) % 7] for h in range(1, i + 1))
            y = (ZERO + s - t) * w.conj()
            v = (y - y.conj()) / (M - M.conj())
            u = y - v * M
            for h, f in enumerate((-u - v, u, v)):
                if sign(lower[h] + f) < 0:
                    lower[h] = -f
    return lower


def sum_squares(a, count):
    """Sum (a+3*i)^2 for i from 0 through count-1."""
    return (
        a * a * count
        + a * (3 * count * (count - 1))
        + 3 * count * (count - 1) * (2 * count - 1) // 2
    )


def fraction(phases, color):
    """Triangle fraction with floor(phase) = color mod 3.

    Sum the quadratic cumulative distribution at right endpoints minus
    the same sum at left endpoints. All three phases must be distinct.
    """
    last = -floor(-phases[-1]) - 1
    last -= (last - color) % 3

    def partial(x):
        start = floor(x) + 1
        start += (color - start) % 3
        return sum_squares(start - x, max(0, (last - start) // 3 + 1))

    value = ZERO
    for i, x in enumerate(phases):
        delta = (x - phases[i - 1]) * (x - phases[i - 2])
        value += (partial(x - 1) - partial(x)) / delta
    return value


class Plan:
    def __init__(self, m, orientation=4):
        require(type(m) is int and m > 0, "positive integer scale")
        require(orientation in (0, 1, 3, 4, 5, 6), "take distinct vertex phases")
        self.m = m
        w = D[orientation]
        self.wedge = [ZERO, w, w * M]
        # b = 1/(24 m sin(4 pi/7)), d = 2 b sin(pi/7)
        self.d = ONE / (-12 * m * (D[3] + D[4]) * (D[1] + D[6]))
        self.centre = -self.d * D[4] / (1 - D[1])
        require(self.centre.conj() == -self.centre, "vertical centre")
        require(self.centre.imag() == 1, "upper centre")
        require(sign(self.d) > 0, "positive spacing")
        lower = minima(orientation)
        self.factor = 1 - self.d * sum(lower)
        require(sign(self.factor) > 0, "empty inner triangle")
        offset = w * self.d * (lower[1] + M * lower[2])
        self.triangle = [offset + self.factor * x for x in self.wedge]
        self.phases = sorted(map(self.phase, self.triangle), key=cmp_to_key(compare))
        require(len(set(self.phases)) == 3, "parallel edge")
        self.fractions = [fraction(self.phases, i) for i in range(3)]
        require(sum(self.fractions) == ONE, "stripe fractions do not sum to one")
        require(all(sign(x) >= 0 for x in self.fractions), "negative fraction")
        self.color = max(range(3), key=lambda i: cmp_to_key(compare)(self.fractions[i]))
        self.coverage = 3 * self.fractions[self.color] * self.factor * self.factor
        require(sign(1 - self.coverage) > 0, "expected positive gap")
        self.first = floor(self.phases[0])
        self.last = -floor(-self.phases[2]) - 1
        self.count = 7 * (
            1 + (self.last - self.first - (self.color - self.first) % 3) // 3
        )

    def phase(self, z):
        return real(D[1] * z) / (2 * G * self.d)

    def band(self, p, h):
        """Clip to h <= phase <= h+1. Boundaries are included."""
        f = D[6] * (2 * G * self.d)
        g = D[1] - D[6]
        v = f * g
        a, b = f * h, f * (h + 1)
        return clip(clip(p, a, a - v), b, b + v)

    def strips(self):
        for h in range(self.first, self.last + 1):
            if h % 3 == self.color:
                p = self.band(self.triangle, h)
                require(p, "expected a nondegenerate stripe")
                yield p

    def turn(self, p, i, j=0):
        a = self.centre
        return [a + D[i] * (D[j] * (z + a) - 2 * a) for z in p]

    def prototype(self):
        for p in self.strips():
            for i in (1, 4):
                for j in range(3):
                    yield self.turn(p, i, j)
            yield mirror(self.turn(p, 0, 2))

    def gaps(self):
        # In sector k undo T^k. In each full-width band there is only
        # one possible patch, with j fixed by the colour. Subtract its
        # triangle from the band instead of intersecting every pair.
        for k in range(7):
            undo = self.turn([D[k] * z for z in self.wedge], (-k) % 7)
            ph = sorted(map(self.phase, undo), key=cmp_to_key(compare))
            delta = [ZERO, 2 * self.d * D[3], 2 * self.d * (D[3] + D[2])]
            for j in range(3):
                require(self.phase(delta[j]) == Q(j), "wrong shift")
            for h in range(floor(ph[0]), -floor(-ph[-1])):
                p = self.band(undo, h)
                j = (h - self.color) % 3
                for hole in difference(p, [z + delta[j] for z in self.triangle]):
                    cell = self.turn(hole, k)
                    yield cell
                    yield mirror(cell)

    def export(self):
        prototype = list(self.prototype())
        require(len(prototype) == self.count, "patch count")
        gaps = list(self.gaps())
        scale = lcm(self.centre.d, *(z.d for p in prototype + gaps for z in p))

        def code(z):
            return (z.n * (scale // z.d)).terms()

        data = {
            "format": "ngon-boundary-v1",
            "order": 7,
            "sides": 7,
            "scale": scale,
            "centre": code(self.centre),
            "prototype": [[code(z) for z in p] for p in prototype],
            "gaps": [[code(z) for z in p] for p in gaps],
        }
        verified = check(data, allow_gaps=True, verbose=True)
        require(
            verified == percent(self.coverage), "coverage disagrees with boundary sum"
        )
        return data


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("m", type=int, nargs="+")
    cli.add_argument("--save", type=Path, help="output directory for full certificates")
    cli.add_argument("--digits", type=int, default=7)
    args = cli.parse_args()
    if args.digits < 1:
        cli.error("specify at least one decimal place")
    for m in args.m:
        plan = Plan(m)
        print(
            f"m={m}  patches per copy={plan.count}  "
            f"coverage={percent(plan.coverage, args.digits)}% rounded down",
            flush=True,
        )
        if args.save:
            args.save.mkdir(parents=True, exist_ok=True)
            output = args.save / f"stripes-7-{m}.json"
            output.write_text(json.dumps(plan.export(), separators=(",", ":")) + "\n")
