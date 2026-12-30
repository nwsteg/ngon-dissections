"""Check one prototype, congruence, area and exact coverage, without the generator."""

import json
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import pairwise
from pathlib import Path

from cyclo import ring, signed_area, turn


def meet(a, b, c, d):
    """Do the two closed segments meet, even at one point?"""

    def between(p, q, x):
        return ((x - p).conj() * (x - q)).real_sign() <= 0

    x, y, z, w = turn(a, b, c), turn(a, b, d), turn(c, d, a), turn(c, d, b)
    if x * y < 0 and z * w < 0:
        return True
    return (
        (not x and between(a, b, c))
        or (not y and between(a, b, d))
        or (not z and between(c, d, a))
        or (not w and between(c, d, b))
    )


def simple(loop):
    if len(loop) < 3 or len(set(loop)) != len(loop):
        raise ValueError("Short loop or repeated vertex")
    for i, b in enumerate(loop):
        a, c = loop[i - 1], loop[(i + 1) % len(loop)]
        if not turn(a, b, c) and ((a - b).conj() * (c - b)).real_sign() >= 0:
            raise ValueError("Backtracking edges")
    edges = list(pairwise(loop + [loop[0]]))
    for i, (a, b) in enumerate(edges):
        for j in range(i + 2, len(edges)):
            if not i and j == len(edges) - 1:
                continue
            if meet(a, b, *edges[j]):
                raise ValueError("Self-intersection")
    if signed_area(loop).imag_sign() != 1:
        raise ValueError("Loop must have positive area")


@lru_cache(maxsize=65536, typed=True)
def direction(d):
    """The unoriented direction d / conj(d) is a 2nth root in these examples."""
    dc = d.conj()
    if d == type(d)():
        raise ValueError("Zero edge")
    for u in d.roots:
        if dc * u == d:
            return u
        if dc * u == -d:
            return -u
    raise ValueError("Unexpected edge direction")


def jumps(loops):
    """Record endpoint changes in signed multiplicity along each line."""
    out = Counter()
    for loop in loops:
        for a, b in pairwise(loop + [loop[0]]):
            w = direction(b - a)
            out[a, w] += 1
            out[b, w] -= 1
    return {key: c for key, c in out.items() if c}


def verify(data):
    n, k = data["n"], data["k"]
    moves = data["motions"]
    if type(k) is not int or k < 2 or len(moves) != k or data.get("holes"):
        raise ValueError("Invalid number of motions or unsupported holes")
    Z = ring(n)
    v = Z.sparse(data["first_vertex"])
    frame = [v * r for r in Z.roots]
    if v == Z():
        raise ValueError("Degenerate frame")
    loops = [[Z.sparse(p) for p in loop] for loop in data["loops"]]
    for loop in loops:
        simple(loop)
    area = sum(map(signed_area, loops), Z())
    if (signed_area(frame) - k * area).imag_sign() != 0:
        raise ValueError("Area mismatch")
    target = Counter(jumps([frame]))
    base = jumps(loops)
    # Transport the signed boundary of the prototype. Reverse orientation
    # after reflection. A vertex and direction specify one line exactly.
    for j, (i, ref, sign, offset) in enumerate(moves):
        if (
            not all(type(t) is int for t in (i, ref, sign))
            or ref not in (0, 1)
            or sign not in (-1, 1)
        ):
            raise ValueError("Invalid isometry")
        if j == k - 1 and not any(target.values()):
            raise ValueError("Omitted copy went undetected")
        a, b = sign * Z.roots[i % n], Z.sparse(offset)
        aa = a * a
        points = {}
        directions = {}
        for (p, w), weight in base.items():
            if p not in points:
                points[p] = a * (p.conj() if ref else p) + b
            if w not in directions:
                directions[w] = aa * (w.conj() if ref else w)
            target[points[p], directions[w]] -= -weight if ref else weight
    if any(target.values()):
        raise ValueError("Boundary mismatch")
    return len(loops), sum(map(len, loops))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="*", type=Path)
    paths = parser.parse_args().paths or sorted(
        (Path(__file__).resolve().parents[1] / "gallery").glob("*/*.json")
    )
    if not paths:
        raise SystemExit("No certificates found")
    for path in paths:
        data = json.loads(path.read_text())
        count, vertices = verify(data)
        print(
            f"{data['n']:2d} sides, {data['k']:2d} parts, {count:3d} simple outlines, "
            f"{vertices:4d} corners. Area and boundary exact. Omission detected.",
            flush=True,
        )
