"""Regenerate the 6n example certificates. Standard library, Python 3.10+."""

import json
from argparse import ArgumentParser
from pathlib import Path

from cyclo import ring
from merge import merge
from odd import odd

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = tuple(range(3, 14))


def directory(n):
    return ROOT / "gallery" / f"{n}-{6 * n}"


def even(n):
    """A chain of rhombi, sliced into six translated strips."""
    Z = ring(n)
    r = Z.roots
    chain = [Z()]
    for l in range(1, n // 2):
        chain.append(chain[-1] + 6 * r[l])
    shape = [*chain, *(z + 1 for z in reversed(chain))]
    motions = [[i, 0, 1, (j * r[i]).terms()] for i in range(n) for j in range(6)]
    return chain[-1] + 6, [shape[::-1]], motions


def triangle():
    """A 3x3 subdivision, followed by a median in each small triangle."""
    Z = ring(3)
    u, v = [2 * (r - 1) for r in Z.roots[1:]]
    motions = []
    for sign in [1, -1]:
        shift = int(sign < 0)
        for x in range(3 - shift):
            for y in range(3 - shift - x):
                p = 6 + (x + shift) * u + (y + shift) * v
                motions.extend([0, f, sign, p.terms()] for f in [0, 1])
    return Z(6), [[Z(), u, Z(-3)]], motions


def construct(n):
    if type(n) is not int or n < 3:
        raise ValueError("Expected at least 3 sides")
    if n == 3:
        vertex, loops, motions = triangle()
    elif n % 2 == 0:
        vertex, loops, motions = even(n)
    else:
        vertex, patches, motions = odd(n)
        loops = merge(patches)
    return {
        "n": n,
        "k": 6 * n,
        "first_vertex": vertex.terms(),
        "loops": [[p.terms() for p in loop] for loop in loops],
        "holes": [],
        "motions": motions,
    }


def write(n, folder):
    data = construct(n)
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / "bars.json"
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    print(
        f"{n:2d} sides, {len(data['motions']):2d} parts, {len(data['loops'])} outlines, "
        f"{sum(map(len, data['loops']))} corners",
        flush=True,
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int, default=EXAMPLES)
    for n in parser.parse_args().n:
        write(n, directory(n))
