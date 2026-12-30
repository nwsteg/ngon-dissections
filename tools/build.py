"""Regenerate the 6n example certificates. Standard library, Python 3.10+."""

import json
from argparse import ArgumentParser
from pathlib import Path

from cyclo import ring
from merge import merge
from odd import odd

ROOT = Path(__file__).resolve().parents[1]
EXAMPLES = tuple(range(3, 14))
FIXED = (6, 12, 14)


def directory(n, k=None):
    return ROOT / "gallery" / f"{n}-{6 * n if k is None else k}"


def even(n, k):
    """Slice a chain of rhombi. Pair opposite strips if n divides only 2k."""
    if k < 1 or (2 * k) % n:
        raise ValueError("The even construction requires n to divide 2k")
    paired = (k % n) != 0
    m = (2 * k if paired else k) // n
    Z = ring(n)
    r = Z.roots
    chain = [Z()]
    for l in range(1, n // 2):
        chain.append(chain[-1] + m * r[l])
    shape = [*chain, *(z + 1 for z in reversed(chain))]
    loops = [shape[::-1]]
    if paired:
        # j on this chain is paired with m-1-j on the opposite chain.
        loops.append([-z - (m - 1) for z in loops[0]])
    motions = [[i, 0, 1, (j * r[i]).terms()] for i in range(k // m) for j in range(m)]
    return chain[-1] + m, loops, motions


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


def construct(n, k=None, *, use_uniform=False):
    if type(n) is not int or n < 3:
        raise ValueError("Expected at least 3 sides")
    if use_uniform and (n < 5 or n % 2 == 0):
        raise ValueError("The repeating rule needs an odd side count of at least five")
    k = 6 * n if k is None else k
    if n % 2 and k != 6 * n:
        raise ValueError("The odd generator implements six parts per side")
    if n == 3:
        vertex, loops, motions = triangle()
    elif n % 2 == 0:
        vertex, loops, motions = even(n, k)
    else:
        vertex, patches, motions = odd(n, use_uniform=use_uniform)
        loops = merge(patches)
    return {
        "n": n,
        "k": k,
        "first_vertex": vertex.terms(),
        "loops": [[p.terms() for p in loop] for loop in loops],
        "holes": [],
        "motions": motions,
    }


def write(n, folder, k=None, *, use_uniform=False):
    data = construct(n, k, use_uniform=use_uniform)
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
    parser.add_argument("n", nargs="*", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--fixed", action="store_true", help="Generate the three extra 42-part examples"
    )
    mode.add_argument(
        "--uniform",
        action="store_true",
        help="Use the repeating rule for odd n ≥ 5 and save in build/uniform (default n=7)",
    )
    args = parser.parse_args()
    if args.fixed:
        for n in FIXED:
            write(n, directory(n, 42), 42)
    elif args.uniform:
        for n in args.n or (7,):
            if n < 5 or n % 2 == 0:
                parser.error("--uniform requires odd n ≥ 5")
            write(n, ROOT / "build" / "uniform" / f"{n}-{6 * n}", use_uniform=True)
    else:
        for n in args.n or EXAMPLES:
            write(n, directory(n))
