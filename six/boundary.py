"""Exact check of a six-copy dissection or a packing with the gaps supplied.

Use --allow-gaps to permit a nonempty list of uncovered patches.
Requires the standard library and the repository's tools/cyclo.py.
Nothing is inferred from approximate numerical coordinates.
"""

import json
import sys
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from cyclo import ring, signed_area, turn


def require(test, error):
    if not test:
        raise ValueError(error)


def root(Z, n):
    """The positive nth root of unity exp(2 pi i/n) in Q[D]."""
    q = Z.order
    require(type(n) is int and n >= 3, "side count")
    if q % n == 0:
        return Z.roots[q // n]
    require(n % 4 == 2 and q % (n // 2) == 0, "target field")
    d = n // 2
    return -Z.roots[(d + 1) // 2 * (q // d)]


def convex(p):
    require(type(p) is list and len(p) >= 3, "cell")
    require(len(p) == len(set(p)), "repeated vertex")
    for a, b in zip(p, p[1:] + p[:1]):
        for c in p:
            if c != a and c != b:
                require(turn(a, b, c) > 0, "not strictly counterclockwise convex")


def balance(loops):
    """A compact oriented chain vanishes iff its endpoints cancel on each line.

    At each endpoint group nonzero incident vectors up to *unoriented*
    parallelism. No division, slope sorting or tolerance is required.
    """
    count = 0
    at = defaultdict(list)
    for p in loops:
        for a, b in zip(p, p[1:] + p[:1]):
            require(a != b, "edge of zero length")
            v = b - a
            at[a].append((v, -1))
            at[b].append((v, 1))
            count += 1
    for a, terms in at.items():
        groups = []
        for v, weight in terms:
            for g in groups:
                h = g[0] * v
                if h == h.conj():
                    g[1] += weight
                    break
            else:
                groups.append([v.conj(), weight])
        require(all(g[1] == 0 for g in groups), f"unbalanced endpoint {a.terms()}")
    return count


def percent(area, total):
    """The positive imaginary components represent twice the two areas."""
    factor = 100 * 10**7
    require(total.imag_sign() == 1 and area.imag_sign() == 1, "nonpositive area")
    require((total - area).imag_sign() >= 0, "excess area")
    lo, hi = 0, factor + 1
    while hi - lo > 1:
        m = (lo + hi) // 2
        if (factor * area - m * total).imag_sign() >= 0:
            lo = m
        else:
            hi = m
    return f"{lo // 10**7}.{lo % 10**7:07d}"


def check(data, allow_gaps=False, verbose=False):
    require(data["format"] == "ngon-boundary-v1", "format")
    q, n, scale = data["order"], data["sides"], data["scale"]
    require(type(q) is int and q >= 3, "order")
    require(type(scale) is int and scale > 0, "scale")
    Z = ring(q)
    d = Z.roots[1]
    a = Z.sparse(data["centre"])
    step = root(Z, n)
    target = [Z(scale)]
    for _ in range(n - 1):
        target.append(step * target[-1])
    require(step * target[-1] == target[0], "target does not close")

    def read(cells):
        require(type(cells) is list, "cell list")
        out = []
        for p in cells:
            require(type(p) is list, "cell type")
            cell = [Z.sparse(z) for z in p]
            convex(cell)
            out.append(cell)
        return out

    prototype = read(data["prototype"])
    require(prototype, "empty prototype")
    gaps = read(data["gaps"])
    require(allow_gaps or not gaps, "this certificate declares gaps")

    # Compare all six oriented copies plus the indicated gaps to the target.
    loops = [target[::-1], *gaps]
    for p in prototype:
        for _ in range(3):
            loops.append(p)
            loops.append([z.conj() for z in reversed(p)])
            p = [a + d * (z - a) for z in p]
    edges = balance(loops)

    total = signed_area(target)
    occupied = 6 * sum((signed_area(p) for p in prototype), Z())
    missing = sum((signed_area(p) for p in gaps), Z())
    require((total - occupied - missing).imag_sign() == 0, "area balance")
    coverage = percent(occupied, total)
    if verbose:
        status = "PACKING WITH GAPS" if gaps else "EXACT SIX-PART DISSECTION"
        print(
            f"PASS  {status}. n={n}, q={q}, {len(prototype)} cells per copy, "
            f"{len(gaps)} gap cells, {edges} directed edges. "
            f"Coverage {coverage}% rounded down."
        )
    return coverage


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("files", nargs="+", type=Path)
    cli.add_argument("--allow-gaps", action="store_true")
    args = cli.parse_args()
    for path in args.files:
        check(json.loads(path.read_text()), allow_gaps=args.allow_gaps, verbose=True)
