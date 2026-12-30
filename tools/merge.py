"""Choose compatible mirrors and remove internal edges by exact subdivision."""

from collections import defaultdict
from functools import cmp_to_key, lru_cache
from itertools import pairwise

from cyclo import signed_area, turn


@lru_cache(maxsize=65536, typed=True)
def line_factor(d):
    """Edges lie at multiples of pi/(2n), so d/conj(d) is a 2nth root."""
    dc = d.conj()
    for root in d.roots:
        prod = root * dc
        if prod == d:
            return root
        if prod == -d:
            return -root
    raise ValueError(f"Unexpected direction {d}")


def fragments(polys):
    """Yield a directed elementary edge and the adjacent cell indices."""
    lines = defaultdict(list)
    for i, loop in enumerate(polys):
        for a, b in pairwise(loop + [loop[0]]):
            if a == b:
                raise ValueError("Zero-length edge")
            w = line_factor(b - a)
            lines[w, a - w * a.conj()].append((a, b, i))
    for (w, _), edges in lines.items():
        pts = {p for a, b, _ in edges for p in [a, b]}
        if w == -w.roots[0]:
            key = cmp_to_key(lambda p, q: (p - q).imag_sign())
        else:
            key = cmp_to_key(lambda p, q: (p - q).real_sign())
        pts = sorted(pts, key=key)
        idx = {p: i for i, p in enumerate(pts)}
        adj = [[] for _ in pts]
        for a, b, i in edges:
            l, r = idx[a], idx[b]
            for j in range(min(l, r), max(l, r)):
                adj[j].append((i, l < r))
        for j, (a, b) in enumerate(pairwise(pts)):
            if adj[j]:
                yield a, b, adj[j]


def reflect(loop):
    return [-p.conj() for p in reversed(loop)]


def choose(polys, prefer_left=False):
    """The two placements of any middle patch have the same full orbit.

    A spanning forest of the adjacency graph connects each possible cluster
    of patches. A cycle that crosses the mirror may force a remaining seam.
    """
    graph = defaultdict(list)
    both = [q for p in polys for q in [p, reflect(p)]]
    for a, b, occ in fragments(both):
        if len(occ) == 1:
            continue
        if len(occ) != 2 or occ[0][1] == occ[1][1]:
            raise ValueError("Overlapping edges")
        i, j = [t // 2 for t, _ in occ]
        if i == j:
            continue
        parity = (occ[0][0] ^ occ[1][0]) & 1
        graph[i].append((j, parity))
        graph[j].append((i, parity))
    mirrors = {}
    parts = []
    for i in range(len(polys)):
        if i in mirrors:
            continue
        mirrors[i] = 0
        todo = [i]
        for t in todo:
            for j, p in graph[t]:
                if j not in mirrors:
                    mirrors[j] = mirrors[t] ^ p
                    todo.append(j)
        if (
            prefer_left
            and sum(
                (z for j in todo for z in both[2 * j + mirrors[j]]), type(polys[0][0])()
            ).real_sign()
            > 0
        ):
            for j in todo:
                mirrors[j] ^= 1
        parts.append([both[2 * j + mirrors[j]] for j in todo])
    return parts


def simplify(loop):
    return [
        p for i, p in enumerate(loop) if turn(loop[i - 1], p, loop[(i + 1) % len(loop)])
    ]


def dissolve(cells):
    """Trace the counterclockwise boundary of an edge-connected cluster."""
    next_point = defaultdict(list)
    for a, b, occ in fragments(cells):
        if len(occ) == 2:
            if occ[0][1] == occ[1][1]:
                raise ValueError("Overlapping edges")
        elif len(occ) == 1:
            x, y = (a, b) if occ[0][1] else (b, a)
            next_point[x].append(y)
        else:
            raise ValueError("Non-manifold edge")
    loops = []
    while next_point:
        start = min(next_point)
        path = [start]
        while True:
            a = path[-1]
            options = next_point[a]
            if len(options) != 1:
                raise ValueError(f"Non-simple junction with {len(options)} exits")
            b = options[0]
            del next_point[a]
            if b == start:
                break
            path.append(b)
        loops.append(simplify(path))
    return loops


def merge(polys):
    parts = choose(polys, prefer_left=True)
    outlines = [loop for part in parts for loop in dissolve(part)]
    if not all(signed_area(loop).imag_sign() > 0 for loop in outlines):
        raise ValueError("A hole needs separate handling")
    return outlines
