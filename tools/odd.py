"""Six congruent parts per side for the odd examples."""

from functools import cmp_to_key
from itertools import pairwise

from boards import cells, expand, missing, tile
from cyclo import positive, ring

K = 3
N = K * K


def mirror(z):
    return -z.conj()


def real_order(seq):
    return sorted(seq, key=cmp_to_key(lambda a, b: (a - b).real_sign()))


def frac(a):
    """Here the input is a small real algebraic integer."""
    i = 0
    while (a - i).real_sign() < 0:
        i -= 1
    while (a - i - 1).real_sign() >= 0:
        i += 1
    return i, a - i


# One integer shift for each interval between consecutive fractional
# parts of j*d, -t <= j <= t. The sweep below checks these witnesses.
SHIFTS = {
    5: [1, 0, 0, 5, 3, 2, 2],
    9: [3, 1, 0, 5, 4, 3, 2, 5, 0, 5, 3, 2, 1, 0, 5, 0, 3],
    11: [2, 5, 2, 5, 0, 5, 4, 3, 0, 5, 3, 0, 3, 0, 3, 0, 3, 2, 1, 0, 5, 2, 0, 5, 4],
}


def word(length):
    """Offsets on a return orbit of 2*length+1 points. See proof/triples.md."""
    cycles, rem = divmod(length - 1, 3)
    return "025035" * cycles + ("025", "02503", "0251043")[rem]


def uniform(d):
    """A leg-nine board works throughout 1/2 < d < 2/3.

    Split [0,2d-1) by the return time of rotation by d. On each
    tower the integer offsets are given by a six-digit repeating block
    with one of three endings, depending only on the return time.
    """
    Z = type(d)
    zero, one = Z(), Z(1)
    step = 2 * d - 1
    if step.real_sign() <= 0 or (2 - 3 * d).real_sign() <= 0:
        raise ValueError("Expected a step between 1/2 and 2/3")
    length = 1
    while (1 - d - length * step).real_sign() > 0:
        length += 1
    ranges = []
    for size in (length - 1, length):
        if size <= 0:
            continue
        a, b = 1 - d - size * step, 1 - d - (size - 1) * step
        left = zero if a.real_sign() < 0 else a
        right = step if (b - step).real_sign() > 0 else b
        if (right - left).real_sign() <= 0:
            continue
        for j, c in enumerate(word(size)):
            shift = (j // 2) * step + (j % 2) * d
            ranges.append((left + shift, right + shift, int(c)))
    ranges.sort(key=cmp_to_key(lambda a, b: (a[0] - b[0]).real_sign()))
    position = zero
    answer = []
    for lo, hi, c in ranges:
        if lo != position or (hi - lo).real_sign() <= 0:
            raise ArithmeticError("Incomplete partition of the fractional coordinate")
        position = hi
        if answer and answer[-1][1] == lo + c:
            answer[-1] = (answer[-1][0], hi + c)
        else:
            answer.append((lo + c, hi + c))
    if position != one:
        raise ArithmeticError("Incomplete return intervals")
    return answer


def intervals(d):
    """One starting position for each fractional part."""
    Z = type(d)
    ZERO, ONE = Z(), Z(1)
    if d.order in SHIFTS:
        offsets = SHIFTS[d.order]
        t = len(offsets) // 2
        cuts = real_order(frac(j * d)[1] for j in range(-t, t + 1)) + [ONE]
        return [
            (a + i, b + i) for (a, b), i in zip(pairwise(cuts), offsets, strict=True)
        ]
    if d.order != 7:
        return uniform(d)
    r = Z.roots
    D1 = 1 + r[1] + r[-1]
    D2 = -1 - r[4] - r[3]
    if d == D1:
        return [(ZERO, ONE)]
    if d != D2:
        raise ValueError("Unknown step")
    cuts = [ZERO, 1 - d, 4 * d - 3, 2 - 2 * d, 3 * d - 2, 3 - 3 * d, 2 * d - 1, d, ONE]
    shifts = [0, 5, 1, 0, 2, 1, 3, 4]
    if not all((y - x).real_sign() == 1 for x, y in pairwise(cuts)):
        raise AssertionError("Ordering of cut points")
    return [(x + p, y + p) for (x, y), p in zip(pairwise(cuts), shifts)]


def profiles(d, spans=None):
    """Sweep the fractional coordinate. Change boards only at endpoints."""
    from collections import defaultdict

    ZERO, ONE = type(d)(), type(d)(1)
    delta = defaultdict(list)
    if spans is None:
        spans = intervals(d)
    for x, y in spans:
        for j in range(K):
            lo, hi = x + j * d, y + j * d
            i, u = frac(lo)
            h, v = frac(hi)
            if h == i:
                delta[u].append((1, i))
                delta[v].append((-1, i))
            elif h == i + 1:
                delta[u].append((1, i))
                delta[ONE].append((-1, i))
                if v != ZERO:
                    delta[ZERO].append((1, h))
                    delta[v].append((-1, h))
            else:
                raise AssertionError("Start interval too long")
    active = []
    cuts = real_order(delta)
    if cuts[0] != ZERO or cuts[-1] != ONE:
        raise AssertionError("Incomplete sweep")
    for x, y in pairwise(cuts):
        for s, i in delta[x]:
            active.append(i) if s == 1 else active.remove(i)
        starts = tuple(sorted(active))
        bars = tile(N, K, starts)
        cover = expand(K, bars)
        if len(set(cover)) != len(cover) or set(cover) != cells(N - 1) - missing(
            N, K, starts
        ):
            raise AssertionError("Board tiling")
        yield x, y, starts, bars


def parallelogram(p, u, v):
    return [p, p + u, p + u + v, p + v]


def corner(d, rule=intervals):
    """Bar bases in x,y coordinates. Use s=x+y and a=frac(x)."""
    spans = rule(d)
    # The short initial row, present for frac(s) >= a.
    for i in range(0, N, K):
        yield (1, 0), [(i, 0), (i + 1, 0), (i, 1)]
    # All complete cells, leaving the notched parts for the diagonal bars.
    for a, b, _, bars in profiles(d, spans):
        for i, j, dx, dy in bars:
            yield (
                (dx, dy),
                [(i + x, j + 1 + f - x) for x, f in [(a, 0), (b, 0), (b, 1), (a, 1)]],
            )
    # Each diagonal bar visits three notches, with wrap in the fractional part.
    for a, b in spans:
        for i, j in sorted(cells(K - 1)):
            yield (
                (d, -d),
                [
                    (i + x, N - K + 1 + j + f - x)
                    for x, f in [(a, 0), (b, 0), (b, 1), (a, 1)]
                ],
            )


def half_box(p, u, v, n):
    """Use one side of the diagonal, folding across the symmetry if needed."""
    for i in range(0, n, K):
        if i:
            yield u, parallelogram(p + i * u, u, i * v)
        # Inside a diagonal k-by-k block select frac(x)>frac(y).
        for j in range(K):
            a = p + i * (u + v) + j * v
            yield u, [a, a + u, a + u + v]


def short_groups(A, B):
    """One representative of each orbit of triples under D7."""
    r = A.roots
    ZERO, ONE = type(A)(), type(A)(1)
    D1 = 1 + r[1] + r[-1]
    D2 = -1 - r[4] - r[3]
    mid = N * (A + mirror(A))
    yield from half_box(ZERO, A, B, 2 * N)
    # A width-18 strip between the two isosceles triangles.
    for j in range(0, 2 * N, K):
        yield B, parallelogram(mid + j * B, 2 * N * A - mid, B)
    for p, u, d in [(ZERO, A, D1), (mid, B, D2)]:
        v = mirror(u)
        assert d * (u - v) == ONE
        yield from half_box(p, u, v, N)
        for (dx, dy), shape in corner(d):
            yield dx * u + dy * v, [p + (N + x) * u + y * v for x, y in shape]


def normalize(w, shape):
    """Use the middle patch and rotate its step to a horizontal unit."""
    ROOTS = w.roots
    if w in ROOTS:
        turn = w.conj()
    elif -w in ROOTS:
        turn = -w.conj()
    else:
        raise ValueError("Nonstandard direction")
    return positive([(p + w) * turn for p in shape])


def ring_groups(n, S, rule=intervals):
    """Full rhombus rings, an alternating final ring, and one gap triangle."""

    def W(a, l):
        return sum(S[a : a + l], ring(n)())

    for l in range(1, n - 1):
        if l % 2 == 0:
            p = W(1, l - 1)
            u, v = S[0], S[l]
            for j in range(0, 2 * N, K):
                yield u, parallelogram(2 * N * p + j * u, u, 2 * N * v)
        else:
            for a in [0] if l == n - 2 else [0, 1]:
                yield from half_box(2 * N * W(a + 1, l - 1), S[a], S[a + l], 2 * N)
    p = 2 * N * W(2, n - 3)
    u, v = S[1], S[n - 1]
    d = u * sum(ring(n).roots[::2])
    if d * (u - v) != S[0]:
        raise ArithmeticError("Step normalization failed")
    yield from half_box(p, u, v, N)
    for (dx, dy), shape in corner(d, rule):
        yield dx * u + dy * v, [p + (N + x) * u + y * v for x, y in shape]


def odd(n, *, use_uniform=False):
    r = ring(n).roots
    if n == 7 and not use_uniform:
        A, B = -r[5], r[1]
        groups = short_groups(A, B)
        vertex = 2 * N * (A + B)
    else:
        S = [(-1) ** j * r[(j * (n + 1) // 2) % n] for j in range(2 * n)]
        groups = ring_groups(n, S, uniform if use_uniform else intervals)
        vertex = 2 * N * sum(S[: n - 1])
    parts = [normalize(w, shape) for w, shape in groups]
    motions = [
        [i, f, 1 - 2 * f, (j * r[i]).terms()]
        for i in range(n)
        for f in [0, 1]
        for j in [-1, 0, 1]
    ]
    return vertex, parts, motions
