"""Exact cyclotomic field operations and convex clipping for the striped heptagon."""

from functools import lru_cache
from math import gcd, lcm

from boundary import require, ring
from cyclo import cyclotomic, linear_combo, recurrence, trim


@lru_cache(maxsize=4096)
def inverse(Z, p):
    """Extended Euclidean algorithm, clearing a common factor at each step.

    The rows maintain a ≡ c p, b ≡ d p modulo the cyclotomic polynomial.
    """
    a, b = cyclotomic(Z.order), trim(list(p))
    c, d = (), (1,)
    require(b, "zero divisor")
    while len(b) > 1:
        if len(a) < len(b):
            a, b, c, d = b, a, d, c
        k = len(a) - len(b)
        u, v = b[-1], a[-1]

        def eliminate(f, g, k=k, u=u, v=v):
            h = [0] * max(len(f), k + len(g))
            for i, x in enumerate(f):
                h[i] = u * x
            for i, x in enumerate(g):
                h[i + k] -= v * x
            return trim(h)

        a, c = eliminate(a, b), eliminate(c, d)
        require(a, "unexpected polynomial gcd")
        h = gcd(*a, *c)
        a = tuple(x // h for x in a)
        c = tuple(x // h for x in c)
        a, b, c, d = b, a, d, c
    r = Z.sparse(enumerate(d))
    require(r * p == Z(b[0]), "inverse identity")
    return r, b[0]


def basis_bounds(q):
    """Enclose 2 Re(D^j) and Im(D^j)/Im(D) on one fixed dyadic grid.

    The filter is only for faster generation. The final checker uses
    independent signs by reduction of the individual polynomial.
    """
    require(q >= 7, "generator order")
    phi = cyclotomic(q)
    degree = len(phi) - 1
    real = recurrence((2,), (0, 1), degree)
    polynomial = linear_combo(phi[degree // 2 :], [(1,), *real[1:]])
    # As in cyclo.py, isolate t = 2 cos(2 pi / q), the largest root.
    low, high, den = 2 * q * q - 40, 2 * q * q, q * q
    for _ in range(2 * degree + 146):
        mid = low + high
        den *= 2
        power, value = 1, 0
        for x in reversed(polynomial):
            value = value * mid + x * power
            power *= den
        low, high = (2 * low, mid) if value > 0 else (mid, 2 * high)

    def sequence(p, r):
        out = [p, r]
        while len(out) < degree:
            a, b = out[-1]
            u, v = out[-2]
            small = min(low * a, high * a)
            big = max(low * b, high * b)
            out.append((small // den - v, -(-big // den) - u))
        return tuple(out)

    return sequence((2 * den, 2 * den), (low, high)), sequence((0, 0), (den, den))


def projections(z, rows):
    a, b = 0, 0
    for c, (lo, hi) in zip(z, rows):
        if c:
            a += c * (lo if c > 0 else hi)
            b += c * (hi if c > 0 else lo)
    return a, b


def field(q):
    """Elements of Q[exp(2 pi i/q)] with a single rational denominator."""
    Z = ring(q)
    re, im = basis_bounds(q)

    @lru_cache(maxsize=8192)
    def rectangle(n, d):
        a, b = projections(n, re)
        u, v = projections(n, im)
        return a // d, -(-b // d), u // d, -(-v // d)

    class Point:
        __slots__ = ("d", "n")

        def __init__(self, n, d=1):
            if isinstance(n, int):
                n = Z(n)
            require(type(n) is Z and type(d) is int and d != 0, "field type")
            g = gcd(d, *n)
            if d < 0:
                g = -g
            self.n = n if g == 1 else Z(x // g for x in n)
            self.d = d // g

        def __eq__(self, z):
            return type(z) is Point and self.n == z.n and self.d == z.d

        def __hash__(self):
            return hash((self.n, self.d))

        def __add__(self, z):
            if isinstance(z, int):
                return Point(self.n + z * self.d, self.d)
            d = lcm(self.d, z.d)
            return Point(self.n * (d // self.d) + z.n * (d // z.d), d)

        __radd__ = __add__

        def __neg__(self):
            return Point(-self.n, self.d)

        def __sub__(self, z):
            return self + (-z)

        def __rsub__(self, z):
            return -self + z

        def __mul__(self, z):
            if isinstance(z, int):
                return Point(self.n * z, self.d)
            return Point(self.n * z.n, self.d * z.d)

        __rmul__ = __mul__

        def __truediv__(self, z):
            if isinstance(z, int):
                return Point(self.n, self.d * z)
            n, d = inverse(Z, z.n)
            return Point(self.n * n * z.d, self.d * d)

        def conj(self):
            return Point(self.n.conj(), self.d)

        def imag(self):
            lo, hi = projections(self.n, im)
            return 1 if lo > 0 else -1 if hi < 0 else self.n.imag_sign()

        def bounds(self):
            return rectangle(self.n, self.d)

    return Z, Point


def cross(v, w):
    product = v.conj() * w
    return product - product.conj()


def edges(p):
    return zip(p, p[1:] + p[:1])


def clean(p):
    # Convex lists may contain a redundant midpoint or a tangency.
    p = list(dict.fromkeys(p))
    if len(p) < 3:
        return []
    zs = []
    for i, z in enumerate(p):
        s = cross(z - p[i - 1], p[(i + 1) % len(p)] - z).imag()
        require(s >= 0, "clipping orientation")
        if s:
            zs.append(z)
    return zs if len(zs) >= 3 else []


def clip(p, a, b):
    if not p:
        return []
    direction = b - a
    values = [cross(direction, z - a) for z in p]
    signs = [v.imag() for v in values]
    if min(signs) >= 0:
        return p
    if max(signs) <= 0:
        return []
    out = []
    for i, z in enumerate(p):
        if signs[i - 1] * signs[i] < 0:
            t = values[i - 1] / (values[i - 1] - values[i])
            out.append(p[i - 1] + t * (z - p[i - 1]))
        if signs[i] >= 0:
            out.append(z)
    return clean(out)


def box(p):
    lo, hi, bot, top = zip(*(z.bounds() for z in p))
    return min(lo), max(hi), min(bot), max(top)


def meet(a, b):
    if not a or not b:
        return []
    l1, r1, b1, t1 = box(a)
    l2, r2, b2, t2 = box(b)
    if r1 < l2 or r2 < l1 or t1 < b2 or t2 < b1:
        return []
    for p, r in edges(b):
        a = clip(a, p, r)
        if not a:
            break
    return a


def difference(a, b):
    if not a:
        return
    if not meet(a, b):
        yield a
        return
    for p, r in edges(b):
        out = clip(a, r, p)
        if out:
            yield out
        a = clip(a, p, r)
        if not a:
            return


def mirror(p):
    return [z.conj() for z in reversed(p)]
