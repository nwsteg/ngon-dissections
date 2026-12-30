"""Integer coordinates in Z[exp(2πi/n)] and exact orientation tests (Python 3.10+)."""

from functools import cache, lru_cache


def trim(p):
    while p and p[-1] == 0:
        p.pop()
    return tuple(p)


def divide(p, d):
    """Divide low-first coefficients by a monic polynomial."""
    p = list(p)
    if d[-1] != 1:
        raise ValueError("Expected a monic divisor")
    q = [0] * max(0, (len(p) - len(d) + 1))
    for i in reversed(range(len(q))):
        q[i] = p[i + len(d) - 1]
        for j, a in enumerate(d):
            p[i + j] -= q[i] * a
    return trim(q), trim(p)


@cache
def cyclotomic(n):
    p = (-1,) + (0,) * (n - 1) + (1,)
    for d in range(1, n):
        if n % d == 0:
            p, rem = divide(p, cyclotomic(d))
            if rem:
                raise ArithmeticError("Nonexact polynomial division")
    return p


def linear_combo(coeffs, polys):
    out = [0] * max(map(len, polys))
    for c, p in zip(coeffs, polys):
        if c:
            for i, x in enumerate(p):
                out[i] += c * x
    return trim(out)


def recurrence(a, b, length):
    """p[j+1] = t p[j] - p[j-1]."""
    terms = [a, b]
    while len(terms) < length:
        terms.append(linear_combo([1, -1], [(0,) + terms[-1], terms[-2]]))
    return terms


@cache
def ring(n):
    if type(n) is not int or n < 3:
        raise ValueError("Expected at least three sides")
    phi = cyclotomic(n)
    size = len(phi) - 1
    real = recurrence((2,), (0, 1), size)  # 2 Re(r^j)
    imag = recurrence((), (1,), size)  # Im(r^j) / Im(r)
    # t = r + 1/r. Divide Phi_n(r) by r^(size/2) and group opposite powers.
    minimal = linear_combo(phi[size // 2 :], [(1,), *real[1:]])
    reductions = []
    for j in range(n):
        rem = divide((0,) * j + (1,), phi)[1]
        reductions.append([(i, x) for i, x in enumerate(rem) if x])

    @lru_cache(maxsize=65536)
    def sign_polynomial(p):
        # The largest root t of 'minimal' lies strictly between 2-40/n²
        # and 2. Every other root is at most 2-64/n² (see proof/).
        p = divide(p, minimal)[1]
        if not p:
            return 0
        if len(p) == 1:
            return 1 if p[0] > 0 else -1
        # For n=3,4 all remainders are constant. Here n>=5 and x>=0.
        den = n * n
        low, high = 2 * den - 40, 2 * den
        while True:
            a, b = 0, 0
            power = 1
            for c in reversed(p):
                a, b = (
                    min(a * low, a * high) + c * power,
                    max(b * low, b * high) + c * power,
                )
                power *= den
            if a > 0:
                return 1
            if b < 0:
                return -1
            mid, den = low + high, den * 2
            value, power = 0, 1
            for c in reversed(minimal):
                value = value * mid + c * power
                power *= den
            if value > 0:
                low, high = 2 * low, mid
            else:
                low, high = mid, 2 * high

    class Z(tuple):
        __slots__ = ()
        order = n

        def __new__(cls, value=0):
            if type(value) is int:
                return tuple.__new__(cls, (value,) + (0,) * (size - 1))
            a = tuple(value)
            if len(a) != size or not all(type(c) is int for c in a):
                raise ValueError("Invalid coefficients")
            return tuple.__new__(cls, a)

        @classmethod
        def sparse(cls, terms):
            out = [0] * size
            for i, c in terms:
                if type(i) is not int or type(c) is not int:
                    raise ValueError("Non-integer coordinate")
                for j, d in reductions[i % n]:
                    out[j] += c * d
            return tuple.__new__(cls, out)

        def terms(self):
            return [[i, c] for i, c in enumerate(self) if c]

        def __add__(self, other):
            if type(other) is int:
                return tuple.__new__(Z, (self[0] + other, *self[1:]))
            if type(other) is not Z:
                raise TypeError("Incompatible rings")
            return tuple.__new__(Z, (x + y for x, y in zip(self, other)))

        __radd__ = __add__

        def __neg__(self):
            return tuple.__new__(Z, (-x for x in self))

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self, other):
            return -self + other

        def __mul__(self, other):
            if type(other) is int:
                return tuple.__new__(Z, (x * other for x in self))
            if type(other) is not Z:
                raise TypeError("Incompatible rings")
            return Z.sparse(
                (i + j, a * b)
                for i, a in enumerate(self)
                if a
                for j, b in enumerate(other)
                if b
            )

        __rmul__ = __mul__

        def conj(self):
            return Z.sparse((-i, a) for i, a in enumerate(self) if a)

        def real_sign(self):
            return sign_polynomial(linear_combo(self, real))

        def imag_sign(self):
            return sign_polynomial(linear_combo(self, imag))

        def __complex__(self):
            # Display only. The construction and verifier never round.
            from cmath import exp, pi

            return sum(c * exp(2j * pi * i / n) for i, c in enumerate(self))

    Z.roots = tuple(Z.sparse([(i, 1)]) for i in range(n))
    return Z


def turn(a, b, c):
    return ((b - a).conj() * (c - a)).imag_sign()


def signed_area(loop):
    """The imaginary part is twice the oriented area."""
    return sum(
        (a.conj() * b for a, b in zip(loop, loop[1:] + loop[:1])), type(loop[0])()
    )


def positive(loop):
    s = signed_area(loop).imag_sign()
    if not s:
        raise ValueError("Degenerate loop")
    return loop if s > 0 else loop[::-1]


def act(z, motion):
    i, reflect, sign, offset = motion
    return sign * z.roots[i] * (z.conj() if reflect else z) + type(z).sparse(offset)
