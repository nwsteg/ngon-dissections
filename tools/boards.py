"""Tilings of a triangular board after removing triangular corners."""

import itertools
from functools import lru_cache


def cells(size):
    return {(i, j) for i in range(size) for j in range(size - i)}


def missing(n, k, starts):
    return {(p + i, n - k - p + j) for p in starts for i, j in cells(k - 1)}


def expand(k, bars):
    return [(x + t * dx, y + t * dy) for x, y, dx, dy in bars for t in range(k)]


@lru_cache(maxsize=256)
def tile(n, k, starts):
    """Tile side n-1 with length-k bars outside the specified notches.

    Encode a notch by k-1 consecutive columns and a free column by one.
    An adjacent notch and free column can always be deleted. When we put
    them back, horizontally crossing bars extend to two full bars.
    """
    if not (
        starts
        and k >= 2
        and n == k * len(starts)
        and 0 <= starts[0]
        and starts[-1] <= n - k
        and all(b - a >= k - 1 for a, b in itertools.pairwise(starts))
    ):
        raise ValueError("Invalid spacing or count")
    if n == k:
        return ()
    # Pick a neighbouring pair. The first isolated column is next to a notch.
    for i, p in enumerate(starts):
        if p > (starts[i - 1] + k - 1 if i else 0):
            left, free_first = p - 1, True
            break
        if p + k - 1 < (starts[i + 1] if i + 1 < len(starts) else n - 1):
            left, free_first = p, False
            break
    else:
        raise AssertionError("No free column")
    smaller = starts[:i] + tuple(q - k for q in starts[i + 1 :])
    result, crossed = [], set()
    for x, y, dx, dy in tile(n - k, k, smaller):
        if x >= left:
            result.append((x + k, y, dx, dy))
        else:
            result.append((x, y, dx, dy))
            if dx and left < x + k:
                result.append((x + k, y, 1, 0))
                crossed.add(y)
    # In the columns to the left, the larger board has k extra top cells.
    for x in range(left):
        height = n - 1 - x
        for q in starts[:i]:
            if q <= x < q + k - 1:
                height = n - k - q
                break
        result.append((x, height - k, 0, 1))
    h = n - k - left - int(free_first)
    result.extend((left, y, 1, 0) for y in range(h) if y not in crossed)
    if free_first:
        result.append((left, h, 0, 1))
    return tuple(sorted(result))
