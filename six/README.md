# Rotation periods for regular polygons

**What angles could a six-piece dissection of a heptagon use?**
If its relative rotations lie on a finite angle grid, the number of
divisions must be a multiple of seven. A grid with 100 equal divisions
is ruled out. A grid with 105 divisions passes this test. Passing
the test does not guarantee that an ordinary dissection exists.

## A general necessary condition

For a prime $p\ge 5$, any dissection of a regular $p$-gon into
$3\le k<p$ congruent parts has the same restriction. Every positive
common rotation period $q$ is divisible by $p$. The theorem allows
reflections, arbitrary centres and disconnected polygonal pieces.
A common rotation period means that for every pair of placements
with a direct relative motion, its angle is a multiple of $2\pi/q$.
The theorem does not require the existence of such a period.

For a regular $n$-gon with $n\ge5$ and $k\ge3$, a common period
coprime to $n$ forces at least $\varphi(n)$ copies. It forces at least
$\varphi(n)+1$ if $n$ has an odd factor greater than one.

Read the [argument](orders.md), the [rank lemma](rank.md) and
the [Lean proof](lean/Obstruction.lean). The proof starts directly
from the definition of dissection in [Qian Tang's project](https://github.com/dtq1997/polygon-dissection).
[Libra's earlier work](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/heptagon6)
includes the heptagon restriction for six copies. Here the rank argument
works for arbitrary finite counts and yields the general totient bound.

[Reproduce the checks](lean/README.md#reproducing-the-checks).
