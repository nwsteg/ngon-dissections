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
For the two necessary conditions alone, use the shorter
`--periods` option.

## Which copy counts work at a prime-power period?

For any regular $n$-gon with $n\ge5$, take $k\ge3$ congruent
placements with a common period $p^e$ for some prime $p$. If $p$
does not divide $k$, the [two orientation counts agree modulo $p$](balance.md).
This applies to exact ordinary dissections and to signed covers.

* Every power-of-two angular grid rules out **all odd counts** in this range.
* If all placements have the same orientation, then $p$ divides $k$.
* The split is exactly equal for $k<p$ and also for every even $k<2p$.
  At period 49 this forces a 3–3 split with six pieces and a 6–6
  split with twelve.

For $e\ge1$ the result gives a complete [signed classification](lean/Powers.lean).
At common period $p^e$, the regular $p$-gon admits a signed cover
exactly for **even** $k$ in this range. The regular $2p$-gon has
the same classification. The necessity holds for either one alone.

## What happens at the first allowed period?

[**One set of motions, two polygons, two kinds of cover**](all-even.md)
gives the general answer for even $4\le k<p$. Take a prime $p$ and
a target fraction below one. One choice of $k$ motions of least
period $p$ works in all four cases below.

| Target | Ordinary packing | Signed cover |
|---|---|---|
| Regular $p$-gon | Beats the target fraction | Exact count |
| Regular $2p$-gon | Beats the target fraction | Exact count |

Each case uses its own prototype. In particular, for this entire
range of even counts, $p\mid q$ is necessary and sufficient for a
signed cover of the regular $p$-gon at common period $q>0$.

## Why cancellation matters

Let a pattern assign **integer weights** to polygonal regions. Each
nonzero point must stay inside the polygon in every copy. Require the
weights to sum to one inside, off a finite collection of lines.

For six copies and a prime $p\ge7$, **$p\mid q$ is necessary and
sufficient** for a signed cover with common period $q>0$. The
[construction](natural.md) attains least period $p$. The same motions
also work for the regular $2p$-gon with a different pattern. We also
[give a sufficient range](signed-orders.md) for prescribing the
least period itself.

For the heptagon, [one set of six motions](lean/Separation.lean) forces
a negative weight in every exact cover, even if real weights are allowed.
This leaves the ordinary six-piece problem open for other motions.

## How much uncovered area must remain?

![One striped prototype and two progressively tighter six-copy packings. White regions are gaps.](packing.svg)

For that same heptagon family, we obtain matching upper and lower
bounds. Allow at most $M$ closed convex patches **per piece** and
vary the height of the rotation centre over $0<b\le 1/1000$. The
infimum of the fraction left uncovered is **of order $1/M$**. Exact
coverage is impossible in this family, yet every target below 100%
can be beaten.

* The [three-point identity](edge.md) forces a lower bound on missing area
  proportional to the height of the centre.
* The [stripe construction and matching lower bound](stripes.md) relate
  that height to the required number of patches.
* The [computable examples](stripe-examples.md) use a tighter geometric
  margin. One gives 99.0886756% coverage rounded down, with 1,883 patches
  per piece. The examples use exact coordinates. The drawing is rounded.

Run `python six/test_stripes.py` to check the included certificate
and test rejection of missing patches. Regenerate the illustration
with `python six/draw.py`. Both use Python 3.10+ and its standard library.

## Beyond six pieces

For any prime $p$ and any **even $k$ with $4\le k<p$**, one can approach
full coverage on both the regular $p$-gon and the regular $2p$-gon
using a common list of $k$ motions of least period $p$. More
precisely, choose a target fraction below one first. Then choose
the motions and a separate prototype for each polygon. The angles
stay fixed as the target changes. No rate in the patch count is
asserted in this generality.

Read the [construction](many.md) and the
[Lean statement](lean/PrimePacking.lean).
