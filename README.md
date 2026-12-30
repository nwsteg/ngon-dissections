# Congruent dissections of regular polygons

**Every regular $n$-gon admits $mn$ congruent parts for every positive integer $m$.**
In particular the construction can have six parts per side, or one part
for every ordered pair of distinct vertices. Both counts are 42 for a heptagon.

[Cinna Davis's animation](https://x.com/1337isnot1337/status/2138311656354529551)
shows each part in isolation at about 5.6 seconds. A part can consist of many
separate patches. A single rigid motion has to carry **all** those patches to the
next part, preserving their relative positions. Reflections are allowed.
We take finite unions of closed polygons, permit shared boundaries and require
disjoint interiors and exact coverage.

## Why both formulas work

Qian Tang's [polygon-dissection project](https://github.com/dtq1997/polygon-dissection)
gives a stronger sufficient condition. For $n\ge3$ and $K\ge2$, the theorem
[`sides_divide_twice`](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularPolygon/Positive.lean#L21-L23)
allows **any $K$ for which $n$ divides $2K$**.
Its [definition of a part](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularPolygon/Similarity.lean#L15-L20)
is the one used above. With $K=mn$, we have $2K=n(2m)$.

| Shape | $6n$ parts | $n(n-1)$ parts |
| --- | ---: | ---: |
| Pentagon | 30 | 20 |
| Hexagon | 36 | 30 |
| Heptagon | **42** | **42** |
| Octagon | 48 | 56 |
| Nonagon | 54 | 72 |

Keeping **exactly 42** parts is a different question. This theorem covers
$n\mid84$, for example a 12-gon or a 21-gon. It is a sufficient condition.
The theorem makes no claim of impossibility for other side counts or of
connectedness for any particular drawing.

## How to build the example

The [symmetry reduction](reduction.md) explains why a pattern of translated
patches can give whole congruent parts. For $n=7$, a single prototype, two
translations of it, a reflection of the three copies and seven rotations give
$3\cdot2\cdot7=42$ parts. The geometric work is to make the patches fit.

For comparison, joining the center to the vertices and optionally to the
side midpoints gives $n$ or $2n$ triangles. Drawing parallels to subdivide
each triangle into $s^2$ congruent triangles gives $ns^2$ or $2ns^2$ pieces.
Neither formula gives 42 when $n=7$.

This repository explores explicit examples of the known theorem. The linked
animation motivates the question. No claim of priority is intended.
