# Congruent dissections of regular polygons

Can the [42-part heptagon](https://x.com/1337isnot1337/status/2138311656354529551)
in Cinna Davis’s animation work for other polygons? **Yes. Every regular
$n$-gon admits $mn$ congruent parts for every positive integer $m$.**

<p align="center">
  <a href="https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/7-42.mp4">
    <picture>
      <source media="(prefers-reduced-motion: reduce)" srcset="gallery/7-42/bars.png">
      <img width="440" src="videos/heptagon.webp" alt="A heptagon separates into a grid of 42 parts. They turn, stack into a single shape and return to their starting positions.">
    </picture>
  </a>
</p>

[**Download the heptagon video**](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/7-42.mp4) · [How 42 fits](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/how-42-fits.mp4) · [All films](videos/) · [Still images](gallery/)

**Watch one color in the heptagon loop.** At 3.9 seconds all 42 copies face the same way.
At 5.8 seconds they line up exactly, revealing a single part. Its patches
can be far apart. They must all move together, keeping their relative
positions. Reflections are allowed.

[Download the offline player](https://github.com/nwsteg/ngon-dissections/raw/refs/heads/main/explore.html)
and open it in a browser. Select **Construction** to see how
$1\to3\to6\to42$ works, or click any patch to follow its whole part.
Select **Keep 42 parts** to change the polygon while holding the count fixed.

For all 17 films, [download the project ZIP](https://github.com/nwsteg/ngon-dissections/archive/refs/heads/main.zip).
Extract it and open `videos/hd/watch.html` in a browser. The menu includes
both comparisons, a captioned walkthrough and 14 individual dissections.

## Two ways to generalize 42

We can take six parts per side, or as many parts as there are ordered pairs
of distinct vertices. Both rules give 42 for a heptagon. A part here is a
finite union of closed polygons. The parts cover the polygon exactly, with
disjoint interiors and possibly shared boundaries.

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

[Compare the pentagon through octagon](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/six-per-side.mp4)
to see how $6n$ changes with $n$. The even examples use connected strips.
The odd examples in this comparison use separated patches.

## Keeping exactly 42 parts

The [fixed-count gallery](gallery/#hold-the-count-at-42) shows **exactly 42**
parts in a hexagon, heptagon, 12-gon and 14-gon.
[See all four in sync](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/videos/hd/forty-two.mp4).

For this count the theorem covers any $n\mid84$. A 21-gon is particularly
simple. Join the center to all the vertices and side midpoints to obtain
42 congruent right triangles.

Another [sufficient condition](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularPolygon/Positive.lean#L17-L19)
is $42\mid4n$, equivalently $21\mid n$. These tests alone do not rule out
other side counts.

[Lean replay instructions](proof/) cover the count theorems and the
arithmetic of the repeating digit rule. The [coordinate checks](proof/coordinates.md)
verify the actual drawings.

## How to build the example

[![All 42 parts](gallery/thumbnails/7-42-bars.png)](gallery/7-42/bars.svg)
[![One part highlighted in red](gallery/thumbnails/7-42-bars-focus.png)](gallery/7-42/bars-focus.svg)

[Heptagon construction](gallery/7-42/) · [Exact coordinates](gallery/7-42/bars.json) · [How to check them](proof/coordinates.md)

The [geometric proof](construction.md) builds both counts using rhombus
rings and a [triangle cut](proof/triangle.md). It also gives $mn$ parts
using rotations and translations alone for $n\ge4$. The films use a
smaller construction with mirror images for the odd examples.

The [symmetry reduction](reduction.md) explains why a pattern of translated
patches can give whole congruent parts. For $n=7$, a single prototype, two
translations of it, a reflection of the three copies and seven rotations give
$3\cdot2\cdot7=42$ parts. The geometric work is to make the patches fit.

For comparison, joining the center to the vertices and optionally to the
side midpoints gives $n$ or $2n$ triangles. Drawing parallels to subdivide
each triangle into $s^2$ congruent triangles gives $ns^2$ or $2ns^2$ pieces.
Neither formula gives 42 when $n=7$.

The [gallery example and verification changes](contribution/) are included
in Qian Tang's project ([example](https://github.com/dtq1997/polygon-dissection/commit/bc5addd)
and [checks](https://github.com/dtq1997/polygon-dissection/commit/fe1ce73)).

This repository explores explicit examples of the known theorem. The linked
animation motivates the question. No claim of priority is intended.

## What if the heptagon has only six pieces?

[Rotation periods and packings](six/) explores a different question.
Any exact six-piece heptagon dissection with a finite rotation period
would need a [period divisible by seven](six/orders.md). If that
period is a power of seven, [three placements must preserve orientation
and three must reverse it](six/balance.md).

[![One piece, six congruent copies, and a finer packing with smaller gaps](six/packing.svg)](six/stripes.md)

In the family shown here, the smallest achievable gap fraction as an
infimum scales like $1/M$ for $M$ convex patches per piece. We also
[give a construction](six/many.md) that beats any target below 100%
for every even number of copies from four up to one less than a prime
side count. The [same motions](six/all-even.md) give exact signed counts on both
the prime-sided and doubled polygons if negative weights are allowed.
The unrestricted ordinary six-piece heptagon question remains open.

## Reproduce the examples

Python 3.10 or later suffices for all the geometric checks.

```sh
python tools/build.py
python tools/build.py --fixed
python tools/verify.py
python tools/figures.py
python tools/figures.py --fixed
python tools/illustrate.py
python tools/explorer.py
python -m unittest discover -s tests -v
```

To build and check just one example, use
`python tools/build.py 7`, `python tools/verify.py gallery/7-42/bars.json`
and `python tools/figures.py 7` for the heptagon.
Add `--png` to the last command for Inkscape raster exports.

## Generate another polygon

The generator accepts any integer $n\ge3$. Even side counts use a chain of
rhombi. For odd side counts beyond the small filmed layouts, a
[repeating digit rule](proof/triples.md) solves the corner triangle
without a new search. To go beyond the gallery, build the 15-gon in 90 parts.

```sh
python tools/build.py 15
python tools/verify.py gallery/15-90/bars.json
python tools/figures.py 15
```

See [three additional checks](proof/coordinates.md#beyond-the-gallery) for 15, 16 and 17 sides.
Large odd inputs can be expensive. The number of fractional intervals
grows quadratically with the side count, and the exact coordinates also
become longer. See [video instructions](videos/) for animation.
