# How the 025035 rule places the cuts

[Qian Tang’s project](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularDissection/README.md#when-the-side-count-divides-twice-the-part-count)
proves that a regular $n$-gon admits $6n$ congruent parts and gives geometric constructions. Its
[30-part pentagon](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/pentagon-30/README.md#44-component-construction)
also demonstrates three translates, a reflection and rotations.

Here we give a specific rule for the triangular gaps in a rhombus tiling.
For every odd $n\ge5$, **the same repeating block and three possible
endings suffice on a triangle with legs nine translation steps long**.
The side count determines how the digits are used. We make no claim of
priority for the rule.

[![A 42-part heptagon and three notches starting at columns 1, 3 and 5](rule-example.svg)](rule-example.svg)

[Download the interactive example](https://github.com/nwsteg/ngon-dissections/raw/refs/heads/main/proof/heptagon-rule.html)
and open it in a browser. Choose **Rings** to locate the triangular gaps,
or select a digit to see which columns it affects.
[Exact heptagon coordinates](uniform-7-42.json)

## What a digit does

One color represents a whole part. To design it, we first make small
groups of three patches separated by equal steps. The rhombi give these
groups directly. For each gap, symmetry leaves a smaller triangle to fill.
The [triangle argument](triangle.md) turns it into a succession of
36-cell staircases, sometimes with an extra row of nine.

Each digit gives a starting column before shifting. In a heptagon
the step is $d = 1/(2\cos(\pi/7)) \approx 0.555$. Start at $0.05$ and read the first three
digits of `025035025`. To reach the same fractional position,
shift the first digit twice and the second once. Both moves cross one
integer, so each gains a column. The third digit stays put.

| Digit | Shift | Starting column |
| --- | --- | --- |
| 0 | $0.05+2d\approx1.160$ | $0+1=1$ |
| 2 | $0.605+d\approx1.160$ | $2+1=3$ |
| 5 | $0.160$ | $5+0=5$ |

Each notch occupies two adjacent columns and contains three cells.
The spacing keeps the notches disjoint. The 27 cells left over fill
nine horizontal or vertical bars of length three. The notch cells form
triples across fractional positions along the third direction.

Reverse a triple if needed, then rotate it by a multiple of $360^\circ/7$
to make the step point right. Collect all the middle patches into one
part. These rotations just permute the seven positions of each triple,
so every patch still ends up in its assigned place. See the
[symmetry argument](../reduction.md). Shift the part left and right to get
three copies, reflect the group to get six and rotate into seven positions
to get 42. The same argument gives $6n$ copies for other odd side counts.

This heptagon has 152 outlines per part. The
[heptagon in the film](../gallery/7-42/) uses a separate layout with
90 outlines per part. Run these commands from the project root to
regenerate the repeating-rule example without changing the film.

```sh
python tools/build.py --uniform 7
python tools/verify.py build/uniform/7-42/bars.json
```

## Why one size works

For six parts per side we can use three translates, reflection and
$n$ rotations. The [rhombus construction](../construction.md) leaves an
isosceles triangle whose base direction in oblique coordinates is
$(d,-d)$, with

$$
d=\frac{1}{2\cos(\pi/n)},\qquad \frac12<d<\frac23\quad(n\ge5).
$$

After taking half of a leg-18 triangle, the corner triangle has legs of
length nine. Here is a single rule for that corner for **all** real $d$
in this interval. It avoids the larger existence bound in the
[triangle lemma](triangle.md).

## Place the three notches

Use the board with $L=9$, $k=M=3$. We need a set $B$ of starting
positions, one $p(x)+x$ for each fractional part $0\le x<1$. At each
fractional part the three translates $B,B+d,B+2d$ must give three notch
columns in $[0,6]$, at least two apart.

Write $T(x)=\{x+d\}$ and $e=2d-1$. Follow the orbit starting with
$a\in[0,e)$ until it next meets this interval. Let $h$ be the least
positive integer with $a+he\ge 1-d$. The successive positions before
return are

$$
a,\quad a+d,\quad a+e,\quad a+d+e,\quad\ldots,\quad
a+(h-1)e,\quad a+d+(h-1)e,\quad a+he.
$$

Indeed $T^2(x)=\{x+e\}$ and the last point lies in $[1-d,d)$.
Its successor is $a+he+d-1\in[0,e)$. These lists partition the whole
unit interval. Below $d$, uniquely divide $x$ by $e$ as $a+je$.
Above or at $d$, do the same with $x-d$. The low positions have
$0\le j\le h$ and the high positions $0\le j<h$.
Only two consecutive values of $h$ can occur.

Assign one integer digit $p$ to each successive point. Write $h=3b+r$
with $r\in\{1,2,3\}$. Use $b$ repeats of `025035` followed by the ending
in this table.

| $r$ | Ending | Length of ending |
| ---: | :--- | ---: |
| 1 | `025` | 3 |
| 2 | `02503` | 5 |
| 3 | `0251043` | 7 |

The result has $2h+1$ digits. For example $h=4$ gives `025035025`.
The return time changes only at interval endpoints. Each list therefore
yields a finite union of intervals in $B$.

## Check the rule

All digits lie in $[0,5]$. To keep $p(x)+x+2d<7$ it suffices to avoid
digit 5 when $x\ge 1-e$. Only the last high position can be in that
range. Its digit is respectively 2, 0 or 4.

For adjacent positions let $c=\lfloor x+d\rfloor$. For positions two
steps apart, the total carry is $c+c'$ with $c'=\lfloor T(x)+d\rfloor$.
The two spacing checks on consecutive digits $p,q,r$ are

$$
|p+c-q|\ge2,\qquad |p+c+c'-r|\ge2.
$$

They compare a shifted interval with the one starting at the same
fractional part. They also compare the first and second shifts by
subtracting the common translation.

The carries alternate 0, 1 for each low-high pair, followed by 1 from the
last low position back to the starting interval. Every next block starts
with `02` and its first carry is 0. Thus all joins are covered by just
four finite checks. Include the following two digits at each join.

| Digits including next two | Carries between them | Minimum one-step gap | Minimum two-step gap |
| :--- | :--- | ---: | ---: |
| `02503502` | `0101010` | 2 | 3 |
| `02502` | `0110` | 2 | 4 |
| `0250302` | `010110` | 2 | 2 |
| `025104302` | `01010110` | 2 | 2 |

This proves the required spacing. The [board lemma](triangle.md) now
fills every other cell. The code in [odd.py](../tools/odd.py) generates
these intervals with integer arithmetic. The default films use
individually checked small witnesses for 5, 7, 9 and 11 sides. Larger
odd inputs use this repeating rule.

[Triples.lean](Triples.lean) checks the digit bounds, lengths and gaps
by induction for every positive $h$. See the [verification notes](README.md)
for commands and the scope of the formal statements.
