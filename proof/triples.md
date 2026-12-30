# A leg-nine triangle suffices for every odd side count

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
