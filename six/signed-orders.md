# Exactly which rotation periods work for six signed copies?

A regular heptagon can be covered by six congruent **signed**
patterns at order 16,807. At order 16,808 this is impossible,
regardless of the placement of the patterns. This contrast persists
at arbitrarily large orders.

Imagine a transparent sheet with some polygons labelled $+1$, others
$-1$, and others with larger positive or negative integers. An unmarked
point has weight zero. Each time the sheet is placed, all its markings
move together. The six sheets have to add up to one throughout the
polygon, away from finitely many lines. **Every nonzero marking must
stay inside the polygon at every placement.** A point receiving
$1+1-1$ has the right count. It would be an overlap in an ordinary
dissection.

## The period test

For any two placements whose relative motion preserves orientation,
measure its rotation angle. A common period $q$ means that all these
angles are integer multiples of $2\pi/q$. The **least period** is the
smallest such positive integer. A pure translation contributes angle
zero. There is no restriction on the axes of the reflected placements.

**Theorem, proved in Lean.** Let $p\ge7$ be prime. For
$q\ge16{,}800$ with $3\nmid q$, the following are equivalent.

* There is a confined signed cover of the regular $p$-gon by six
  placements of one pattern with least period $q$.
* $p$ divides $q$.
* The same six motions, of least period $q$, can cover both the
  regular $p$-gon and the regular $2p$-gon with a separate signed
  pattern for each.

The lower bound excludes even a common period coprime to $p$,
regardless of its size or divisibility by three. For the heptagon
and 14-gon, every $q=7^k$ with $k\ge5$ works. The upper bound
also works for composite $n\ge7$ whenever $n\mid q$ under the
same size and coprimality conditions. If $n$ is odd, it works
simultaneously for $2n$.

The [formal statements](lean/SignedOrders.lean) include the quantifiers
over all six isometries. The [least period check](lean/SixMotions.lean)
uses a relative turn of exactly $2\pi/q$. The bound 16,800 is sufficient.
We have no claim that this is the first usable order. The common
motions in the third statement concern the **pair** of polygons.
They do not prove necessity for the doubled polygon in isolation.

## How the obstruction survives negative weights

Use complex coordinates. A pattern is a finite integer sum of
indicators of sets defined by Boolean combinations of affine
inequalities. This definition includes half-open cells. For
the lower bound it is enough to know the count on a dense open
set away from the boundaries.

Choose one placement as the first image and use the pattern in that
position as the prototype. All its nonzero values lie in the polygon,
so we can intersect each indicator in the sum with the polygon.
Up to boundaries, each resulting set can be written as a closed finite
union of convex polygons or omitted. This follows from the polygonization
result in Tang's library.

To read the boundary, approach a point along a ray and then test
both sides of that ray at much smaller transverse distance. At
ordinary test points, each term in a finite sum is constant on a
neighbourhood. If two sums agree on a dense set, the values read
in those neighbourhoods agree. Subtract the two side values and
combine opposite rays to record the endpoints of the edges in each
direction. The operation adds and subtracts with the integer weights.

This gives precisely the mass equations of the [endpoint argument](orders.md).
The subsequent matrix, rank and field arguments require only those
equations. Thus the whole bound for $l\ge3$ holds for signed covers
too. In particular if $p\nmid q$ then $l\ge\varphi(p)+1=p$, excluding
six placements.

## The six motions

Place one vertex at $1$, the centre at zero and the circumradius at
one. Write $P$ for the polygon, $Cz=\bar z$ and

$$
 \theta=2\pi/q,\quad a=0.47+ib,\quad 0.749\le b\le0.750,\quad
 Tz=a+e^{i\theta}(z-a),\quad H=CT^{-1}C.
$$

The six placements are $1,T,T^2,C,CT,CT^2$. The height $b$ will
depend only on the side count. The auxiliary rotation $H$ has the
same angle about $\bar a$. For a patch $U$ we may add or subtract
a triple consisting of $U,TU,T^2U$ whenever all three are inside.
We may also use $H$ in place of $T$.

The following three steps suffice.

1. **Move a patch.** For either turn $A$, subtract the triple starting
   at $AU$ from the triple starting at $U$. The middle two indicators
   cancel, leaving $1_U-1_{A^3U}$. We will connect patches by such
   moves, keeping every intermediate image inside.
2. **Make three copies at one spot.** Where two successive $T$ turns
   fit, first make the usual triple. Bring its other two entries
   back by the preceding differences. We now have $3\,1_U$.
   A patch near the boundary can first be moved to a safe spot,
   tripled there and moved back.
3. **Fill a sector.** Use coordinates in which the triangle with
   vertices $0,1,(1+\zeta)/2$, where $\zeta=e^{2\pi i/n}$, has
   corners $(0,0),(3,0),(0,3)$. Cut at integer coordinate values.
   There are three unit squares and three equal corner triangles.
   In the polygon the squares become parallelograms. Triple one of
   each type, then move the two extra copies to the other positions.

Repeat the third step in all $n$ rotated sectors. Their mirrors
supply the other halves of the triangles from the centre to the
edges. Use half-open cells to remove ties. The six-cell identity is
pointwise exact up to the omitted outer sloping edge. The final
polygon count holds off finitely many lines.

The two kinds of triples combine into one pattern. An $H$-triple
reflected and read backwards is a $T$-triple starting at $T^{-2}CU$.
Since we use each triple and its mirror together, this substitution
keeps all the same positions and their multiplicities.

It remains to justify the moves and the choice of height.

### Why the moves fit at large orders

The polygon contains the disk of radius $0.898$ and is contained
in the closed unit disk. Put $h=6\theta$. For $q\ge16{,}800$ we have
$2h\le0.0045$. We call a point safe if the closed disk of radius
$2h$ about it fits.

First take a point $p$ in the polygon with $|p|\ge0.893$. One of
the two centres $c$ satisfies

$$
 d+iw=p\overline{(p-c)},\qquad r=|p|^2,\qquad
 441d+23r<898|w|.
$$

The [coordinate check](lean/TurnSide.lean) splits the upper half
by $x=0$ and $x=2y$ and uses reflection for the lower half. Set
$t=-\operatorname{sgn}(w)r/(|w|+2d)$ and $Y=p+ti(p-c)$. Then
$|t|>0.22$ and $|Y|+0.023|t|\le0.898$. A turn of positive magnitude
$u\le0.2$ in the sense of $t$ gives

$$
 \left(\cos u-\frac{\sin u}{|t|}\right)p
 + (1-\cos u)c+\frac{\sin u}{|t|}Y .
$$

All three coefficients are nonnegative. The final term supplies a
margin of at least $0.023\sin u$. Choose a multiple of $3\theta$
between $0.198$ and $0.2$. This moves the point safely inside, with
every intermediate image strictly inside. Points of radius less
than $0.893$ already have enough room.

For the interior, put $E=e^{3i\theta}$, $v=(1-E)(a-\bar a)$ and
$w'=E^{-1}v$. The operation $T^3H^{-3}$ translates by $v$.
Exchanging centres or reversing senses gives all four steps
$\pm v,\pm w'$. The [short-step estimate](lean/ShortSteps.lean)
shows that all intermediate images move by less than $h$, since
the second turn unwinds the first. This also bounds both grid
lengths by $h$. To follow a segment between safe points with the
same residue modulo $\mathbb Z v+\mathbb Z w'$, round its two grid
coordinates separately. Each rounded point is within $h$ of the
segment and has a margin of $h$ left. Subdivide finely enough
that adjacent rounded coordinates change by at most one. Use
one step from each end to meet at the intermediate grid point.

All rotations about $a$ fit near $a$. From each safe point we can
reach a point within $h$ of $a$ by rounding the difference to the
grid. In this disk, conjugate a step by any power of $T^3$ to
get a shift $E^j v$. After each such shift return to the disk
by grid steps. This realizes every finite sum of these generators
modulo the grid. A final grid correction reaches the exact destination.
Since $3$ is invertible modulo $q$, the allowed block turns also
generate a single turn. Thus any two points related by the generated
motions can be joined, using the inward paths at the two ends in
opposite senses.

All intermediate points of these paths are strictly inside. Therefore
the same paths work on small neighbourhoods, with only the endpoints
tested separately. A finite subcover of the compact set of possible
endpoints supplies a finite subdivision by affine cuts. See
[AlongRoad](lean/AlongRoad.lean), [CoverPatches](lean/CoverPatches.lean)
and [Transfer](lean/Transfer.lean).

### Why the sector translations are available

Write $G$ for the additive group generated by the $E^j v$. The
geometric sum shows that $(1-z)2ib\in G$ for every $q$th root $z$.
Multiplication by any such root or its negative preserves $G$.
This includes $\zeta$ and, for the doubled polygon when $n$ is odd,
$e^{\pi i/n}$. Subtracting the elements for $\zeta^2$ and its conjugate
gives $sb\in G$ for $s=4\operatorname{Im}(\zeta^2)>0$.
Also $D=2-\zeta-\bar\zeta$ satisfies $0<D<1$, and $DG\subset G$.

Take $k$ large enough that $t=sD^k<1/4000$, set
$m=\lceil(2/9)/t\rceil$, and choose $b=1/(6mt)$. The ceiling
bounds give $0.749\le b\le0.750$ and $mtb=1/6\in G$.
The sector steps $1/3,(1+\zeta)/6$ and all their rotated versions
belong to $G$. This fixes the same height for every admissible
large order and the doubled polygon.

### Scope and attribution

The [formal proof](lean/SignedOrders.lean) uses the polygon, wedge
geometry and conversion to polygonal sets in
[Qian Tang's project](https://github.com/dtq1997/polygon-dissection).
The endpoint obstruction and this two-centre signed construction
are separate arguments in this repository. For the lineage of
the question and of the other constructions, see [the overview](README.md).
This is a result about exact integer counts. Turning the signed
weights into a single ordinary set with the same count remains
a separate problem.
