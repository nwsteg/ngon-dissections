# Six congruent pieces, one seventh of a turn, arbitrarily small gaps

**For every target below 100%, six congruent polygonal pieces fit
inside a regular heptagon and beat the target.** Every example here
uses the same angles. The two rotation centres get closer to the
middle and the stripes get finer.

A second conclusion measures the cost. If each piece is a union of
at most $M$ closed convex patches, the smallest possible uncovered
area in this family, interpreted as an infimum, is of order $1/M$.
This holds even if the patches are allowed to overlap within a piece.
The constants in the estimates are conservative.

These statements concern the specific family below. The unrestricted
question of a six-part dissection with no gaps remains open. In this
family the supremum is 100% and **no fixed positive height attains it**.
At selected heights these very motions admit exact [signed counts](natural.md)
on both the heptagon and the 14-gon. A signed pattern can use negative
weights. The packings here use ordinary closed polygons only.

The [approximation theorem](lean/Approach.lean) and the
[matching bounds](lean/Sharp.lean) have proofs in Lean. All placements are specified in the statement below.

## The geometry

Write $P$ for the unit-circumradius heptagon with a vertex at $1$.
Take $D=e^{2\pi i/7}$, $G=\Re D^3=\Re D^4=-\cos(\pi/7)$ and
$Cz=\bar z$. Let $0<b\le1/1000$ and $d=2b\sin(\pi/7)$. Use
the two rotations through the same angle about $ib$ and $-ib$,

$$
 T x=Dx-dD^4,\qquad H x=Dx+dD^4.
$$

The six placements of a single piece are $1,T,T^2,C,CT,CT^2$.
We use $H$ to design the piece. It satisfies $CH=T^{-1}C$.

Start with one of the fourteen fundamental triangles

$$
 W=\triangle\bigl(0,1,(1+D)/2\bigr).
$$

Its images by $C^sD^k$ have disjoint interiors. Choose an open disk
of radius $r$ about $c$ inside $W$. For example, take the incircle.
Shrink the triangle about $c$ by the factor $1-t$, where $0<t<1$
and $8d<tr$. The resulting triangle $K$ has room for any perturbation
of length at most $8d$ inside the original triangle, by convexity.

### One cut rule

Define

$$
 \phi(x)=\frac{\Re(Dx)}{2dG}.
$$

Colour each point of $K$ by $\lfloor\phi(x)\rfloor\bmod 3$.
Take the colour $S$ with largest area, so $3|S|\ge |K|$.
It consists of parallel polygonal strips. Only finitely many meet $K$.

Consider the 42 images of this **same** striped set,

$$
 C^s T^i H^j S,\qquad s=0,1,\quad i=0,\ldots,6,\quad j=0,1,2.
$$

Each lies in the interior of $C^sD^{i+j}W$ because its displacement
from the centred image is at most $(i+j)d\le8d$. It remains to check
the three images sharing a triangle.

Undo their common rotation about the upper centre. The translations
that remain are

$$
 l_0=0,\qquad l_1=2dD^3,\qquad l_2=2d(D^3+D^2).
$$

Indeed $H^j x=T^j(x+l_j)$ for $j=0,1,2$. Since $T^7=1$, the comparison
only depends on $i+j$ modulo seven. The two equal real parts in $G$
give $\phi(l_j)=j$. The three translates use different stripe
colours. They are disjoint, even for the floor convention on ties.
See [StripeShift](lean/StripeShift.lean) and [FortyTwo](lean/FortyTwo.lean).

### Why only six motions are needed

Use the following seven patches as one prototype $V$.

| Part of $V$ | Under $1,T,T^2$ | Under $C,CT,CT^2$ |
|---|---|---|
| $TH^j S$ for $j=0,1,2$ | rows $1,2,3$ | mirrored rows $1,2,3$ |
| $T^4 H^j S$ for $j=0,1,2$ | rows $4,5,6$ | mirrored rows $4,5,6$ |
| $CH^2 S$ | mirrored row $0$ | row $0$ |

Here row $i$ consists of $T^iH^j S$ for the three $j$. The last
line works because $T^k CH^2=CH^{2-k}$ for $k=0,1,2$. The column
order reverses. Each of the 42 positions occurs exactly once.

In particular this is **one disconnected piece copied six times**.
The 42 positions are a newly designed packing with gaps. The original
42-piece exact dissection is a different layout.

Close the interior of the prototype. This drops any isolated lines.
All the sets are bounded Boolean combinations of finitely many affine
inequalities. Away from the finite set of boundary lines, membership
does not change under this operation. The result is a finite union of
closed convex polygons of positive area. Two copies could overlap in
their interiors only if they already did so away from those lines.
The area stays the same. See [Grouping](lean/Grouping.lean),
[Trim](lean/Trim.lean) and [Ordinary](lean/Ordinary.lean).

## How fast the gaps shrink

Since $14|W|=|P|$, the covered area is
$42|S|\ge14|K|=(1-t)^2 |P|$. For small $b$ choose $t=16b/r$.
Write $L=|P|-6|V|$. Together with the [edge test](edge.md) this gives

$$
 b/50 < L \le 32 b |P|/r .
$$

Thus the dependence on $b$ is sharp, even with no restriction on
the number of cuts. The angles stay fixed, the motions vary.

Set $\sigma=1/(24\Im D^2)$ and $b=\sigma/m$ for a sufficiently
large integer $m$. This gives the same sequence that admits the
two signed covers. In the unit disk $|\phi(x)|\le 1/d <32m$.
At most $64m$ strips suffice, so the prototype has a decomposition
using at most $448m$ closed convex patches. See [Patches](lean/Patches.lean)
and [Scales](lean/Scales.lean). For a budget $M$ use
$m=\lfloor M/448\rfloor$ once this is large enough. The missing
area is at most a fixed constant times $1/M$.

## Why the extra cuts are necessary

Here is a lower bound for **every** ordinary packing in the stated
family. Let $V$ be the first copy, with at most $M$ closed convex
patches. Write $L$ for its uncovered area as above.

**Step 1.** Move the centre to zero while keeping the prototype
and angles. The six images become $C^s D^k V$ for $k=0,1,2$.
At any $x$ sum their covering counts over $x,Dx,\ldots,D^6x$.
Each of the three unreflected copies contributes the same integer
to this sum. So does each of the three reflected ones, possibly
a different integer. The result is divisible by three. It cannot
equal seven. Thus there is a count different from one somewhere
on every orbit.

**Step 2.** A closed convex patch $A$ in the unit disk loses
at most $2|v|$ in area under translation by $v$. To see this,
write $E=A\setminus(A+v)$. The translates $E+jv$ for
$j=0,\ldots,N-1$ are disjoint. A collision would put an earlier
point of $A$ and a later point of $A$ on the same line, so the
point one step before the later one belongs to $A$ by convexity.
This contradicts the definition of $E$. The translates fit in a
rectangle of width two and length $2+N|v|$. Divide by $N$ and let
$N$ grow. A union of $M$ such patches therefore changes membership
on area at most $4M|v|$, counting both losses and gains.

**Step 3.** Each actual image is a translate of its centred version
by at most $kd$ for $k=0,1,2$. Summing both orientations gives a
changed area at most $24Md$. Outside this set, the gaps, and a null
set of boundaries, the centred count is one. By Step 1, seven
rotations of the exceptional set have to cover $P$. It follows that

$$
 |P|/7\le L+24Md.
$$

The [edge test](edge.md) gives $d\le40L$. Substitution yields

$$
 \boxed{\displaystyle \frac{L}{|P|}\ge\frac{1}{7(1+960M)}} .
$$

The upper and lower estimates have the same order.
See [CentredCount](lean/CentredCount.lean), [MotionCost](lean/MotionCost.lean),
[BadOrbit](lean/BadOrbit.lean) and [Sharp](lean/Sharp.lean).

## Context

The use of two conjugate centres is indebted to the research
programme in [Qian Tang's project](https://github.com/dtq1997/polygon-dissection/tree/7f0f42cca576c917f46c061e6981f21f323a70de/proofs/pentagon-six).
[Libra](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/七边形共心角度.md)
already excluded an exact ordinary dissection for the common-centre
mirror arrangement at order seven. This note gives a quantitative
comparison of area, complexity and signed coverage for one family
inside that class. We make no priority claim.
