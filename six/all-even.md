# One set of motions, two polygons, two kinds of cover

Let $p$ be prime and let $k=2r$ with $4\le k<p$.

**Period test.** A confined signed cover of a regular $p$-gon by $k$
placements of a single pattern with common rotation period $q>0$
exists exactly when $p\mid q$. The least possible finite period is
therefore $p$.

**Simultaneous construction.** Fix any $\epsilon>0$. We can choose
one list of $k$ motions of least period $p$ with all four properties
below. Each row of the table can use its own pattern.

| Target | Pattern | Result |
|---|---|---|
| Regular $p$-gon | Integer weights | Exact count |
| Regular $2p$-gon | Integer weights | Exact count |
| Regular $p$-gon | Ordinary polygonal piece | Coverage greater than $1-\epsilon$ |
| Regular $2p$-gon | Ordinary polygonal piece | Coverage greater than $1-\epsilon$ |

In a signed pattern, polygonal patches can carry negative weights.
The copies add up to the indicator of the target off finitely many
lines. Every point with nonzero weight must land inside the target
under every placement, including points on those lines. Ordinary
pieces are finite unions of closed convex polygons. Their images
must stay inside the target with pairwise disjoint interiors.
Reflections and disconnected pieces are allowed. The theorem leaves
the problem of exact ordinary coverage open in general.

See [the joint theorem and the period criterion](lean/PrimeSigned.lean).
The quantifiers matter. The centre can change with $\epsilon$.
The angles stay fixed. The common period refers only to the relative
motions preserving orientation, as in the [lower bound](orders.md).

## Example

For an 11-gon one can take ten copies. The direct placements are
five consecutive positions under a turn through $2\pi/11$ about a
point $ib$ slightly above the centre. The other five positions are
the reflections of those images across the real axis. The same
motions work on the regular 22-gon. A proposed common period 100
is impossible for the signed 11-gon. Period 110 works because the
turn uses ten steps of that finer angular grid.

## Why the construction works

The [six-copy construction](natural.md) used two rows of three.
Here is the argument for two rows of any length $r$ in the stated
range. Normalize each polygon to circumradius one with a vertex at
$1$. Put $D=e^{2\pi i/p}$ and $Cz=\bar z$. Let $T$ and $H$ be
rotations by $D$ about $ib$ and $-ib$. Our motions are

$$
 C^s T^j,\qquad s\in\{0,1\},\quad 0\le j<r .
$$

**Choose the height.** The [ordinary packing theorem](many.md)
works on both polygons for every sufficiently small positive height.
Take a positive integer $m$ large enough that

$$
 b=\frac{1}{4rm\,s_p},\qquad s_p=4\sin(4\pi/p)>0
$$

also satisfies $b\le1/1000$ and $2b\le\sin(\pi/p)/10$.
The relative turn from the first to the second copy has order $p$.
Every direct relative angle is an integer multiple of this angle.

**Move patches with cancellation.** Call a row legal if it consists
of $r$ consecutive positions of a polygonal patch under $T$ or $H$,
all inside the target. Work modulo signed sums of legal rows. In a
small central disk, subtracting rows whose starts differ by one turn
identifies patches $r$ turns apart. Since $\gcd(r,p)=1$, this permits
comparisons through any number of turns in a whole orbit that fits.
In particular the [central routes](lean/BandDisk.lean) used for three
turns still work.

Near the boundary choose an inward turn separately at the two ends
of the comparison. For $1\le j<r$ and $\alpha=\pi/p$,

$$
 \alpha\le j\alpha\le\pi/2-\alpha .
$$

Both sine and cosine are at least $\sin\alpha$. The
[projection estimate](lean/BandSlope.lean) and
[radial decrease](lean/BandDrop.lean) therefore hold for every
noninitial entry of the two rows. Subtract the rows and pair these
entries in order. Each pair can be compared in an earlier layer.
The [induction](lean/BandTransport.lean) gives the difference of the
two initial patches. It also lets us replace all entries in any
inward row by its initial patch. Thus $r$ copies of any one patch
are available.

**Count the pieces of a triangular grid.** Subtracting two translated
turns and repeating the resulting translation $m$ times gives a step
of $1/(4r)$. More explicitly, subtract the translations
$(1-z)2ib$ for $z=D^2$ and $\bar D^2$. Their difference is $s_p b$.
Rotations and sign changes give every needed direction for both
polygons, since $p$ is odd.

Divide a fundamental triangle into $2r$ equal steps along each of
its two sides from the origin. In the resulting grid there are

$$
 2r\text{ small triangles},\qquad
 \binom{2r}{2}=r(2r-1)\text{ parallelograms}.
$$

Both counts are divisible by $r$. For each shape take the required
multiple of one patch and move the copies into place by the
comparison just proved. The [grid identities](lean/GridBuilt.lean)
are exact on half-open cells. [GridSector](lean/GridSector.lean)
verifies the two step directions and sums the sectors.

**Use one pattern.** Conjugation changes $H$ to $T^{-1}$. Read the
reflected rows backwards, so each starts at the other end. Now every
row together with its mirror comes from the same list of $2r$ motions.
Adding and subtracting their starting patches gives
[one signed pattern](lean/BandPrototype.lean) with
[the required confinement](lean/BandFill.lean).

Finally, the [signed endpoint obstruction](lean/WeightedLower.lean)
rules out every common period coprime to $p$, for any placements.
Since $p$ is prime, this proves necessity. The construction of least
period $p$ proves sufficiency for each multiple of $p$.

The angular obstruction uses the methods and sources credited in
[the period proof](orders.md). The geometric construction uses the
two-centre approach and sector results credited in the
[six-copy case](natural.md).
