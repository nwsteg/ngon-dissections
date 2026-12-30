# Cutting the triangular gap into parallel groups

**Lemma.** Let $u,v$ be linearly independent unit vectors and suppose
$d>0$ is irrational and $d(u-v)$ is a unit vector. For every integer
$k\ge2$ there is an integer $L$, divisible by $k$, such that the triangle
with vertices $0,Lu,Lv$ is tiled by finitely many groups of $k$ translates.
The step of a group is $u$, $v$ or $d(u-v)$.

A group may use separated patches. We work off boundaries with half-open
intervals, then take closures. All changes of coordinates below are affine
on finitely many polygonal regions. Regions of zero area can be discarded.

## 1. Turn the triangle into a board

In coordinates along $u,v$ the region is $x,y\ge0$, $x+y<L$. Write

$$
x=i+a,\qquad y=j+1+f-a,\qquad
a=\{x\},\quad f=\{x+y\}.
$$

Here braces mean fractional part. For each pair $0\le a,f<1$, the complete
cells are indexed by the triangular board

$$
T_{L-1}=\{(i,j)\in\mathbb Z_{\ge0}^2:i+j\le L-2\}.
$$

There is one extra row $j=-1$ when $f\ge a$. Its $L$ cells split into
horizontal bars of length $k$. We choose $L=kM$.

A notch at column $p$ removes the small triangle of cells

$$
(p+i,L-k-p+j),\quad i,j\ge0,\quad i+j\le k-2.
$$

We first tile everything outside the notches, then use the third direction
to group all the removed cells.

![Three notches at columns 0, 2 and 4 leave room for nine bars](board.svg)

For $L=9$ and $k=3$, the board has 36 cells. The red notches start at
columns 0, 2 and 4. The remaining 27 cells make nine bars. The red
cells are covered by the third direction, which can cross from one
fractional coordinate to another.

## 2. An elementary board lemma

Place $M$ notches with starts in $[0,L-k]$, spaced at least $k-1$ apart.
The remaining cells split into horizontal and vertical bars of length $k$.

**Proof.** Each notch occupies $k-1$ consecutive columns. In those columns
the height after removal is the constant $L-k-p$. Read the columns as
a word containing $M$ notch blocks and $M-1$ single free columns.

If $M=1$, the board is empty after removal. Otherwise delete any adjacent
pair consisting of one notch block and one free column. The reduced
problem has parameter $L-k$. Heights to the left decrease by $k$ and the
columns to the right just shift left by $k$.

Tile the reduced board by induction. To reinsert the $k$ columns starting
at $c$, do the following.

* Restore $k$ cells on top of every column to the left using a vertical bar.
* If the notch comes first, all inserted heights are $L-k-c$. If the free
  column comes first, the common height is $L-k-c-1$, with $k$ extra
  cells in the first column. Use a vertical bar for those extra cells.
* Any horizontal bar crossing the insertion point is extended by $k$ cells
  and split into two bars. Each such row lies within the common height,
  because it already reached the column just to the right.
* In each remaining row up to the common height, the inserted cells form
  one horizontal bar.

This restores precisely the required cells. See [the implementation](../tools/boards.py)
and [the exhaustive small-board tests](../tests/test_geometry.py).

## 3. Why the notches work

We seek a finite union $B$ of half-open intervals so that, in

$$
E=\bigcup_{h=0}^{k-1}(B+hd),
$$

the translates are disjoint and for every $a\in[0,1)$ there are exactly
$M$ numbers $p+a\in E$. Their integer parts $p$ must be admissible notch
starts as in step 2. Step 4 constructs such a $B$.

At fixed $a$, tile the board outside these notches. The starts change
only finitely often as $a$ varies, so this uses finitely many polygonal
patches. For the notches themselves, fix integers $i,j\ge0$ with
$i+j\le k-2$. Take the patch

$$
(t+i,\ L-k+1+j+f-t),\qquad t\in B,\quad 0\le f<1.
$$

Split at interval endpoints if needed. Translating by $h(d,-d)$ simply
replaces $t$ by $t+hd$. When this is $p+a$, the resulting point has
exactly the indices $(p+i,L-k-p+j)$ and fractional coordinates $(a,f)$.
All notches are therefore covered once.

## 4. Constructing the intervals

Choose a positive integer $q$ such that the $k$ points
$0,\{qd\},\ldots,\{(k-1)qd\}$ are pairwise more than $1/(k+1)$ apart
in circular distance. By density of irrational rotations we can make
$\{qd\}$ arbitrarily close to $1/k$, which has the required strict margin.
This is the only use of irrationality.

Partition the unit interval into $k+1$ classes

$$
C_j=\left\{a\in[0,1):\frac{j}{k+1}\le\{qa\}<\frac{j+1}{k+1}\right\},
\qquad j=0,\ldots,k.
$$

Each is a finite union of intervals. For fixed $a$, the $k$ possible
source fractions $\{a-hd\}$ belong to different classes, by the spacing
of the points above.

Put $D=\lceil(k-1)d\rceil$ and choose an integer $b\ge(k+1)(D+1)$.
Set $M=kb$, $L=k^2b$, $W=b(k-1)+D+1$. This ensures $(k+1)W\le L$.
Assign each class its own block of length $W$ and set

$$
B=\bigcup_{j=0}^k\ \bigcup_{\ell=0}^{b-1}
\left(jW+\ell(k-1)+C_j\right).
$$

For each $h$, the unique class of $\{a-hd\}$ gives $b$ positions with
fractional part $a$ after shifting by $hd$. Within that block they are
spaced by $k-1$. Their integer parts lie between $jW$ and
$jW+(b-1)(k-1)+D=(j+1)W-k$. Distinct shifts use distinct blocks,
so there are $kb=M$ positions without collisions. The gaps between
blocks suffice, and all integer parts are between $0$ and $L-k$.
This proves the lemma.

The bound on $L$ is for existence. The [recorded examples](../tools/odd.py)
use much smaller interval lists whose every fractional range is checked
directly. Return to the [regular polygon construction](../construction.md).
