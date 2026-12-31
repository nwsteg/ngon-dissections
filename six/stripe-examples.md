# Computing the striped packings

The [stripe rule](stripes.md) admits an exact area calculation even
when it would be impractical to draw all the patches. Every row below
uses six congruent pieces with a rotation of $2\pi/7$ and a reflection.
The number of convex patches is **per piece**. Coverage is rounded down.

| Scale $m$ | Patches | Coverage | Verification |
|---:|---:|---:|---|
| 1 | 7 | 31.8159964% | area formula and all boundaries |
| 4 | 49 | 73.5748813% | area formula and all boundaries |
| 8 | 112 | 86.0868781% | area formula and all boundaries |
| 16 | 231 | 92.8528968% | area formula and all boundaries |
| 64 | 938 | 98.1832180% | area formula and all boundaries |
| 128 | 1,883 | 99.0886756% | area formula and all boundaries |
| 4,096 | 60,487 | 99.9714312% | area formula |
| 100,000,000 | 1,476,941,375 | 99.9999988% | area formula |

These calculations concern one explicit variant of the construction.
The Lean proof of the [sharp order of decay](lean/Sharp.lean) uses
more conservative margins. It does not assume any of these computations.

## Run the checks

From the project root use Python 3.10 or later with no other packages.

~~~sh
python six/stripes.py 1 4 8 16 64 128 4096 100000000
python six/stripes.py 4 --save /tmp/stripes
python six/boundary.py --allow-gaps /tmp/stripes/stripes-7-4.json
~~~

The [small certificate](exact/stripes-7-4.json) is included in the
repository. To take just the checker to another machine, run
`python six/portable.py /tmp/check_boundaries.py`. The resulting
single file uses the same arguments as `six/boundary.py`.

The first command does arithmetic in the field of seventh roots of
unity. It works with just three vertex phases and three colour classes.
The second explicitly builds the prototype and all the gaps and runs
an independent [oriented boundary test](field.md). The last command
repeats the test without calling the generator. A reader can change
the scale in the second command to 128 to check 11,298 convex images
and the entire complement. Time and file size for this check grow
with the number of patches.

## How to leave less empty space

Use the notation of [the proof](stripes.md). Rotate the initial
triangle $W$ about zero by $D^4$ and call the result $W'$. It is
still a fundamental triangle. Set

$$
 b=\frac{1}{24m\sin(4\pi/7)},\qquad d=2b\sin(\pi/7),\qquad
 K=\bigcap_{i=0}^6\bigcap_{j=0}^2
       \left(W'-D^{-i-j}T^iH^j(0)\right).
$$

This is precisely the region allowed by all 21 sector inclusions
$T^iH^j K\subseteq D^{i+j}W'$. Reflection gives the other 21 for free.
It also allows diagrams with larger $b$ than in the small-height
theorem. The same three translation identities hold for any $b>0$.
Boundaries may touch. Distinct occupied bands have disjoint interiors.

Each constraint is a translate of the same triangle. Thus it specifies
three lower bounds on barycentric coordinates, one per coordinate.
Take the largest bound for each of the three. The resulting $K$ is a
translate of $(1-\eta d)W'$ for a constant $\eta$ independent of $m$.
The computation of $\eta$ in [minima](stripes.py) uses the 21 vectors

$$
 D^{-4}\left(\sum_{h=1}^j D^{4-h} -
                    \sum_{h=1}^i D^{4-j-h}\right).
$$

For a vector $u+v(1+D)/2$, with $u,v$ real, the three barycentric
increments divided by $d$ are $-u-v,u,v$. Negate the minimum of each
column and add to get $\eta$. Numerically $\eta$ is about $15.77777$
and $d$ is about $0.037087/m$, so the triangle is nonempty even for
$m=1$.

## Summing the stripes

Let $a_0<a_1<a_2$ be the phase values $\phi$ at the three vertices of
$K$. The fraction of $K$ with phase less than $h$ is

$$
 F(h)=\sum_{i=0}^2
 \frac{\max(0,h-a_i)^2}{\prod_{j\ne i}(a_i-a_j)} .
$$

Below $a_1$ this is the area of a similar corner triangle. Above
$a_1$ it is one minus the analogous area at the opposite end.
Outside $[a_0,a_2]$ it equals zero or one. Expanding the quadratics
gives the displayed formula in all four intervals.

For each $c=0,1,2$ sum $F(h+1)-F(h)$ over all integers $h$ congruent
to $c$ modulo three in $[\lfloor a_0\rfloor,\lceil a_2\rceil-1]$.
Only sums of squares on arithmetic progressions are needed. If the
largest of these fractions is $f$, the coverage is exactly

$$
 3f(1-\eta d)^2 .
$$

Indeed the 42 images have the same area and $14|W'|=|P|$.
The number of convex patches per copy is seven times the number
of bands in the winning progression. Counting partial bands at the two
ends is essential.

## A constant for this particular sequence

Let $w$ be the range of $d\phi$ on $W'$, about $0.23475027$.
The band count gives $M=7w/(3d)+O(1)$. In fact $f=1/3+O(d^2)$.
To see this, integrate the zero-mean, period-three function
$\mathbf 1_{\lfloor h\rfloor\equiv c\bmod 3}-1/3$ against $F'(h)$.
It has a bounded periodic second primitive, obtained by subtracting
the mean of its first primitive before integrating again. The density
$F'$ is continuous, zero at its endpoints and piecewise linear with
three slope changes of order $d^2$. Integrating by parts twice gives
the estimate. Equivalently, integrate separately on the two linear
segments and cancel the endpoint terms in $F'$.

The loss as a fraction of the whole is consequently
$2\eta d+O(d^2)$. Multiplying by the patch count gives

$$
 \lim_{m\to\infty} M\,(1-\text{coverage}) =
 \frac{14}{3}w\eta \ \simeq\ 17.28457 .
$$

This is a constant for the displayed drawing rule. The optimal
constant over all admissible prototypes is unknown.
