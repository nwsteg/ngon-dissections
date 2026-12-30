# From a heptagon to a regular n-gon

Here is a geometric route to the two counts in the question. It gives
$mn$ congruent parts for **every** integer $m\ge 1$ and every regular
$n$-gon with $n\ge4$. It uses only rotations and translations. A part
may have many components. The examples in the films also use reflections
when that makes a smaller drawing possible.

For the equilateral triangle, $6n=18$ follows by dividing each side into
thirds, drawing the parallels and bisecting each of the nine small triangles.
For $n(n-1)=6$ use the medians. The [general Lean theorem](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularPolygon/Positive.lean#L21-L23)
also covers $n=3$ for arbitrary $m$ with reflections allowed.

## The idea

Find a region whose $n$ rotations fill the polygon. Cut it into **bars**.
A bar is a group of $m$ translates of one patch with unit step, possibly
pointing in different directions for different bars. Every step must be
parallel to a rotation of one fixed vector through a multiple of $2\pi/n$.
The patches in a bar need not touch.

Why does that help? Write $r=\exp(2\pi i/n)$. Reverse a bar if needed so
that its step is $r^j$. Put its first patch $B$, rotated back by $r^{-j}$,
into a prototype $F$. Do this for every bar. The desired parts are

$$
r^i(F+t),\qquad 0\le i<n,\quad 0\le t<m.
$$

For each bar separately, $i-j$ runs through all rotations once. Thus its
patches end up exactly where they belong. A whole part is always an
isometric image of the same set $F$. This is the rotation-only version of
the [symmetry argument](reduction.md).

## A useful family of rhombi

Take an even integer $N$ and put $s=\exp(2\pi i/N)$. Use unit lengths for
the description, then multiply all lengths by a common factor $L$ before
cutting the bars. For $a$ modulo $N$ write

$$
W(a,\ell)=\sum_{j=0}^{\ell-1}s^{a+j}, \qquad W(a,0)=0.
$$

The points $W(a,\ell)$ form a regular $N$-gon $P_\ell$ of radius
$\sin(\ell\pi/N)/\sin(\pi/N)$, with vertex arguments $(2a+\ell-1)\pi/N$.
For $1\le\ell<N/2$ use the rhombus

$$
Q(a,\ell)=W(a+1,\ell-1)+[0,1]s^a+[0,1]s^{a+\ell}.
$$

Its four vertices, in order, are

$$
W(a+1,\ell-1),\quad W(a,\ell),\quad W(a,\ell+1),\quad W(a+1,\ell).
$$

The diagonal joining the two vertices in $P_\ell$ is one side of
$P_\ell$. Look at the annulus between $P_{\ell-1}$ and $P_\ell$.
The polygons are nested because the outer apothem minus the inner
circumradius is $\cos(\ell\pi/N)\ge0$. The two vertex sets alternate in
angle. Joining each inner vertex to the two outer vertices it faces cuts
the annulus into the inner halves of the layer-$\ell$ rhombi and the
outer halves of the layer-$(\ell-1)$ rhombi. At the center there is just
the fan of inner halves. At $\ell=N/2$ the inner vertices are side
midpoints, so the final inner halves have zero area. This proves the
rhombus tiling, including the last layer.

![One rotation region highlighted in a hexagon and a nonagon](proof/rings.svg)

The saturated colors mark one rotation region. The hexagon uses two
rhombi. The nonagon uses thirteen and the small red triangle near the
middle of its top side.

## Even n gives a connected strip

Use $N=n$, $L=m$. For each $\ell=1,\ldots,n/2-1$ take just $Q(0,\ell)$.
Its rotations give the whole layer. In this chain every rhombus has a
horizontal side of length $m$. Split it into $m$ strips of horizontal
width one. Consecutive rhombi share the horizontal side, so consecutive
strips of the same index also share an edge. The union of the first strips
is already the prototype. It is connected.

The hexagon makes a useful first example. Its chain has two rhombi, which
give the bend in each of the 36 parts.

[<img width="280" alt="Hexagon in 36 bent strips" src="gallery/6-36/bars.svg">](gallery/6-36/bars.svg)
[<img width="280" alt="One bent strip" src="gallery/6-36/bars-focus.svg">](gallery/6-36/bars-focus.svg)

## Odd n leaves just one kind of triangle

Use $N=2n$. Keep all layers through $\ell=n-3$. In layer $n-2$ keep
the full rhombi with **even** $a$. For odd $a$ keep only their inner
triangles. The result is the regular $n$-gon with vertices $W(2j,n-1)$.

To see the boundary explicitly put $P=W(2,n-3)$, $u=s$ and
$v=s^{n-1}=-\overline s$. Along one side the four successive points are

$$
P+u+1,\quad P+u,\quad P+v,\quad P+v-1.
$$

The endpoints are $W(0,n-1)$ and $W(2,n-1)$. The two middle points belong
to $P_{n-2}$. All four lie on the same horizontal line. The gap triangle
is the one with vertices $P,P+u,P+v$. Rotation by $r=s^2$ gives all other
sides and triangles.

Take one representative of each rotation orbit, two rhombi per complete
layer, one outer rhombus and one triangle. Because $n$ is odd, every
power of $s$ is $\pm r^j$ for some $j$. As soon as $m\mid L$, every
rhombus splits into bars by cutting along either side direction.

For the triangle the available steps are $u,v,1$. In coordinates along
$u,v$ these become $(1,0),(0,1),(d,-d)$, where

$$
d=\frac{1}{2\cos(\pi/n)}.
$$

This is irrational. Indeed $2\cos(\pi/n)=s+s^{-1}$ is an algebraic integer
strictly between 1 and 2, so it cannot be rational. The
[triangle lemma](proof/triangle.md) supplies a finite subdivision into
bars for a suitable integer $L$ divisible by $m$. This finishes the
construction. The case $m=1$ needs no cuts inside a rotation region.

[<img width="280" alt="Nonagon in 54 parts" src="gallery/9-54/bars.svg">](gallery/9-54/bars.svg)
[<img width="280" alt="One of the 54 parts" src="gallery/9-54/bars-focus.svg">](gallery/9-54/bars-focus.svg)

## Relation to the films

The uniform proof favors a single triangle shape. The films favor small
coordinates. The odd examples use three translates and two mirror choices
for each rotation. In a rhombus whose two axes are exchanged by a symmetry,
keep one representative of each mirrored pair. For a $3\times3$ block
on the diagonal, use the half of every unit cell with fractional first
coordinate greater than the fractional second coordinate. This test
commutes with unit translations, and exchange of axes selects the other
half. In a leg-18 triangle the half region is a half $9\times9$ rhombus
and a full leg-9 corner triangle. The [small boards](tools/odd.py)
implement this construction. A [repeating rule](proof/triples.md) gives
the cuts on a leg-nine board for every odd $n\ge 5$.

The [heptagon](gallery/7-42/) uses the shorter two-triangle arrangement
to keep the linework visible. The [coordinate checks](proof/coordinates.md)
verify each film independently of this general argument.

## Context

Qian Tang’s [project](https://github.com/dtq1997/polygon-dissection)
contains a more general sufficient condition, a formal treatment of
[rhombus rings](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularDissection/Rings.lean)
and an [odd-polygon construction](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularDissection/WideSector.lean).
The argument above and the triangle lemma are mathematical notes.
The Lean file in this repository specializes the upstream theorem. It
does not formalize these notes or certify pixels in an animation.
