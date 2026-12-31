# Every even number of copies below a prime

Let $p$ be prime. Choose **any even $k$ with $4\le k<p$** and any
target fraction below one. One list of $k$ rigid motions packs
congruent polygonal pieces inside the regular $p$-gon and also inside
the regular $2p$-gon, beating that fraction in both. Each target
uses its own prototype. Each prototype is a finite union of closed
convex polygons with nonempty interior. The copies have disjoint
interiors and stay entirely inside the target.

The list has least rotation period $p$. In fact the angles stay
fixed as the requested fraction approaches one. This restriction
matters. If we could choose arbitrary translations, parallel narrow
strips would give near packings without any angular structure.

The [main theorem](lean/PrimePacking.lean) has a Lean proof.
**Exact dissections remain a different question.** In particular
the result does not settle [Libra's prime-polygon conjecture](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/CONJECTURE.md).
The [six-copy heptagon result](stripes.md) also gives a sharp
complexity bound. The general construction here makes no comparable
efficiency claim.

## A stronger form

Write $k=2r$ with $r\ge2$. The target $P$ can be any convex polygon of
positive area in the unit disk invariant under $Cz=\bar z$ and
multiplication by $D=e^{2\pi i/n}$, provided

$$
 n\ge 2,\qquad 2r-3\le\varphi(n).
$$

Here $\varphi$ is Euler's totient. In particular any regular $N$-gon
with $n\mid N$ and a vertex at $1$ works. This angular condition
implies $2r\le n+2$. The prime case follows from $\varphi(p)=p-1$.

Let $T$ rotate by $D$ about $a$. Use the motions
$C^s T^j$, $s=0,1$ and $0\le j<r$. Given any $\epsilon>0$,
**every sufficiently small $a$ off the real axis works**.
The width and direction of the stripes may depend on $a$.
See [ManyApprox](lean/ManyApprox.lean) and
[ManyPeriod](lean/ManyPeriod.lean).

## Start one group of stripes in each sector

Take a convex fundamental sector $W$ for the $2n$ symmetries.
For instance, choose a generic linear functional and keep the point
with strictly smallest value in each orbit of distinct images.
A generic functional distinguishes all the symmetries as functions.
The omitted ties lie on finitely many lines. Thus $2n|W|=|P|$.
The proof needs only the inequality $2n|W|\ge |P|$.

Shrink $W$ about a point $c$ with a disk of radius $\rho>0$ inside.
The factor is $1-t$, with $0<t<1$. Denote the shrunken sector by
$K$. Choose $4|a|<t\rho$. Two rotations around $a$ or $\bar a$,
of any angles, displace points by at most $4|a|$ from their
centred counterparts. The shrinking leaves enough room for this.
See [Host](lean/Host.lean) and [ShrinkHost](lean/ShrinkHost.lean).

Put $H=CT^{-1}C$. For each $i=0,\ldots,n-1$ select a subset
$K_i\subset K$ as described below. Take one piece consisting of

$$
 \bigcup_{0\le i<r-1} CH^{r-1}T^i K_i
 \quad\cup\quad
 \bigcup_{r-1\le i<n} T^i K_i .
$$

Under the $2r$ motions the positions can be indexed as

$$
 C^s A_i^j T^i K_i,\qquad
 A_i=\begin{cases}H & i<r-1,\\ T & i\ge r-1.\end{cases}
$$

Indeed $T^j C H^{r-1}=CH^{r-1-j}$. This reverses a row of $r$
positions and swaps its mirror label. Every position lies inside
$C^sD^h W$ with $h=(i+j)\bmod n$. Distinct sectors cannot collide.

## A single change of colour

For positions in the same sector, undo the common $C^sT^h$.
For $A_i=T$ this returns $K_i$. For $A_i=H$ the result is $K_i$
translated by

$$
 w_{i+1}+\cdots+w_{i+j},\qquad
 w_l=D^{-l}(1-D)(\bar a-a).
$$

This follows by pulling each successive difference $H-T$ back to
the original coordinates. Only $1\le l\le2r-3$ are used. See
[Wheel](lean/Wheel.lean) and [PacketMap](lean/PacketMap.lean).

Fix an integer $L\ge3$. The real-linear coordinate $\psi(z)=\Re(zx)$
will satisfy the following requirements, to error less than $1/r$
in each congruence modulo $rL$.

$$
 \psi(w_l)\ \equiv\
 \begin{cases} -nL & l=r-1,\\ 0 & l\ne r-1.\end{cases}
$$

The choice of $x$ is justified below. A packet accumulates less than
one unit of error.

Use initial colour $b_i=i+n$ if $i<r-1$ and $b_i=i$ otherwise.
For a common integer offset $d$, take

$$
 K_i=\{z\in K\mid \lfloor\psi(z)\rfloor
 \equiv d+Lb_i+u\pmod{rL}\text{ for some }0\le u<L-2,\ u\in\mathbb Z\}.
$$

The first $r-1$ packets change colour by $-n$ when crossing step
$r-1$. All others keep their colour. At the destination sector
$h=(i+j)\bmod n$, the resulting nominal colour is exactly

$$
 h-j+\begin{cases}n&h<r-1,\\0&h\ge r-1.\end{cases}
$$

To check this, consider the packets that wrap past $n-1$. Their
starting index is at least $r-1$, so they keep colour $i=n+h-j$.
For the others, a start below $r-1$ keeps its extra $n$ precisely
when the destination is also below $r-1$.

Thus the $r$ possible values of $j$ give $r$ consecutive integer
colours in reverse order. They are all different modulo $r$. The two
unused slots per colour are enough to absorb errors of less than one
in either direction. Equal colours with the same $j$ would also have
the same $i$. All positions are disjoint. See
[StripeLabels](lean/StripeLabels.lean),
[StripeTiming](lean/StripeTiming.lean) and
[StripeSelection](lean/StripeSelection.lean).

## The coverage

Average over $d=0,\ldots,rL-1$. For each $i$, every point of $K$
is retained for exactly $L-2$ offsets. Some one offset therefore
retains total area at least $n(L-2)|K|/(rL)$ across the $n$ packets.
Multiplying by $2r$ gives coverage at least

$$
 (1-2/L)(1-t)^2 |P| .
$$

Take $t$ small and $L$ large. Independently of the stripe frequency,
there are only finitely many cuts on the bounded sector. Closing the
interior of the prototype preserves area and containment, and the
interiors of different images remain disjoint. See
[ChooseOffset](lean/ChooseOffset.lean), [PacketProof](lean/PacketProof.lean)
and [ManyPack](lean/ManyPack.lean).

## Why the phases can be aligned

This is the continuous form of Kronecker's approximation theorem.
The first $\varphi(n)$ powers of a primitive $n$th root are linearly
independent over the rationals, by the degree of its cyclotomic
polynomial. Multiplication by a common nonzero complex number
preserves integer independence. This applies to the $w_l$ because
$a\ne\bar a$. It remains to give a simultaneous approximation for
integer-independent vectors. The following finite averaging proof
is included so the Lean check has no external approximation assumption.

For $m$ vectors $v_l$ and desired phases $t_l$ in radians, set
$z_l=\exp(i(\Re(v_l x)-t_l))$ and $S_N(z)=1+z+\cdots+z^{N-1}$.
For a positive integer $N$ consider

$$
 F(x)=\prod_{l=1}^m S_N(z_l)^m S_{mN+1}(\bar z_l).
$$

A finite sum of plane waves bounded in absolute value by $B$ has
constant coefficient of absolute value at most $B$. For each nonzero
frequency $v$ average the function at $x$ and $x+\pi/v$. The term
at $v$ cancels, no new frequencies appear, and the constant term and
bound are preserved. Repeat finitely many times.

The constant term of $F$ is $N^{m^2}$. Independence requires zero
net exponent in each coordinate. Each of the $m$ digits from $S_N$
can be chosen freely and their sum is the unique digit required in
the conjugate factor.

Suppose that for every $x$ at least one coordinate has
$|z_l-1|\ge\delta>0$. Both geometric sums at that coordinate are
bounded by $2/\delta$. Each other factor is bounded by
$N^m(mN+1)$. Hence

$$
 |F(x)| \le (2/\delta)^{m+1}
       \bigl(N^m(m+1)N\bigr)^{m-1}=O(N^{m^2-1}).
$$

This contradicts the constant term for large $N$. We can make all
the $z_l$ arbitrarily close to one at once. Rescaling from radians to
a period of $rL$ gives the desired coordinate.

The relevant proofs are [FiniteMean](lean/FiniteMean.lean),
[ConstWave](lean/ConstWave.lean), [WaveBound](lean/WaveBound.lean),
[PhaseApprox](lean/PhaseApprox.lean) and [FreePowers](lean/FreePowers.lean).
The use of mirror-related centres builds on the two-centre method in
[Qian Tang's project](https://github.com/dtq1997/polygon-dissection/tree/7f0f42cca576c917f46c061e6981f21f323a70de/proofs/pentagon-six).
The schedule, alignment and packing argument here should be assessed
separately from the ongoing exact-dissection question.
