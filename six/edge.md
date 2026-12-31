# Why these six copies must leave a hole

There are two ways to cover the two ends of a short chain near the
boundary. **Both use its middle.** An ordinary packing misses at least
one end. A signed cover must subtract one unit at the middle.

This test works in a whole strip. It proves a positive lower bound on
the missing area even with arbitrarily many pieces of detail. The
[striped packing](stripes.md) shows that the rate in the centre
separation is sharp. All the bounds below have [Lean proofs](lean/).

## Scope and related work

Use a regular heptagon $P$ of circumradius one with centre zero and a
vertex at $1$. Let $Cz=\bar z$, $D=e^{2\pi i/7}$. The six placements
are $1,T,T^2,C,CT,CT^2$ where $T$ rotates by one seventh of a turn
about $ib$. We use $0<b\le 1/1000$. These are the very motions
that give [exact signed covers](natural.md) at selected heights $b$.

[Libra's common-centre result](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/七边形共心角度.md)
already rules out ordinary dissections for a larger range of centres.
The argument here isolates a three-point identity. It gives an
elementary quantitative bound, applies to arbitrary real weights and
explains where cancellation occurs in this signed construction.
It leaves other arrangements of the six motions open.

## A count that holds for every confined pattern

Put $H=CT^{-1}C$ and $d=2b\sin(\pi/7)$. Multiplying out gives

$$
 T x=Dx-dD^4,\qquad H x=Dx+dD^4.
$$

Allow independent weight functions $f,g$. A nonzero $f(p)$ requires
$p,Tp,T^2p$ in $P$. A nonzero $g(p)$ requires $p,H^{-1}p,H^{-2}p$
in $P$. The total weight is

$$
 F(p)=f(p)+f(T^{-1}p)+f(T^{-2}p)+g(p)+g(Hp)+g(H^2p).
$$

For the six placements of one pattern, take $g(p)=f(Cp)$.
Choose $x$ near the edge $[D^2,D^3]$ as specified below and set

$$
 x\xrightarrow{T} y\xrightarrow{H} z.
$$

All three points are inside. The six points
$T^{-1}x,Hx,H^{-2}x,Hz,T^{-1}z,T^2z$ are outside.
For instance, any $T$ triple that contributes to $x$ and starts
before it would have to pass through $T^{-1}x$. A triple in the
other direction through $x$ would need $Hx$ or $H^{-2}x$.
The same check at $z$ leaves only the reverse triple ending there.
Confinement now gives

$$
 F(x)=f(x),\qquad F(z)=g(z),\qquad
 F(y)=F(x)+F(z)+f(y)+g(y).
$$

In particular, $F(x)=F(y)=F(z)=1$ forces $f(y)+g(y)=-1$.
This holds generically throughout the test strip if the cover is
exact off finitely many lines. Pull the exceptional lines back
along the three maps to choose all three points at once. The
[formal proof](lean/NegativeMass.lean) even permits any meagre
exceptional set. The pointwise identity also immediately gives
the same conclusion almost everywhere in the strip for a count
exact off a set of area zero.

## Checking the geometry

Write $A=\Re D$, $B=\Re D^2$, $G=\Re D^3=\Re D^4$. The only
strict estimates needed for the exclusions are

$$
 B<-1/5,\qquad G<-1/5,\qquad A+B>1/5.
$$

They follow, for example, from the sine bounds at $\pi/14$ and
the quadratic lower bound on cosine in [SevenRoots](lean/SevenRoots.lean).
We have $\Re p\ge G$ on $P$, and this remains true at $D^k p$.

Take $u\ge0$, $v\ge d$, $u+v=1-d/10$, and $|e|<d/20$. Set

$$
\begin{aligned}
 x&=uD^2+vD^3+e,\\
 y&=uD^3+(v-d)D^4+De,\\
 z&=(u+d)D^4+(v-d)D^5+D^2e.
\end{aligned}
$$

In each line the unused convex weight is at least $d/10$.
The disk of radius $1/2$ is inside $P$, so all three perturbations
fit. Also $\Re(Dx)<G+d/5$ since $-1\le G$.

For each candidate $w$ below, expand $D^kw$ using $D^7=1$.
The last column gives the difference in real parts divided by $d$.

| $w$ | $k$ | $(\Re(D^kw)-\Re(Dx))/d$ |
|---|---|---|
| $T^{-1}x$ | 2 | $B$ |
| $Hx$ | 0 | $G$ |
| $H^{-2}x$ | 3 | $-A-B$ |
| $Hz$ | 5 | $B$ |
| $T^{-1}z$ | 0 | $G$ |
| $T^2z$ | 4 | $-A-B$ |

Every entry gives $\Re(D^k w)<G$ and hence $w\notin P$.
See [OutsideChain](lean/OutsideChain.lean),
[InnerChain](lean/InnerChain.lean) and [CountChain](lean/CountChain.lean).
The open strip is nonempty whenever $0<d\le10/11$.

## Measuring the loss

For $d\le 1/10$ the strip contains a rotated open rectangle of area
$d/20$. In coordinates $Dx$ use

$$
 |\Re(Dx)-(1-d/10)G|<d/20,\qquad |\Im(Dx)|<1/4 .
$$

Indeed choose $u-v=\Im(Dx)/\sin(\pi/7)$. Its absolute value is
less than $5/8$, so $u\ge0$ and $v\ge d$ as required.

For disjoint measurable copies the count is zero or one. If the
two ends are both covered, the middle would have count at least
two. Thus if $L$ is the uncovered set, the rectangle in $x$
coordinates lies in $L\cup(HT)^{-1}L$. The motion preserves area.
Writing $U$ for one piece, this gives

$$
 |P|-6|U|=|L|\ \ge\ d/40\ >\ b/50.
$$

For closed polygonal pieces apply the argument to their interiors.
Removing the boundaries costs no area. See
[StripArea](lean/StripArea.lean), [PackGap](lean/PackGap.lean) and
[Ordinary](lean/Ordinary.lean). The constants are deliberately
conservative. It is the linear dependence on $b$ that matters.
