# Counting orientations on a prime-power grid

Suppose a proposed dissection of the regular heptagon uses six
placements. Each direct relative rotation is a multiple of one
forty-ninth of a turn. Pick **any** of the six images as the reference.
Then exactly three images, counting the reference itself, must have
the same orientation as the reference, and three must have the
opposite orientation.

This conclusion concerns the given motions. It does not assert that
a reflection of the polygon pairs up the six images.

## A test on the period, independent of the side count

Fix a regular $n$-gon with $n\ge5$. Suppose the $k\ge3$ congruent
placements have a common period $p^e$ for a prime $p$. Pick a
reference placement. Count the $a$ placements that preserve orientation
relative to it, including itself, and the $b$ that reverse orientation.

**If $p\nmid k$, then $a\equiv b\pmod p$.** There is no upper bound on
$k$. Equivalently, $2a\equiv k\pmod p$.

| Angular grid | Piece count | Necessary conclusion |
|---|---|---|
| Any power of two | Any $k\ge3$ | $k$ must be even. |
| 49 divisions | 6 | Three of each orientation. |
| 49 divisions | 9 | Eight of one orientation and one of the other. |
| 49 divisions | 12 | Six of each orientation. |
| Any power of $p$ | Any $k$ with $p\nmid k$ | Both orientations must occur. |

For example, an octagon cannot be cut into 2,027 congruent polygonal
pieces with all direct relative angles on a power-of-two grid. If it
could, the two orientation counts would have the same parity. Their sum
is odd. The table gives restrictions on hypothetical dissections. It
makes no existence claim for the listed counts.

The congruence yields **exactly half of each orientation** for
$3\le k<p$ and also for **every even $k$ with $3\le k<2p$**.
In the first range $|a-b|<p$. In the second, $p$ is odd and $k$
is even, so $p$ cannot divide $k$ and $a-b$ is even. Then $2p$
divides $a-b$, whose absolute value is less than $2p$.

The exception $p\mid k$ matters. For $n=p\ge5$, a fan of $p$
triangles from the centre uses only rotations on the $p$-step
grid. All $p$ placements have the same orientation.

The prime $p$ comes from the **period**. It need not equal the number
of sides. The conclusion applies to ordinary polygonal dissections
and to the confined signed covers defined in [the construction](all-even.md). As usual, a common
period bounds all direct relative rotations. It need not be the least
period. There is no assertion here for rotations without a common
period or for periods with two or more distinct prime factors.

See [the proof from the dissection predicate](lean/Balance.lean) and
[the extension to signed covers](lean/SignedBalance.lean).

## A complete signed classification at powers of the prime

For $3\le k<p$ and **every $e\ge1$**, each of the following
conditions is equivalent to $k$ being even.

* There is a signed $k$-copy cover of the regular $p$-gon with
  common period $p^e$.
* There is such a cover of the regular $2p$-gon.
* One list of $k$ motions of **least period $p$** works for both,
  using a separate signed pattern for each polygon.

The obstruction supplies necessity for each polygon separately.
The [construction for all even counts](all-even.md) supplies the
converse at the least possible period for the prime polygon.
[The formal statement](lean/Powers.lean) uses an index set of
size $k$ without assuming an even number of placements.

For example, under these angular restrictions, a regular 11-gon
admits eight signed copies at period 11, while a regular 22-gon
cannot admit seven at period 121. On the heptagon with six
copies the surviving 3–3 split is necessary. Ordinary existence
does not follow.

## Why the two counts agree modulo the prime

### Step 1. Forget the translations

Use the [endpoint construction](orders.md) on all $q$ rotations
and their reflected views. The square matrix $A$ has entries in
the integral group ring of translations. Each placement permutes
the views and introduces one translation monomial in each row.

Of the $q$ direct views, exactly $d$ line up with the target polygon.
They form a subgroup, so $d\mid q$. The reflected views give either
no matches or another $d$. To see this, choose the reference
reflection to be one of the matching views when possible.
See [the matching-view count](lean/ViewHits.lean).

If $A$ were nonsingular, clearing the chord factors as in
[the period proof](orders.md) would give an integral solution of
$Aw=\mathbf 1_{\rm matches}$. Set every translation monomial to
one and sum all rows. This would force $k$ to divide $d$ or $2d$.
But $p\nmid k$ gives $\gcd(k,q)=1$, and $k\ge3$, so neither is possible.

Thus $A$ is singular. Send every monomial to one and reduce the
integers modulo $p$. The resulting matrix $B$ remains singular
because this operation commutes with the determinant. The translations
have disappeared. This [reduction](lean/ModViews.lean) works even
when many different translations occur in the same entry.

### Step 2. Turn a null vector until it becomes constant

Let $R$ rotate the index of each view by one position. It commutes
with the permutations coming from the placements, hence with $B$.
Over the field with $p$ elements,

$$
 (R-I)^q=R^q-I=0,\qquad q=p^e .
$$

Take a nonzero vector in the kernel of $B$ and keep applying
$R-I$. The last nonzero vector is still in the kernel and is fixed
by $R$. It has one value $x$ on the direct views and one value $y$
on the reflected views. They are not both zero.
See [the invariant vector](lean/InvariantViews.lean).

### Step 3. Only two equations remain

Let $a$ placements preserve orientation and $b$ reverse it.
Within each row of the reduced system, $a$ summands stay in the
same orientation and $b$ switch it. Thus

$$
 ax+by=0,\qquad bx+ay=0 \quad\text{in }\mathbb F_p.
$$

Adding gives $k(x+y)=0$. Since $p\nmid k$, we get $y=-x$ with
$x\ne0$. Substitution gives $a\equiv b\pmod p$. If all placements are
direct relative to one, $a=k$ and $b=0$, contradicting $p\nmid k$.
See [the two counts](lean/CountViews.lean).

## Related work

The endpoint method uses [Qian Tang's RegThree library](https://github.com/dtq1997/polygon-dissection/tree/7f0f42cca576c917f46c061e6981f21f323a70de/RegThree).
[Libra's work on orientations](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/oddsmall/orientation.zh.md)
also considers the endpoint matrix after the translations are removed.
For six copies of odd polygons with $3\nmid n$, [Libra's prime-power
analysis](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/pent6/素数幂旋转群.md)
already derives a 3–3 split and a stronger pairing conclusion in
its setting. The proof here uses a short argument in characteristic
$p$ for arbitrary $n\ge5$ and $k\ge3$ with $p\nmid k$, including
signed covers. For $k<p$ it combines with a signed existence theorem. No priority claim is
made for the special cases.
