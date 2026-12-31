# Which rotation orders are necessary?

**Theorem, verified in Lean.** Let a regular $n$-gon, $n\ge5$, be cut
into $l\ge3$ congruent polygonal parts. We allow a finite union of
polygons for each part, including disconnected unions and holes. Each
isometry moves the entire part. Write the placements as $g_i$.
Suppose that every orientation-preserving motion $g_j g_i^{-1}$ has
rotation angle a multiple of $2\pi/q$ for one fixed positive integer
$q$. Translations have angle zero. Reflected motions are allowed, with
no prescribed axes.

If $\gcd(q,n)=1$, the count obeys

$$
  l\ \ge\
  \begin{cases}
  \varphi(n)+1 & \text{if }n\text{ has an odd divisor greater than one},\\
  \varphi(n) & \text{if }n\text{ is a power of two}.
  \end{cases}
$$

Here $\varphi(n)$ counts the integers in $1,\ldots,n$ coprime to $n$.
The theorem concerns **every choice of placements** of the congruent
parts, even if a shape has symmetries of its own. A finite rotation group
has a common period, given by its order. If there is no finite period,
this theorem makes no restriction on the angles.

| Sides | Consequence for six parts unless otherwise indicated |
|---|---|
| 5 | For three or four parts every common period must be divisible by five. |
| 7 | Every common period must be divisible by seven. |
| 13 | Every common period must be divisible by thirteen. This holds throughout the range of three to twelve parts. |
| 14 | An odd common period must be divisible by seven. The case of an even period remains outside this conclusion. |
| 15 | A common period must be divisible by three or five. |
| 16 | A common period must be even. |
| 49 | Every common period must be divisible by seven. This test alone does not require a multiple of forty-nine. |

For any prime $p\ge5$, taking $n=p$ gives the restriction $p\mid q$
for **every** $3\le l<p$. For prime powers $n=p^a\ge5$ with odd $p$,
it gives $p\mid q$ for $3\le l\le p^{a-1}(p-1)$.

## How the bound arises

A heptagon illustrates the argument. Imagine six congruent copies,
with a period $q$ coprime to seven. The following dimensions are over
the field $K$ obtained by adding the allowed rotations to the rationals.
Treat a point in the plane as a complex number.

1. **Count endpoints.** In one chosen direction, keep the starts and
   ends of edges with opposite signs. Contributions at an internal
   seam cancel. Rotate and reflect the entire picture. In each view
   the sum over all six copies must agree with the outer boundary.
   Each translation moves every endpoint in its row by the same amount.
2. **Find a dependence between views.** Record an endpoint at $x$ by
   a formal symbol $X^x$ with $X^xX^y=X^{x+y}$. This turns the shifts
   into a square matrix. If it were nonsingular, two suitably chosen
   groups of edges would let us divide out the target endpoints while
   keeping integral coefficients. The sum of all coefficients on the
   left would be a multiple of six. On the right it would be one or
   two, counting the views that match the target. This forces a left
   null vector. Comparing all the views forces opposite weights on
   each pair of rows related by the target reflection.
3. **At most five dimensions.** Use one image as the prototype and
   put the reflection axis on the real line. Write each motion as
   a rotation followed by a translation, optionally followed by this
   reflection. Call the translations $b_i$. The dependence now gives
   a common left null vector for the two signed matrices in the
   [rank lemma](rank.md). It proves that all $b_i$ and $\bar b_i$
   together span at most five dimensions over $K$.
4. **At least six dimensions.** Identify points whose difference lies
   in that span. Now the shifts disappear. Every endpoint class on
   the left occurs with net coefficient divisible by six. Testing a
   nonzero class of one endpoint on the right forces the adjacent
   vertex to represent the same class up to sign. The sum of all seven
   vertices is zero. An odd number of signed copies of one nonzero
   class cannot cancel, so **every vertex belongs to the span**.
   But the first six vertices are linearly independent over $K$.
   This follows from $\varphi(7q)=6\varphi(q)$.

For a general polygon use an odd cycle of equally spaced vertices
in step 4 whenever possible. For powers of two, the classes of all
the vertices together still span at most one dimension, explaining
the difference of one in the theorem.

There is a small point in Step 2 for the pentagon. The three chord
directions in the comparison at vertex zero have labels 1, 2 and 3
modulo $n$. Clear the first two factors using the directions at vertex
one, with labels 3, 4 and 5. Clear the last factor using vertex two,
with labels 5, 6 and 7. Every label difference in its own comparison
lies between 1 and 4. Only the individual factors have to be cleared.
The two sets of three directions may overlap. See
[Chords](lean/Chords.lean).

## Scope and credit

The formal proof runs from the definition of
[polygonal dissection](https://github.com/dtq1997/polygon-dissection/blob/7f0f42cca576c917f46c061e6981f21f323a70de/RegularDissection/Basic.lean)
to the [bound](lean/Obstruction.lean). See the
[reproduction instructions](lean/README.md#reproducing-the-checks).
The proof makes no claim about whether the still open cases admit exact dissections.

The special restriction for six copies of a heptagon already appears
in [Libra's work](https://github.com/yingqi-z20/congruent-polygon-dissections/tree/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/heptagon6),
which also considers infinite rotation groups. This argument develops
the common-kernel method for arbitrary counts and uses the endpoint
geometry and algebra in [Qian Tang's Lean project](https://github.com/dtq1997/polygon-dissection/tree/7f0f42cca576c917f46c061e6981f21f323a70de/RegThree).
The contribution here is the general rank bound, the derivation without
assuming any symmetric pairs of pieces, and the formal proof of the
stated general theorem. We make no claim of priority for the special
cases.
