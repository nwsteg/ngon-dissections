# A rank bound for two signed matrices

The [Lean theorem](lean/RankSpace.lean) proves the rank estimate
in the [finite mass formulation](lean/README.md#the-common-kernel-rank-lemma).
It is
independent of the proposed positive constructions. The two matrices,
their use with Fourier characters, and the idea of using the first
three Taylor coefficients come from
[Libra's heptagon argument, §§2–5](https://github.com/yingqi-z20/congruent-polygon-dissections/blob/ac8c6c5121e1be2c278d9aa60949a3a6766f2dcf/heptagon6/%E4%B8%83%E9%98%B6%E6%97%8B%E8%BD%AC.md).
That argument treats four signed terms after a geometric symmetry
pair has been removed. Here the number of terms is arbitrary.
The key differences are using two free coordinates from shifting
the prototype, retaining the cubic equation on a subspace of half
the ambient dimension, and specializing a single pair of translations.
This allows us to work directly with all six terms.

Let $\Gamma$ be a finite cyclic group of complex units,
$k=\mathbb Q(\Gamma)$, and take $l$ data
$$
         \alpha_j\in\Gamma,\qquad b_j\in\mathbb C,\qquad
         \epsilon_j\in\{1,-1\},\qquad 1\le j\le l .
$$
Use formal monomials $X^v$ with $X^u X^v=X^{u+v}$ in the group
algebra of the additive complex plane, with complex coefficients.
This algebra is an integral domain. Each finite calculation takes
place in a Laurent polynomial ring on a basis of a finitely
generated subgroup. Work over the fraction field. Define
$$
 \begin{aligned}
 (H_+ f)(z)&=\sum_j\epsilon_j X^{z b_j} f(z\alpha_j),\\
 (H_- f)(z)&=\sum_j\epsilon_j X^{z\bar b_j} f(z/\alpha_j),
               \qquad z\in\Gamma .
 \end{aligned}                                                       \tag{1}
$$

**Rank lemma.** If $H_+,H_-$ have a common nonzero left null vector
and $b_1=0$, then
$$
       \dim_k\operatorname{span}_k\{b_j,\bar b_j:1\le j\le l\}
                                    \le l-1 .                        \tag{2}
$$
In particular this bounds the dimension by five for six terms.
No distinctness of linear parts is required.

## Specialization and the two free coordinates

Replacing $b_j$ throughout by $b_j+\alpha_j v$ multiplies column
$x$ of $H_+$ by $X^{x v}$ and column $x$ of $H_-$ by
$X^{x\bar v}$. It preserves the common left nullspace. Assume for a
contradiction that the dimension in (2) is at least $l$. Choose $v$
and $\bar v$ independent over $k$ modulo the original span. This
is possible by avoiding countably many proper real affine subspaces
of the plane, one for each possible relation. The new span contains
both $v$ and $\bar v$ by $b_1=0$, so its dimension is at least $l+2$.
Until the last section use $b_j$ for these **shifted** entries and
$V$ for their span together with their conjugates.

As $f:V\longrightarrow\mathbb C$ ranges over $k$-linear functions,
the lists
$$
             (q,q')=(f(b_j),f(\bar b_j))_{j=1}^l
$$
fill a complex vector space $U\subset\mathbb C^{2l}$ of dimension
$\dim_k V\ge l+2$. It is preserved by simultaneous conjugation
and interchange of the two blocks. The functions need not commute
with conjugation. We will use $q'$ as a separate list.

Clear denominators in a nonzero common left null vector.
Write it as $y_z=\sum_x y_{z,x}X^x$ with finite support in
both indices. Allow $f$ to be defined on the whole complex
plane, still linear over $k$. Any such function on $V$ extends,
so the lists above are unchanged. Define the finite moments
$$
                   m_r(z,f)=\sum_x y_{z,x} f(x)^r/r!.
$$
Let $m$ be the first index at which some $m_r(z,f)$ is nonzero
for some $f,z$. Such an index exists by the Vandermonde determinant
applied to the distinct $x$ in one nonzero row, taking $f$ to
be the identity. Choose a power character $\chi(z)=z^d$ for
which $\sum_z \chi(z)m_m(z,f)$ is nonzero at some $f$, by the
same argument on the distinct row indices. Put
$$
 \begin{aligned}
        a_j&=\alpha_j^{-1},\qquad
        v_{k,j}=\epsilon_j\chi(\alpha_j)a_j^k,\qquad
        s_k=\sum_j v_{k,j},\\
        Y_k(f)&=\sum_z \chi(z)z^{-k}m_{m+k}(z,f),\qquad
        u_k=Y_k(f)/Y_0(f)\quad\text{if }Y_0(f)\ne0 .
 \end{aligned}
$$
Here a subscript $k$ is an integer index, distinct from the field
$k$. Put $v_k=(v_{k,j})_j$. Denote evaluation of a diagonal form
by $v_k q^i=\sum_j v_{k,j}q_j^i$. The bar on a coefficient only
conjugates that coefficient.

Apply the two matrices on the right to the character column
$\chi(z)z^{-k}$. After multiplication on the left by $y$,
apply the linear test on monomials
$X^x\mapsto f(x)^{m+k}/(m+k)!$. Expand each translated moment
by the binomial theorem. The terms of shifted degree $i>k$
contain a moment of degree below $m$, so all vanish. In the
remaining terms the shift by $z b_j$ gives $(zq_j)^i/i!$,
and similarly for $z\bar b_j$. Dividing by $Y_0(f)$ gives
$u_0=1$ and
$$
       \sum_{i=0}^k u_{k-i}\frac{v_k q^i}{i!}=0,\qquad
       \sum_{i=0}^k u_{k-i}\frac{\bar v_k (q')^i}{i!}=0.              \tag{3}
$$

Only the lists from $Y_0(f)\ne0$ have been used. They suffice to test
**every polynomial identity** on $U$. Indeed connect one substitution
where $Y_0$ is nonzero to any other by an affine line in substitution
space. Along this line $Y_0$ is a nonzero univariate polynomial,
so a tested identity holds at all but finitely many parameters,
and hence at every parameter. In particular we only restrict
to subspaces after eliminating the $u_k$ by polynomial identities.

## The first two orders

The zero order gives $s_0=0$. If $s_1\ne0$, the first equation at
order one makes $u_1$ a linear form. At order two eliminate $u_2$
with both coefficients of the combination nonzero. This is possible
also when $s_2=0$. On $u_1=0$ the result is a nondegenerate diagonal
quadratic form on $\mathbb C^{2l}$ vanishing on a space of dimension
at least $l+1$. This is impossible because a totally isotropic
subspace is contained in its own orthogonal complement. Thus
$$
              s_1=0,\qquad v_1 q=\bar v_1 q'=0
                           \quad\text{on } U.                       \tag{4}
$$

We claim $s_2\ne0$. Otherwise let $B=v_2 q,\ B'=\bar v_2 q'$,
$Q=v_2 q^2,\ Q'=\bar v_2 (q')^2$. Equation (3) gives
$2u_1 B=-Q$ and $2u_1B'=-Q'$. If $B$ vanishes on $U$ then so
does $B'$ by its conjugate interchange symmetry. This forces
$Q=Q'=0$, impossible by the same dimension test. If $B,B'$ are
nonzero and proportional, $Q,Q'$ are proportional with the same
nonzero ratio, again impossible. If they are independent, $QB'=Q'B$
holds everywhere on $U$. On $B=B'$ it forces $Q=Q'$ since
$B$ is not identically zero there. This would make the nondegenerate
quadratic $Q-Q'$ vanish in dimension at least $l+1$, another
contradiction. This proves the claim.

Use the normalized forms
$$
   A=v_2 q/s_2,\quad A'=\bar v_2 q'/\bar s_2,\quad
   B=v_2 q^2/s_2,\quad B'=\bar v_2(q')^2/\bar s_2
$$
for the rest of the proof. Thus
$$
       u_2=-A u_1-B/2=-A'u_1-B'/2,\qquad
                      2(A-A')u_1=B'-B .                            \tag{5}
$$
The quadratic $B'-B$ cannot vanish on $U$ or on any hyperplane
of $U$, again by nondegeneracy in $2l$ variables. In particular
$A-A'$ is a nonzero linear form on $U$.

## A half-dimensional subspace of a cubic

Choose $\lambda\ne0$ so $s_3=\lambda\bar s_3$, taking one if
both sides vanish. Let
$$
   C=v_3 q-\lambda\bar v_3 q',\quad
   R=v_3 q^2-\lambda\bar v_3(q')^2,\quad
   P=v_3 q^3-\lambda\bar v_3(q')^3 .
$$
The order-three elimination in (3) gives
$6u_2 C+3u_1R+P=0$. By (5),
$$
       2(A-A')(P-3B'C)=3(B-B')(R-2A'C).
$$
The linear form $A-A'$ cannot divide $B-B'$ on $U$. Therefore
there are linear forms $X,Y$ on $U$ such that
$$
 \begin{aligned}
       X+Y&=C,\\
       R&=2A X+2A'Y,\qquad P=3B X+3B'Y .
 \end{aligned}\tag{6}
$$
Indeed set $X=(R-2A'C)/(2(A-A'))$ and $Y=C-X$.

Put $W=U\cap\ker X\cap\ker Y$. We have $\dim W\ge l$ and
$P=R=0$ on $W$. Here is a direct way to classify the possibility.
Write the $2l$ coordinates as $x_i$ and the common diagonal
coefficients of $P,R$ as $c_i\ne0$. The bilinear form
$$
                        \langle x,y\rangle=\sum_i c_i x_i y_i
$$
is nondegenerate. By polarizing the quadratic we have
$W\subset W^\perp$. Thus $\dim W=l$ and $W=W^\perp$.
Polarizing the cubic gives
$\langle x y,z\rangle=0$ for all $x,y,z\in W$, with $xy$ the
coordinatewise product. Hence $W$ is closed under this product.

Fix an index $i$. Its coordinate cannot vanish identically on $W$,
since then the coordinate vector $e_i$ belongs to $W^\perp=W$.
Choose $x\in W$ with $x_i=1$ and support of minimum size.
There is a second index $j$ in that support since $R(x)=0$.
For every $y\in W$ we have $y_i=y_j$. Otherwise
$xy-y_j x$ could be rescaled to a smaller such vector, as its
$j$-th entry is zero. Therefore
$$
                    c_i^{-1}e_i-c_j^{-1}e_j\in W^\perp=W .
$$
Equality of the two coordinates in this vector gives $c_j=-c_i$
and $e_i+e_j\in W$. There can be no third index agreeing with
$i$ on $W$, by this last vector. The $2l$ coordinates thus occur
in pairs, equal on $W$ and carrying opposite coefficients.

The [Lean proof](lean/Diagonal.lean) of this pairing step works
over any field of characteristic zero.

## The pairs of motions

By the first linear identity of (4), no pair can join the two
blocks of coordinates. Such a pair would give a vector with
only one nonzero entry in the first block and that coefficient
of $v_1$ is nonzero. In particular $l$ must be even. For each
pair $i,j$ in the first block we have
$$
            v_{1,i}=-v_{1,j},\qquad v_{3,i}=-v_{3,j}.
$$
It follows that $a_j=\pm a_i$. Differentiate the last identity
of (6) in an arbitrary direction $(h,h')\in U$ at the vector of
$W$ supported on just this pair, with both entries one. The
terms containing $X$ and $Y$ before differentiation vanish, and
we obtain
$$
       v_{3,i}(h_i-h_j)
           = (v_{2,i}+v_{2,j}) X(h,h')/s_2.                         \tag{7}
$$
When $\alpha_i=\alpha_j$ this implies $h_i=h_j$. When
$\alpha_i=-\alpha_j$ the ratio $(v_{2,i}+v_{2,j})/v_{3,i}$
equals $2\alpha_i$. In both cases
$$
               h_i-h_j=(\alpha_i-\alpha_j)X(h,h')/s_2 .
$$
Take the actual vector $(b,\bar b)\in U$ from the inclusion
$V\subset\mathbb C$. With $v_*=X(b,\bar b)/s_2$ we may therefore
shift once more, subtracting $\alpha_i v_*$ from each $b_i$.
The resulting translations agree on each pair. Write them as
$c_1,\ldots,c_{l/2}$, now indexed by pairs. They and their
conjugates are independent over the field $k$. Indeed the span
before subtracting was of dimension at least $l+2$ and is contained
in the span of these $l$ numbers and $v_*,\bar v_*$.

Equal-angle pairs cancel in both matrices, since (4) on a pair
forces their two signs to be opposite. There is at least one
opposite-angle pair, since otherwise $s_2=0$. For every opposite-angle
pair the ratio of the signs is the same number
$\sigma=\chi(-1)\in\{1,-1\}$, again by $v_{1,i}=-v_{1,j}$.

Choose one opposite-angle pair. Specialize all other pair translations
and conjugates to zero in the exponents. On this chosen pair send
$z c_i$ to $\operatorname{Re}(a z)$ and $z\bar c_i$ to
$-\operatorname{Re}(a z)$, taking the real exponential of each
new exponent. This is a legitimate additive substitution using the
independence just proved. Choose $a\in\mathbb C$ such that
$\cosh(\operatorname{Re}(a z))>l/2$ for every $z\in\Gamma$.
One may avoid finitely many lines and then rescale.

There is still a nonzero common left null vector. Here is a
direct check even if substituting in the original $y$ would give
zero. Extend the indicated additive map on exponents to the plane
as the real part of a $k$-linear function. Write it as $g$.
In the shifted group-ring equations test monomials by
$X^x\mapsto \exp(g(x))x^r$. Take $r$ least such that
$\sum_x y_{z,x}\exp(g(x))x^r$ is nonzero for at least one row.
Existence follows again by Vandermonde. All terms of lower degree
in the binomial expansion vanish. Thus these weighted moments give
a nonzero common left null vector of the two specialized matrices,
again denoted by $y$.
Put $E_z=\exp(\operatorname{Re}(a z))$ and set
$$
 U_z=y_z+\sigma y_{-z},\qquad
 V_z^\pm=E_z^{\pm1}y_z+\sigma E_z^{\mp1}y_{-z}.
$$
For each $z$ choose the column of $H_+$ where the first member
of the chosen pair uses row $z$, and the corresponding column of
$H_-$, possibly different. The chosen pair contributes $V_z^+$
and $V_z^-$ up to its common first sign. Every other surviving
pair contributes a signed $U_x$. Thus
$$
 |V_z^\pm|\le(l/2-1)\max_x|U_x|,\qquad
 V_z^++V_z^-=2\cosh(\operatorname{Re}(a z))U_z .
$$
At a maximum these force $U_z=0$ for all $z$. Both $V_z^\pm$
then vanish too. Since $E_z\ne E_z^{-1}$ this forces $y=0$,
a contradiction. This proves (2).
