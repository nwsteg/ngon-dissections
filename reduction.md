# From translated patches to congruent parts

Let $G$ be the $2n$ rotations and reflections of a regular $n$-gon $P$ about its
center. Fix a nonzero vector $v$ and a positive integer $k$. Write $g$ for a
symmetry acting on points and on vectors, with the center as the origin.

Suppose one can cover a fundamental region of $P$ by groups of the form

$$
B,\quad B+w,\quad \ldots,\quad B+(k-1)w
$$

using finitely many polygonal patches $B$, where the step $w$ can vary from
group to group but must equal $g v$ or $-g v$ for some $g$ in $G$. A fundamental
region here is a polygonal set whose $2n$ images tile $P$. Every covering in
this statement is required to have disjoint interiors.

Reverse the order of any negative group so that $w=g v$. For each group put
$g^{-1}B$ into a single set $F$. The $2nk$ parts are

$$
h(F+jv),\qquad h\in G,\quad 0\le j<k.
$$

Indeed, for each individual group the map $h\mapsto hg^{-1}$ permutes $G$.
The resulting patches run through all the images of that group exactly once.
This proves coverage and disjointness of interiors. The motions act on the
whole of $F$, so congruence is automatic.

The remaining geometric problem is to find these groups. The same proof works
if one uses rotations only and a fundamental region for that smaller group.
