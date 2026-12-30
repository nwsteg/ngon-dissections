# Congruent dissections of regular polygons

A regular heptagon, 42 congruent parts. Which numbers in this example can we vary?

[Cinna Davis's animation](https://x.com/1337isnot1337/status/2138311656354529551)
shows each part in isolation at about 5.6 seconds. A part can consist of many
separate patches. A single rigid motion has to carry **all** those patches to the
next part, preserving their relative positions. Reflections are allowed.
We take finite unions of closed polygons, permit shared boundaries and require
disjoint interiors and exact coverage.

## Questions

For a regular $n$-gon, investigate $6n$ and $n(n-1)$ congruent parts.
Both give 42 at $n=7$. Keeping the number of parts fixed at 42 while varying
$n$ is a different question.

## First reductions

* Every regular $n$-gon splits into $n$ congruent triangles by joining its
  center to its vertices. Bisecting each triangle gives $2n$ congruent right
  triangles. Subdividing each triangle with the parallels through the $s$-division
  points on its sides gives $s^2$ congruent triangles, so $ns^2$ and $2ns^2$
  are always attainable. This proves the $n(n-1)$ claim whenever $n-1$ is
  a square or twice a square. It does not settle $6n$.
* Three shades of each of the seven colors in the animation move by translations.
  Reflection supplies a second set of 21. This suggests a construction using
  [translations and polygon symmetries](reduction.md).

## Background

[dtq1997's survey and constructions](https://github.com/dtq1997/polygon-dissection)
give context for the version allowing disconnected polygonal parts, including the
four-part pentagon cited in the original post. The questions above concern the
heptagon example. No claim of priority is intended.
