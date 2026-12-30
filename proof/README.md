# What is verified

The geometry notes, the exact checks on individual drawings, and the Lean
proofs answer different questions.

| Question | Evidence |
| --- | --- |
| Which counts follow from the general theorem? | [Counts.lean](Counts.lean) specializes two results by Qian Tang. |
| How do the rhombi fit? | [Geometric construction](../construction.md) and [triangle lemma](triangle.md). |
| Why does the compact three-translate rule work? | [Return intervals](triples.md) and [Triples.lean](Triples.lean) for the digit arithmetic. |
| Do the individual coordinate files tile their polygons? | [Exact boundary, orientation and simplicity checks](coordinates.md) in Python. |
| Are these the shapes that move in the films? | [Motion tests](../tests/test_motion.py) compare the placed vertices with the coordinate files and check every sampled pose. |

## General counts

Use Lean 4.37.1 and this pinned revision of
[polygon-dissection](https://github.com/dtq1997/polygon-dissection/tree/193b9d2cac3701e69d65fcc83b49800ff2d9cc60).
From the root of this repository with Lean and Lake installed, run

```sh
notes="$PWD/proof"
git clone https://github.com/dtq1997/polygon-dissection.git ../polygon-dissection
cd ../polygon-dissection
git checkout --detach 193b9d2cac3701e69d65fcc83b49800ff2d9cc60
lake exe cache get
lake build RegularPolygon.Similarity RegularDissection.DividesFourSides RegularDissection.SidesDivideTwice
lake env lean "$notes/Counts.lean"
```

The cache command downloads precompiled mathlib dependencies. The build
uses the three modules needed by these proofs. They supply the same
definition and two results exposed in
[RegularPolygon.Positive](https://github.com/dtq1997/polygon-dissection/blob/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/RegularPolygon/Positive.lean#L14-L23).
The last command checks six statements.

* For any $m\ge 1$ and $n\ge 3$, $mn$ parts are possible.
* Taking $m=6$ or $m=n-1$ gives $6n$ or $n(n-1)$ parts.
* In particular the regular heptagon admits 42 parts.
* Exactly 42 parts are possible whenever $n\mid84$ or $21\mid n$.

The last two conditions are sufficient. The theorem uses the upstream
definition of a finite polygonal prototype with congruent copies, disjoint
interiors, exact coverage and reflections allowed.

## The repeating word

[Triples.lean](Triples.lean) uses only Lean’s standard library. From
the root of this repository run

```sh
lean proof/Triples.lean
```

The theorem `Ngon.Triples.all_words` quantifies over every positive return
length parameter $h$. It proves the length, the common initial digits,
the bound on every digit, the stricter bound on the last high position,
and the one-step and two-step gap inequalities. It includes the join
to the next word. The induction adds one six-digit block at a time.

The argument turning fractional rotations into these words and the
geometric tiling argument are in the accompanying notes. These steps are
outside the scope of the Lean digit theorem. No formal proof here relies
on the rendered pictures.

## Verification result

Lean 4.37.1 accepted all six count statements and the digit theorem.
For each of those seven declarations, `#print axioms` reported exactly
`propext`, `Classical.choice` and `Quot.sound`. None depends on `sorryAx`.
