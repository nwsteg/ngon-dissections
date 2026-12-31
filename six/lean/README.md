# Checking the Lean proofs

## The exact lower bound

[Obstruction](Obstruction.lean) proves `Ngon.Six.Views.lower_bound` from
`RegularDissection.Dissects` for $n\ge5$ and at least three copies.
[Normalize](Normalize.lean) defines `Period f q`. For every ordered
pair of placements, if the second is a translation plus $a$ times
the first in complex coordinates, then $a^q=1$. The coprime-period bound requires $q>0$ relatively prime to the number of sides. The theorem
gives both lower bounds, with and without an odd factor. The special
cases include `heptagon`, `tetradecagon` and `six_seven`.

| Step | Formal proof |
|---|---|
| Choose one image as prototype. Write the relative motions as rotations and translations with an optional final reflection. | [Normalize](Normalize.lean), [RootDeck](RootDeck.lean) |
| Add the boundary counts and express them in each orientation. | [Tiling](Tiling.lean), [Place](Place.lean) |
| Clear each chord factor separately. Prove the integer matrix is singular and construct a left null vector. | [Chords](Chords.lean), [ViewMatrix](ViewMatrix.lean) |
| Rotate and reflect the equations. Give the resulting opposite row weights to the common-kernel rank lemma. | [DihedralViews](DihedralViews.lean), [ReadMass](ReadMass.lean), [ForceRank](ForceRank.lean) |
| Project away translations and test one remaining endpoint at a time. | [Remainder](Remainder.lean) |
| Compare dimension with the field degree of a primitive root. | [OddCycle](OddCycle.lean), [CoprimeFields](CoprimeFields.lean) |

This uses the endpoint and coordinate results from the upstream
`RegThree` library, in particular `tip_frame`, `cancels_skew`,
`minor_factor` and `Polygonal.transfer`. For a prime number of sides, see the corollary **prime_period**.

## The common-kernel rank lemma

[RankSpace](RankSpace.lean) proves `Ngon.Six.Kernel.rank_bound` for
an arbitrary finite number of terms. For six the conclusion is a
translation span of dimension at most five. The hypotheses are a
finite group of rotations in a countable conjugation-stable subfield
of the complex numbers, signs in $\{1,-1\}$, one zero translation,
and a common nonzero array of masses annihilating both signed
operators. [Kernel](Kernel.lean) defines `Rot` and `Kills`.
The latter tests each column against every complex-valued function
of position. After clearing denominators, take the union of the
finite supports of the rows and fill missing entries with zeros.
This gives exactly the finite array used here. One can recover each
coefficient of a column by testing with a point indicator.

[Diagonal](Diagonal.lean) proves the simultaneous quadratic and cubic
claim of the [rank argument](../rank.md) over any field of
characteristic zero. If all diagonal coefficients are nonzero, a
linear subspace on which the quadratic vanishes has at most half
the dimension. In case of equality, vanishing of the cubic with
the same coefficients makes the space closed under coordinatewise
multiplication. Every coordinate then has a unique distinct mate
equal on the whole subspace. Their coefficients are opposite and
the indicator of the pair belongs to the subspace.

[Along](Along.lean), [Cubic](Cubic.lean), [MomentCut](MomentCut.lean)
and [PairData](PairData.lean) extract pairing constraints from
polynomial identities on lines. [FiniteMass](FiniteMass.lean),
[Kernel](Kernel.lean), [Probe](Probe.lean) and [Extract](Extract.lean)
give these identities via the first nonvanishing moment.
[FreePairs](FreePairs.lean) makes a single opposite pair available
for a second test. [Weighted](Weighted.lean), [Amplify](Amplify.lean)
and [Largest](Largest.lean) use an exponential weight to rule out
the resulting equation at a row of maximal absolute value.
[RankSpace](RankSpace.lean) supplies the two independent coordinates
from a change of origin and concludes the proof.

## Reproducing the checks

With Lean and Lake installed, use the revision of
[Qian Tang's project](https://github.com/dtq1997/polygon-dissection/tree/7f0f42cca576c917f46c061e6981f21f323a70de)
pinned below. From this repository's root run

```sh
git clone https://github.com/dtq1997/polygon-dissection.git ../polygon-dissection
git -C ../polygon-dissection checkout --detach 7f0f42cca576c917f46c061e6981f21f323a70de
(cd ../polygon-dissection && lake exe cache get)
six/check-lean.sh ../polygon-dissection
```

For the ordinary dissection results alone, replace the last command by

~~~sh
six/check-lean.sh ../polygon-dissection --periods
~~~

This runs [CheckPeriods](CheckPeriods.lean). The 27 local modules for
the totient bound are identical to those in [the version cited in the
atlas](https://github.com/nwsteg/ngon-dissections/tree/ee80114ecc8556485b189039de9c019ba297bdc3/six/lean).
Five more prove the orientation restriction. There is also an example
specializing the latter to six pieces of a heptagon at period 49.

The script builds the imports, writes intermediates to a fresh temporary
directory, treats Lean warnings as errors and prints the axioms of the
main results with [Check](Check.lean). The expected axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## Signed covers and the heptagon

[WeightedLower](WeightedLower.lean) extends the necessary condition
to signed patterns. [Optimal](Optimal.lean) proves the six-copy
criterion for every positive common period, using the construction
in [CentredFill](CentredFill.lean). [SignedOrders](SignedOrders.lean)
handles a prescribed least period in a sufficient range.

[Separation](Separation.lean) proves the two signed existence
statements and the impossibility with nonnegative weights in one
theorem quantified over the same six motions. The chain of three
points is analysed in [CountChain](CountChain.lean).

## Quantitative bounds

[PackGap](PackGap.lean) measures the obstruction at a fixed positive
height. [Grouping](Grouping.lean) groups 42 images of a stripe set into
six copies of one prototype. [Approach](Approach.lean) makes the deficit
arbitrarily small. [BadOrbit](BadOrbit.lean) uses a divisibility mismatch
when the centre moves back to zero. [Sharp](Sharp.lean) combines the
lower and upper bounds for a budget of convex patches.

## Many copies

[PhaseApprox](PhaseApprox.lean) gives simultaneous phase approximation
using finite trigonometric sums. [ManyPack](ManyPack.lean) turns a choice
of phases into disjoint placements. [ManyApprox](ManyApprox.lean) gives
the quantitative coverage for a symmetric convex host, and
[PrimePacking](PrimePacking.lean) specializes to pairs of regular polygons.

## Signed counts for every even count below a prime

[Blocks](Blocks.lean) compares rows of arbitrary length.
[BandTransport](BandTransport.lean) moves two patches inward in
parallel. [GridBuilt](GridBuilt.lean) counts the cells of the
triangular grid, and [GridSector](GridSector.lean) applies it in
every sector. [BandFill](BandFill.lean) uses the same placements
as the ordinary construction. [PrimeSigned](PrimeSigned.lean)
proves **Bands.simultaneous** and **Bands.prime_periods**.
The first assertion allows different prototypes under the same
motions. The second quantifies over all admissible motions.

## Orientation balance and the signed classification

[ViewHits](ViewHits.lean) counts the matching views, including when
the period shares factors with the number of sides. [ModViews](ModViews.lean)
reduces the endpoint operator modulo a prime.
[InvariantViews](InvariantViews.lean) finds a rotation-invariant null vector,
and [CountViews](CountViews.lean) compares the two orientation counts.
[Balance](Balance.lean) and [SignedBalance](SignedBalance.lean) apply
the argument to ordinary and signed covers respectively.
For the general congruence see `orientations_mod`. Its consequences
include `orientations_even` for even counts below twice the prime,
`dyadic_even` for a power-of-two grid, and `direct_dvd` when
all relative placements preserve orientation.
[CheckPeriods](CheckPeriods.lean) tests six and twelve pieces at
period 49 and rules out 2,027 pieces on a dyadic grid for an octagon.
The [classification](Powers.lean) for fewer pieces than the prime
follows by combining the congruence with the construction above.
