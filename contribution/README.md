# Contributions to polygon-dissection

## Rotation periods for regular polygons

[Download the four-commit proof patch](prime-polygon-theorems.patch)
or [read the theorem statements](../six/). The patch is prepared for
[Qian Tang’s project](https://github.com/dtq1997/polygon-dissection).
The [atlas](https://github.com/dtq1997/polygon-dissection/blob/7d051b8f42f3624cbc310ce7bf584a1732cc9031/site/data/impossibility.json#L686-L822)
references the coprime-period bound and the first version of the
orientation result.

The patch includes the Lean proofs of the two necessary conditions
for ordinary dissections, a proof guide and geometric notes on the
six-copy heptagon gap. The fourth commit proves the orientation
congruence for unbounded piece counts. At a prime-power period
$p^e$, if the prime $p$ does not divide the number of pieces,
the counts of the two orientations agree modulo $p$.

To replay the commits, start at the root of this repository with Git,
Lean and Lake installed. Use a fresh directory for the clone.

```sh
patch="$PWD/contribution/prime-polygon-theorems.patch"
git clone https://github.com/dtq1997/polygon-dissection.git ../period-review
cd ../period-review
git switch -c review-periods 7f0f42cca576c917f46c061e6981f21f323a70de
git am "$patch"
lake exe cache get
lake build RegularDissection.Periods.Balance
lake env lean -DwarningAsError=true proofs/rotation-periods/Check.lean
```

The check file prints twelve axiom reports and tests three examples.
The patch does not change the definitions or the default build.
The [signed-cover classification](../six/balance.md) and
[exact packing certificates](../six/stripe-examples.md) are available
separately in this repository.

## Earlier gallery contributions

Tang’s repository now includes both the
[42-part heptagon](https://github.com/dtq1997/polygon-dissection/commit/bc5addd927803a31b4b34a512f3e9fd3799f9308)
and the
[gallery checker fix](https://github.com/dtq1997/polygon-dissection/commit/fe1ce7391c9a86f60004c4bafb3e27696c44b395).
The two historical patches below apply independently to
[the earlier gallery revision](https://github.com/dtq1997/polygon-dissection/tree/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/gallery).

### A heptagon in 42 parts

[Download the gallery patch](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/contribution/heptagon-42.patch)
or [inspect the example](../gallery/7-42/). This patch adds one gallery
row, a source note, coordinates, a construction note, vector figures,
PNGs and thumbnails. It leaves the checker and Lean proofs unchanged.

### A separate fix for the gallery command

[Download the checker patch](check-gallery-formats.patch).
On the pinned revision, running `python gallery/check.py` tries to treat
`gallery/36-3/paths.json` as a single prototype with three motions. It
describes a family, so the generic verifier reports an invalid count.
Four files have their own dedicated checkers. This patch dispatches just
those four known paths to the existing scripts and leaves ordinary loop
files on the usual code path.

### Replay the gallery patches on the historical checkout

Run the following commands from the root of **ngon-dissections** with
Python 3.10 or newer. Use a fresh destination for the clone.

```sh
patches="$PWD/contribution"
git clone https://github.com/dtq1997/polygon-dissection.git ../gallery-review
cd ../gallery-review
git switch -c review-42 193b9d2cac3701e69d65fcc83b49800ff2d9cc60
git apply --check "$patches/heptagon-42.patch"
git apply "$patches/heptagon-42.patch"
python gallery/check.py gallery/7-42/bars.json
```

The last command confirms cancellation and detects removal of the last copy.
To test the optional second change in the same checkout, run

```sh
git apply --check "$patches/check-gallery-formats.patch"
git apply "$patches/check-gallery-formats.patch"
python gallery/check.py
```

In the replay here the full run exited successfully with 59 ordinary
coordinate checks and 18 results from the specialized scripts. The two
changes can be reviewed or applied independently.
