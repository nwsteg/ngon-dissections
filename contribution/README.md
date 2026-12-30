# Two proposed contributions to polygon-dissection

[Qian Tang’s project](https://github.com/dtq1997/polygon-dissection) already
proves the general theorem. The gallery at
[`193b9d2`](https://github.com/dtq1997/polygon-dissection/tree/193b9d2cac3701e69d65fcc83b49800ff2d9cc60/gallery)
has several heptagons, but no 42-part entry. These two independent patches
apply to that revision. Neither has been submitted upstream.

## A heptagon in 42 parts

[Download the gallery patch](https://raw.githubusercontent.com/nwsteg/ngon-dissections/main/contribution/heptagon-42.patch)
or [inspect the example](../gallery/7-42/). This patch adds one gallery
row, a source note, coordinates, a construction note, vector figures,
PNGs and thumbnails. It leaves the checker and Lean proofs unchanged.

## A separate fix for the gallery command

[Download the checker patch](check-gallery-formats.patch).
On the pinned revision, running `python gallery/check.py` tries to treat
`gallery/36-3/paths.json` as a single prototype with three motions. It
describes a family, so the generic verifier reports an invalid count.
Four files have their own dedicated checkers. This patch dispatches just
those four known paths to the existing scripts and leaves ordinary loop
files on the usual code path.

## Replay on a clean checkout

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
