#!/usr/bin/env bash
# Run from any directory with Tang's polygon-dissection checkout as argument.
set -euo pipefail
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
  echo "Usage: $0 /path/to/polygon-dissection [--periods]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")/lean" && pwd)
cd "$1"
if [ "$(git rev-parse HEAD)" != 7f0f42cca576c917f46c061e6981f21f323a70de ]; then
  echo "Warning: the dependency revision differs from the one tested." >&2
fi
case "${2:-}" in
  --periods)
    targets=(Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra \
    Mathlib.RingTheory.Polynomial.Cyclotomic.Roots Mathlib.RingTheory.RootsOfUnity.Complex \
    RegThree.Endpoint Mathlib.LinearAlgebra.Determinant Mathlib.LinearAlgebra.Dual.Basis \
    Mathlib.Analysis.Complex.Basic Mathlib.Algebra.Polynomial.Roots \
    Mathlib.LinearAlgebra.BilinearForm.Orthogonal Mathlib.Tactic.Ring \
    Mathlib.Tactic.LinearCombination Mathlib.LinearAlgebra.BilinearForm.Properties \
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith RegThree.Exterior RegThree.Transfer \
    RegularDissection.Basic RegThree.Mass Mathlib.Analysis.SpecialFunctions.Exp \
    Mathlib.Analysis.Real.Cardinality Mathlib.Algebra.Field.ZMod \
    Mathlib.Algebra.CharP.Lemmas Mathlib.Algebra.CharP.Algebra)
    modules=(CoprimeFields ViewMatrix Along Diagonal Cubic MomentCut PairData FiniteMass Kernel \
    DihedralViews RootDeck Tiling Place Normalize ReadMass Probe Extract FreePairs \
    Weighted Amplify Largest RankSpace ForceRank Remainder OddCycle Chords Obstruction \
    ModViews InvariantViews CountViews ViewHits Balance)
    audit=CheckPeriods
    ;;
  "")
    targets=(Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra \
    Mathlib.RingTheory.Polynomial.Cyclotomic.Roots Mathlib.RingTheory.RootsOfUnity.Complex \
    RegThree.Endpoint Mathlib.LinearAlgebra.Determinant Mathlib.LinearAlgebra.Dual.Basis \
    Mathlib.Analysis.Complex.Basic Mathlib.Algebra.Polynomial.Roots \
    Mathlib.LinearAlgebra.BilinearForm.Orthogonal Mathlib.Tactic.Ring \
    Mathlib.Tactic.LinearCombination Mathlib.LinearAlgebra.BilinearForm.Properties \
    Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith RegThree.Exterior RegThree.Transfer \
    RegularDissection.Basic RegThree.Mass Mathlib.Analysis.SpecialFunctions.Exp \
    Mathlib.Analysis.Real.Cardinality Mathlib.Analysis.Convex.Topology \
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.Real.Pi.Bounds \
    OddFour.Rules RegularDissection.WedgeOrbit RegularDissection.WedgeDepth \
    Mathlib.Analysis.Convex.Measure Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace \
    Mathlib.MeasureTheory.Measure.Lebesgue.Complex \
    Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar \
    Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls \
    Mathlib.MeasureTheory.Measure.Real Mathlib.Analysis.Normed.Affine.MazurUlam \
    Mathlib.Algebra.Field.ZMod Mathlib.Algebra.CharP.Lemmas Mathlib.Algebra.CharP.Algebra)
    modules=(CoprimeFields ViewMatrix Along Diagonal Cubic MomentCut PairData FiniteMass Kernel \
    DihedralViews RootDeck Tiling Place Normalize ReadMass Probe Extract FreePairs \
    Weighted Amplify Largest RankSpace ForceRank Remainder OddCycle Chords Obstruction \
    TurnSide Clearance Inward Road Shifts SlantedGrid ShortSteps GridRoute Hub Routes \
    Patch AlongRoad CoverPatches Inradius TurnOrder Transfer ThreeCopies TriangleCut \
    LegalTriangle ScaleChoice Sector HalfSum Prototype Walls SignedSix Explicit \
    ProbeValues LinearRegions ResidualCuts WeightedViews WeightedLower SixMotions \
    SignedOrders SmallCentre OrbitRoom MiddlePaths Generated RadialDrop QuadrantTurn \
    InwardBlocks SignCuts Descent CentredFill Optimal SevenRoots SeventhTurn OutsideChain \
    InnerChain CountChain SevenFamily NegativeMass Separation AreaBasics StripArea Pack \
    PackGap BoundaryArea HalfWedge WedgeRoom StripeCuts Advance StripeShift FortyTwo \
    Grouping GroupedPack Trim Ordinary Patches Scales Approach CentredCount Sweep \
    MotionCost Drift BadOrbit Sharp FiniteMean WaveSum ConstWave WaveBound PhaseApprox \
    FreePowers StripeLabels StripeTiming StripeSelection Buckets Wheel PacketMap TileGroup \
    SectorChoice ChooseOffset PacketProof Host ShrinkHost ManyPack ManyPeriod ManyApprox \
    PrimePacking GridSlice Blocks BandDisk BandSlope BandDrop BandRows BandTransport \
    GridBuilt GridSector BandPrototype BandFill PrimeSigned ModViews InvariantViews \
    CountViews ViewHits Balance SignedBalance Powers)
    audit=Check
    ;;
  *)
    echo "Unknown option: $2" >&2
    exit 2
    ;;
esac
lake build "${targets[@]}"
obj=$(mktemp -d)
trap 'rm -rf "$obj"' EXIT
lake env bash -euo pipefail -c '
  export LEAN_PATH="$2:$LEAN_PATH"
  cd "$1"
  obj_path=$2
  audit=$3
  shift 3
  lean --version
  for mod in "$@" "$audit"; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$obj_path/$mod.olean" "$mod.lean" | tee "$obj_path/$mod.log"
  done
  log="$obj_path/$audit.log"
  expected=$(grep -c "^#print axioms " "$audit.lean")
  checked=$(grep -c "depends on axioms:" "$log" || true)
  if [ "$checked" -ne "$expected" ]; then
    echo "Expected $expected axiom reports in $audit.lean, got $checked" >&2
    exit 1
  fi
  if grep -E "sorryAx|depends on axioms" "$log" | grep -vF "depends on axioms: [propext, Classical.choice, Quot.sound]"; then
    echo "Unexpected axioms in $audit.lean" >&2
    exit 1
  fi
' run "$here" "$obj" "$audit" "${modules[@]}"
