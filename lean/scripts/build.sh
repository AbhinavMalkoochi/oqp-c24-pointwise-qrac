#!/usr/bin/env bash
# Staged Lake build with warnings treated as errors. A stage has at most four
# independent targets, which bounds peak memory. The last command always checks
# the default targets. Explicit targets can be given as arguments.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd "$LEAN_ROOT"

build_group() {
  printf 'lake build --wfail %s\n' "$*"
  LEAN_NUM_THREADS=4 nice -n 10 lake build --wfail "$@"
}

if [ ! -d .lake/packages/mathlib/.lake/build/lib/lean/Mathlib ]; then
  echo 'Fetching the prebuilt Mathlib files'
  lake exe cache get
fi
set_lean_path

if [ "$#" -gt 0 ]; then
  build_group "$@"
  exit 0
fi

fresh=0
for f in Defs.lean Pure.lean Pure/*.lean Wave2.lean Wave2/*.lean Frontier.lean Frontier/*.lean FrontierB/*.lean; do
  obj=".lake/build/lib/lean/${f%.lean}.olean"
  if [ ! -s "$obj" ] || [ "$f" -nt "$obj" ]; then
    fresh=1
    break
  fi
done
if [ "$fresh" = 1 ]; then
  build_group Wave2.Universal Wave2.Collapse Wave2.TwoTight
  build_group Wave2.Witness7 Wave2.Interference
  build_group Wave2
  build_group Frontier.Slope Frontier.Threshold
  build_group Frontier.SharpFilter Frontier.Ratio
  build_group Frontier.Intervals Frontier.Nine Frontier.Five
  build_group Frontier.DirectBit
  build_group Frontier.PureFinite Frontier.UniversalFailure Frontier.MixedSlope
  build_group Frontier.Jordan Frontier.Separation Frontier.BinaryVariance
  build_group Frontier.ScalingFilter Frontier.TwoValues Frontier.OperatorForm Frontier.BalancedVariance
  build_group Frontier.Extrema Frontier.WeightedVariance
  build_group FrontierB.Minimal FrontierB.MemoryJump
  build_group FrontierB.Compressed FrontierB.GoldenRatio FrontierB.Triples
  build_group FrontierB.PhaseDiagram
  build_group FrontierB.ThreeSaved FrontierB.WordLimit
  build_group FrontierB.WordCopyBounds FrontierB.CopyMixed28
  build_group FrontierB.CopyPure103
fi
build_group
