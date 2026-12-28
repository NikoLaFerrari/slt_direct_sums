#!/usr/bin/env bash
# Compile from sources in a temporary directory, then replay the proof.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
if [[ $# -ge 1 ]]; then
    bin=$(cd -- "$1" && pwd)
else
    bin=$(dirname -- "$(command -v lean)")
fi
"$bin/lean" --version | grep 'version 3.51.1,'
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd -- "$here"
cp -- Listing.lean Layers.lean Graphs.lean Paths.lean Pairs.lean Systems.lean Lift.lean Twins.lean AddGraph.lean Finite.lean Existence.lean Dimension.lean Slots.lean Marginal.lean Moves.lean Square.lean BinarySpan.lean Count.lean Cylinders.lean Lines.lean Upper.lean SharpSquare.lean Adjoin.lean Maximum.lean Anchors.lean SmallProducts.lean Spectrum.lean Tensor.lean Cards.lean Boards.lean Survey.lean BoardBound.lean Allocation.lean CardMoves.lean HandMoves.lean Responses.lean Positions.lean Joint.lean Top.lean Dependent.lean Bottom.lean CountsMany.lean SplitTotal.lean Separate.lean AddMany.lean Many.lean Enumeration.lean Imitates.lean Unions.lean Matrices.lean Universal.lean PowerPrefix.lean Partial.lean AllProducts.lean PartialEdges.lean "$work/"
cd -- "$work"
"$bin/lean" -j1 --make PartialEdges.lean
"$bin/lean" -j1 -t0 --export=proof.out --only-export=ds.partial_family.edges PartialEdges.lean
"$bin/leanchecker" proof.out ds.partial_family.edges | tee result.txt
grep '^axiom ' result.txt | cut -d ' ' -f 2 | LC_ALL=C sort > axioms.txt
printf '%s\n' classical.choice propext quot.sound | diff -u - axioms.txt
grep -q '^theorem ds\.partial_family\.edges ' result.txt
grep -q '^checked .* declarations' result.txt
