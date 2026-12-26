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
cp -- Listing.lean Graphs.lean Layers.lean Paths.lean Pairs.lean Systems.lean Finite.lean PublicSymbols.lean SitePair.lean AllSites.lean ListRelations.lean DiagonalTables.lean "$work/"
cd -- "$work"
"$bin/lean" -j1 --make DiagonalTables.lean
"$bin/lean" -j1 -t0 --export=proof.out --only-export=ds.diagonal_tables DiagonalTables.lean
"$bin/leanchecker" proof.out ds.diagonal_tables | tee result.txt
grep '^axiom ' result.txt | cut -d ' ' -f 2 | LC_ALL=C sort > axioms.txt
printf '%s\n' classical.choice propext quot.sound | diff -u - axioms.txt
grep -q '^theorem ds\.diagonal_tables ' result.txt
grep -q '^checked .* declarations' result.txt
