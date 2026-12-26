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
cp -- SpareTriangle.lean "$work/"
cd -- "$work"
"$bin/lean" -j1 --make SpareTriangle.lean
"$bin/lean" -j1 -t0 --export=proof.out --only-export=ds.spare_triangle SpareTriangle.lean
"$bin/leanchecker" proof.out ds.spare_triangle | tee result.txt
if grep -q '^axiom ' result.txt; then
    echo 'Unexpected axiom in the spare triangle export.' >&2
    exit 1
fi
grep -q '^theorem ds\.spare_triangle ' result.txt
grep -q '^checked .* declarations' result.txt
