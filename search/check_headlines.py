#!/usr/bin/env python3
"""Replay the numerical and combinatorial checks of the six-paper audit."""
import argparse
import hashlib
from itertools import combinations
from pathlib import Path
import re
import subprocess
import sys
import tempfile


DIR = Path(__file__).resolve().parent
PROJECT = DIR.parent
GROUPS = {
    "ds": ("many_factors", "explicit_eight"),
    "q1": ("fixed_marginal", "audit_fixed_tags"),
    "q2": ("three_draw_rows", "three_draw_bounds", "three_draw_precision", "audit_categorical", "uniform_ambiguity", "audit_gaussian",
           "ternary_separation", "binary_separation"),
    "q3": ("agnostic_powers", "audit_games"),
    "graph": ("graph_pairs", "graph_constants", "graph_grid", "graph_unequal",
              "graph_periodic", "graph_projections"),
    "pac": ("pac_two", "audit_pac_two", "pac_blocks", "audit_pac_blocks"),
    "shared": ("headline_audit",),
}


def record(path):
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    print(f"\n{path.relative_to(PROJECT)}  sha256 {digest}", flush=True)


def run(command, stdin=None):
    p = subprocess.run(command, cwd=PROJECT, stdin=stdin, check=True,
                       stdout=subprocess.PIPE, text=True)
    print(p.stdout, end="", flush=True)
    return p.stdout


def explicit_square():
    source = DIR / "verify_eight.cpp"
    data = DIR / "eight.dat"
    record(source)
    record(data)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "verify_eight"
        run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic", source, "-o", exe])
        with data.open("rb") as f:
            out = run([exe, "--all"], f)
    expected = ["".join(c) for c in combinations("0123456", 4)]
    traces = re.findall(r"^([0-6]{4}) +projected \d+ +rounds \d+ +left 0$", out, re.M)
    if sorted(traces) != expected or not out.rstrip().endswith("All tests passed"):
        raise SystemExit("Some four-column projections were not certified")
    archive = (PROJECT / "research" / "eight24.log").read_text()
    if not archive.endswith(out):
        raise SystemExit("The full replay differs from the archived result")
    print("All 35 projections and the original full transcript agree.", flush=True)


def second_three_draw():
    source = DIR / "audit_three_draw.cpp"
    record(source)
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "verify_three"
        run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-pedantic", source, "-o", exe])
        out = run([exe])
    expected = ["two cells and blank <= 8/25", "three cells and blank <= 7/20",
                "square <= 1/3", "five rows <= 187/500", "six rows <= 187/500",
                "seven head cells and unrestricted tail <= 3/8",
                "five rows, refined <= 9331/25000", "six rows, refined <= 9331/25000",
                "missing edge outside box <= 1507/4000"]
    if len(out.splitlines()) != len(expected) or not all(
            line.startswith(title+", ") for title, line in zip(expected, out.splitlines())):
        raise SystemExit("Incomplete second three-draw check")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true", help="omit both C++ checks")
    parser.add_argument("groups", nargs="*", help=f"optional groups from {', '.join(GROUPS)}")
    args = parser.parse_args()
    if not __debug__:
        parser.error("keep assertions enabled")
    groups = args.groups or list(GROUPS)
    if any(group not in GROUPS for group in groups):
        parser.error("unknown group")
    print("Six-paper audit, arithmetic and finite checks")
    print("Each Python file is run with -I -B and assertions enabled.")
    files = 0
    for group in groups:
        print(f"\n[{group}]")
        for stem in GROUPS[group]:
            script = DIR / f"{stem}.py"
            record(script)
            options = ["--stability", "--precision"] if stem == "three_draw_bounds" else []
            run([sys.executable, "-I", "-B", script, *options])
            files += 1
        if group == "ds" and not args.python_only:
            explicit_square()
        if group == "q2" and not args.python_only:
            second_three_draw()
    print(f"\nAll {files} selected Python checks passed.")


if __name__ == "__main__":
    main()
