#!/usr/bin/env python3
"""Replay the Lean 3 checks described in README.md, with no network access."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
CACHE = PROJECT / "build" / "headline-audit"
LEAN = PROJECT / "research" / "slt-result-20261223-1148-CET" / "lean-3.51.1-linux.tar.gz"
LEAN_SHA = "34c6e65d90f6b9161b2b5acdfb24baf8f3d59ec20d5090ba9688bf8a9b0765aa"
MATHLIB_SHA = "bff93aff8e652abae578de63af358e870c9ec2f45812ce12533e49070cf727a6"
REVISION = "65a1391a0106c9204fe45bc73a039f056558cb83"
# These are the project's existing core-only imports of GraphCut.
CORE = (
    "Listing", "Graphs", "Layers", "Paths", "Pairs", "Systems", "Finite",
    "Dimension", "Count", "Maximal", "Cofinal", "RecordLists",
    "Rank", "GraphWalk", "GraphCut",
)
TARGETS = {
    "q1": ("FixedSample", "ds_audit.sample.finite_fixed_marginal"),
    "q1-discrete": ("AtomicConclusion", "ds_audit.atomic.fixed_marginal"),
    "q2": ("UniformOne", "ds_audit.uniform.one_draw"),
    "q2-sparse": ("SparseTheorem", "ds_audit.sparse.nested_charges"),
    "q2-transfer": ("TransferTheorem", "ds_audit.transfer.tests"),
    "q2-first": ("FirstTheorem", "ds_audit.one.nested"),
    "q3-necessary": ("AgnosticBoundary", "ds_audit.agnostic.one_sample_necessity"),
    "q3": ("AgnosticRisk", "ds_audit.agnostic.one_sample_risk"),
    "q3-square": ("AgnosticProduct", "ds_audit.agnostic.one_sample_square"),
    "q3-games": ("TwoGames", "ds_audit.agnostic.two_draw_intervals"),
    "q3-profile": ("SymbolTheorem", "ds_audit.agnostic.first_two_agree"),
    "q3-mode": ("ModeCeiling", "ds_audit.agnostic.mode.comparison"),
    "q3-sampling": ("VoteTheorem", "ds_audit.agnostic.mode.remove_blanks"),
    "q3-names": ("WitnessTheorem", "ds_audit.agnostic.mode.with_blanks"),
    "q3-curve": ("CurveTheorem", "ds_audit.agnostic.curve.classify"),
    "q3-discrete": ("DiscreteTheorem", "ds_audit.agnostic.curve.discrete_classification"),
    "q3-precision": ("ProfileTheorem", "ds_audit.agnostic.curve.precision"),
    "graph": ("ProjectionTheorem", "ds_audit.graph.projection_bound"),
    "graph-classes": ("GraphTheorem", "ds_audit.graph.classifiers"),
}
ALLOWED = {"classical.choice", "propext", "quot.sound"}


def require(test, message):
    if not test:
        raise SystemExit(message)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def unpack(archive, expected, work):
    require(archive.is_file(), f"Missing {archive}. See lean/audit/README.md.")
    require(digest(archive) == expected, f"Unexpected SHA-256 for {archive}")
    with tarfile.open(archive, "r:gz") as f:
        f.extractall(work, filter="data")


def execute(command, env, work, show=True):
    p = subprocess.run(command, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.stdout and (show or p.returncode):
        print(p.stdout, end="", flush=True)
    require(p.returncode == 0, f"Failed command {command}")
    require("sorry" not in p.stdout.lower(), f"Unexpected placeholder in {command}")
    return p.stdout


def check_export(bin_dir, exported, name, env, work):
    out = execute([bin_dir / "leanchecker", exported, name], env, work)
    axioms = set(re.findall(r"^axiom (\S+) ", out, re.M))
    require(axioms <= ALLOWED, f"Unexpected axioms {axioms-ALLOWED}")
    require(f"theorem {name} :" in out, f"Missing theorem {name}")
    require(re.search(r"^checked [1-9][0-9]* declarations$", out, re.M), "No checker count")
    return out


def replay(options, work):
    if options.bin is None:
        unpack(LEAN, LEAN_SHA, work)
        bin_dir = work / "lean-3.51.1-linux" / "bin"
    else:
        bin_dir = options.bin.resolve(strict=True)
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    lean = bin_dir / "lean"
    require("version 3.51.1," in execute([lean, "--version"], env, work), "Need Lean 3.51.1")
    if options.cached:
        receipts = json.loads((HERE / "receipt.json").read_text())
        files = {f.name: digest(f) for f in HERE.glob("*.lean")}
        files.update({f"../{k}.lean": digest(HERE.parent / f"{k}.lean") for k in CORE})
        require(files == receipts["sources"], "Sources changed. Rebuild without --cached.")
    else:
        unpack(options.mathlib3, MATHLIB_SHA, work)
        library = (bin_dir.parent / "lib" / "lean" / "library").resolve()
        require(library.is_dir(), f"Lean library missing at {library}")
        ml = work / f"mathlib3-{REVISION}" / "src"
        env["LEAN_PATH"] = os.pathsep.join(map(str, (ml, library, work)))
        for f in HERE.glob("*.lean"):
            shutil.copyfile(f, work / f.name)
        (work / "Original").mkdir()
        for key in CORE:
            name = f"{key}.lean"
            shutil.copyfile(HERE.parent / name, work / "Original" / name)
        print(f"Using mathlib3 {REVISION}", flush=True)

    for key in options.targets or TARGETS:
        stem, theorem = TARGETS[key]
        proof = work / f"{stem}.out"
        print(f"\nChecking {theorem}", flush=True)
        if options.cached:
            saved = CACHE / (proof.name + ".gz")
            require(saved.is_file(), f"Missing {saved}. Rebuild without --cached.")
            with gzip.open(saved, "rb") as inp, proof.open("wb") as out:
                shutil.copyfileobj(inp, out)
            require(digest(proof) == receipts["exports"][proof.name], "Wrong export digest")
        else:
            execute([lean, f"-j{options.jobs}", "--make", f"{stem}.lean"], env, work)
            execute([lean, "-j1", "-t0", f"--export={proof}", f"--only-export={theorem}",
                     f"{stem}.lean"], env, work)
        check_export(bin_dir, proof, theorem, env, work)
        print(f"Verified {theorem}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cached", action="store_true", help="check the local saved exports")
    parser.add_argument("--mathlib3", type=Path, default=CACHE / "mathlib3.tar.gz",
                        help="source tarball for the pinned mathlib3 revision")
    parser.add_argument("--bin", type=Path, help="directory with lean and leanchecker")
    parser.add_argument("--jobs", type=int, default=2, choices=(1, 2),
                        help="threads for building dependencies")
    parser.add_argument("targets", nargs="*", metavar="TARGET", help=", ".join(TARGETS) + " (default all)")
    options = parser.parse_args()
    require(all(t in TARGETS for t in options.targets), "Choose from " + ", ".join(TARGETS))
    with tempfile.TemporaryDirectory(prefix="slt-check-") as path:
        replay(options, Path(path))


if __name__ == "__main__":
    main()
