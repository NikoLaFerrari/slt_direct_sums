#!/usr/bin/env python3
"""Replay the 23 December checks on x86-64 Linux. No internet is used.

Run with Python 3. By default verify the manifest and the two newest checks.
Use --full to additionally replay the eight Lean checks and seven earlier
Python programs sequentially. Results print to the terminal. The archive is
read-only and Lean is unpacked in temporary storage for this run.
"""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also replay Lean and the earlier checks")
    parser.add_argument("--directory", type=Path,
                        help="use a standalone 23 December snapshot with its original manifest")
    args = parser.parse_args()
    if args.directory is None:
        base = Path(__file__).resolve().parents[1]
        checksums = "research/replay.sha256"
        archive = "lean/lean-3.51.1-linux.tar.gz"
    else:
        base = args.directory.resolve(strict=True)
        checksums = "manifest.sha256"
        archive = "lean-3.51.1-linux.tar.gz"
    env = dict(os.environ, LC_ALL="C.UTF-8", OMP_NUM_THREADS="1", OMP_THREAD_LIMIT="1",
               OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1")
    if hasattr(os, "nice"):
        os.nice(15)
    if hasattr(os, "sched_getaffinity"):
        allowed = os.sched_getaffinity(0)
        if allowed:
            os.sched_setaffinity(0, {max(allowed)})

    def run(*command):
        print("+", *command, flush=True)
        subprocess.run(command, cwd=base, env=env, check=True)

    def manifest():
        run("sha256sum", "--quiet", "--check", checksums)

    def check_python(name):
        run(sys.executable, "-B", "search/" + name + ".py")

    manifest()
    for name in ("rectangular_compression", "four_color_pairs"):
        check_python(name)
    if args.full:
        with tempfile.TemporaryDirectory(prefix="slt-replay-") as work:
            run("tar", "-xzf", archive, "-C", work)
            lean = str(Path(work) / "lean-3.51.1-linux" / "bin")
            for name in ("check_diagonals", "check_profile", "check_compression",
                         "check_hidden", "check_all_products", "check_rank", "check_many", "check"):
                run("bash", "lean/" + name + ".sh", lean)
        for name in ("erasure_widths", "all_widths", "width_three", "compression_powers",
                     "joint_widths", "list_prediction", "gated_pairs"):
            check_python(name)
    manifest()
    print("Selected offline checks passed.")


if __name__ == "__main__":
    main()
