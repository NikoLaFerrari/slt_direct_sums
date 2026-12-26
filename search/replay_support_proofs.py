"""Regenerate the residual-support formulas and verify the archived DRAT derivations."""
import argparse
import json
from pathlib import Path
from binary_fiber import encode as encode_fiber
from fill_residual import encode as encode_filling
from fill_line_spaces import encode as encode_line_spaces
from replay_proofs import replay
from residual_relaxation import encode as encode_support

BASE = Path(__file__).resolve().parent


def regenerate(row, cnf):
    if row["kind"] == "binary":
        encode_fiber(row["mask"], cnf, row["axes"], row["exceptional_anchor"])
    elif row["kind"] == "support":
        encode_support(row["shape"], cnf, **row.get("options", {}))
    elif row["kind"] == "six marginal":
        from six_marginal import encode as encode_marginal
        encode_marginal(row["shape"], cnf, row["anchor"])
    elif row["kind"] in ("filling", "line spaces"):
        contexts = json.loads((BASE / row["contexts"]).read_text())
        encode = encode_filling if row["kind"] == "filling" else encode_line_spaces
        encode(row["shape"], contexts, cnf)
    else:
        raise ValueError(f"Unknown proof kind {row['kind']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="path to the drat-trim executable")
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--six-inputs", action="store_true", help="replay the four six-residual proofs")
    options.add_argument("--ternary-pair", action="store_true", help="replay all 25 final two-ternary cases")
    options.add_argument("--six-marginal", action="store_true", help="replay the four TTTTBB proofs")
    args = parser.parse_args()
    stem = "six_proofs" if args.six_inputs else "support_proofs"
    if args.ternary_pair:
        stem = "ternary_pair_proofs"
    if args.six_marginal:
        stem = "six_marginal_proofs"
    replay(str(args.checker.resolve()), BASE / (stem + ".tar.xz"), BASE / (stem + ".json"),
           regenerate=regenerate)
