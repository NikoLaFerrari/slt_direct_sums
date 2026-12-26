"""Generate exact finite DS witness problems in DIMACS and verify selected rows."""
import argparse
import itertools as it
import json
import math
import shutil
import tempfile
from collections import Counter, defaultdict
from pathlib import Path


class Formula:
    def __init__(self):
        self.body = tempfile.TemporaryFile(mode="w+t", encoding="ascii")
        self.variables = 0
        self.clauses = 0

    def var(self):
        self.variables += 1
        return self.variables

    def add(self, *lits):
        self.body.write(" ".join(map(str, lits)) + " 0\n")
        self.clauses += 1

    def write(self, path):
        with open(path, "w", encoding="ascii") as output:
            output.write(f"p cnf {self.variables} {self.clauses}\n")
            self.body.seek(0)
            shutil.copyfileobj(self.body, output)
        self.body.close()


def projection(w, axes):
    return tuple(w[i] for i in axes)


def core(rows):
    rows = set(rows)
    while rows:
        n = len(rows)
        for i in range(len(next(iter(rows)))):
            counts = Counter(w[:i] + w[i+1:] for w in rows)
            rows = {w for w in rows if counts[w[:i]+w[i+1:]] > 1}
            if not rows:
                break
        if n == len(rows):
            break
    return rows


def less_than(formula, a, b):
    """Output true only if unsigned little-endian bit vector a is smaller than b."""
    prev = None
    for x, y in zip(a, b):
        out = formula.var()
        # At a higher unequal bit only (0,1) can justify out. On equal bits
        # the previous, less significant comparison must already hold.
        formula.add(-out, -x, y)
        tail = [] if prev is None else [prev]
        formula.add(-out, x, y, *tail)
        formula.add(-out, -x, -y, *tail)
        prev = out
    return prev


def forbid_pseudocube(formula, observed, relaxation):
    arity = len(next(iter(observed)))
    alphabet = [sorted({w[i] for w in observed}) for i in range(arity)]
    if min(map(len, alphabet)) < 2:
        return
    # Binary boxes give short clauses and accelerate the full peeling test.
    for pairs in it.product(*(it.combinations(a, 2) for a in alphabet)):
        box = list(it.product(*pairs))
        if all(w in observed for w in box):
            formula.add(*(-observed[w] for w in box))
    if relaxation:
        return
    atlas = [{} for _ in alphabet]
    for i in range(arity):
        groups = defaultdict(list)
        for w in observed:
            groups[w[:i]+w[i+1:]].append(w)
        atlas[i] = groups
    bits = math.ceil(math.log2(len(observed)))
    ranks = {w: [formula.var() for _ in range(bits)] for w in observed}
    for w, indicator in observed.items():
        choices = [formula.var() for _ in alphabet]
        formula.add(-indicator, *choices)
        for i, blocked in enumerate(choices):
            for v in atlas[i][w[:i]+w[i+1:]]:
                if v != w:
                    lower = less_than(formula, ranks[v], ranks[w])
                    formula.add(-blocked, -observed[v], lower)


def shape(profile, side):
    return tuple(sorted(tuple(sorted(Counter(table[side]).values()))
                        for table in profile if len(set(table[side])) > 1))


def components(spec):
    if spec["mode"] == "joint":
        profile = spec["profile"]
        return [len(a) for a, _ in profile], [[p[side] for p in profile] for side in range(2)]
    sizes = [len(t) for t in spec["shape"]]
    return sizes, [[list(range(n)) for n in sizes]]


def encode(spec, destination, relaxation=False):
    sizes, factors = components(spec)
    form = Formula()
    rows = list(it.product(*(range(s) for s in sizes)))
    variables = {w: form.var() for w in rows}
    for i, size in enumerate(sizes):
        for v in range(size):
            form.add(*(variables[w] for w in rows if w[i] == v))
    for w, chosen in variables.items():
        alts = [[variables[w[:i]+(v,)+w[i+1:]] for v in range(s) if v != w[i]]
                for i, s in enumerate(sizes)]
        if spec["mode"] == "joint":
            for neighbors in alts:
                form.add(-chosen, *neighbors)
        else:
            for i, block in enumerate(spec["shape"]):
                if block[w[i]] == 1:
                    form.add(-chosen, *alts[i])
            # At least 'activity' directions must move at each selected row.
            if spec["activity"] > len(w):
                form.add(-chosen)
            else:
                for axes in it.combinations(range(len(w)), len(w)-spec["activity"]+1):
                    form.add(-chosen, *(v for i in axes for v in alts[i]))
    if spec["mode"] == "marginal":
        # Every trace contains a row whose labels can be moved to the first
        # label of their multiplicity block by label permutations on each axis.
        representatives = []
        for block in spec["shape"]:
            representatives.append([i for i, b in enumerate(block) if block.index(b) == i])
        form.add(*(variables[w] for w in it.product(*representatives)))
    if spec.get("pair_filters"):
        if spec["mode"] != "joint" or spec["rank"] != 3 or len(sizes) != 8:
            raise ValueError("pair filters apply to eight-position rank-(3,3) joint searches")
        from pair_constraints import add_pair_filters
        add_pair_filters(form,rows,variables,spec["profile"])
    for maps in factors:
        for axes in it.combinations(range(len(sizes)), spec["rank"]+1):
            if any(len(set(maps[i])) < 2 for i in axes):
                continue
            observed = {}
            for w in rows:
                t = tuple(maps[i][w[i]] for i in axes)
                if t not in observed:
                    observed[t] = form.var()
                form.add(-variables[w], observed[t])
            # A larger guessed projection only makes peeling harder. No
            # reverse implications are needed for existential equivalence.
            forbid_pseudocube(form, observed, relaxation)
    form.write(destination)
    return len(rows), form.variables, form.clauses


def verify(spec, selected):
    sizes, factors = components(spec)
    selected = set(selected)
    if not selected or any(len(w) != len(sizes) or
                           any(x not in range(n) for x, n in zip(w, sizes)) for w in selected):
        return False
    if any(len({w[i] for w in selected}) != n for i, n in enumerate(sizes)):
        return False
    if spec["mode"] == "joint":
        if core(selected) != selected:
            return False
    else:
        for w in selected:
            active = [any(w[:i]+(x,)+w[i+1:] in selected for x in range(n) if x != w[i])
                      for i, n in enumerate(sizes)]
            if sum(active) < spec["activity"] or any(
                    not a and block[x] == 1 for a, block, x in zip(active, spec["shape"], w)):
                return False
    for maps in factors:
        marginal = {tuple(m[x] for m, x in zip(maps, w)) for w in selected}
        for axes in it.combinations(range(len(sizes)), spec["rank"]+1):
            if core(projection(w, axes) for w in marginal):
                return False
    return True


def model_rows(spec, model_path):
    sizes, _ = components(spec)
    positive = set()
    with open(model_path) as f:
        for line in f:
            if line.startswith("v "):
                positive.update(v for tok in line.split()[1:] if (v := int(tok)) > 0)
    words = it.product(*(range(n) for n in sizes))
    return [w for i, w in enumerate(words, 1) if i in positive]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spec", type=Path, help="JSON with mode, rank, and profile or shape/activity")
    operation = parser.add_mutually_exclusive_group(required=True)
    operation.add_argument("--cnf", type=Path)
    operation.add_argument("--model", type=Path, help="check the v lines of a DIMACS solver output")
    parser.add_argument("--boxes-only", action="store_true", help="necessary condition only")
    args = parser.parse_args()
    spec = json.loads(args.spec.read_text())
    if args.cnf:
        print("rows, variables, clauses:", *encode(spec, args.cnf, args.boxes_only))
    else:
        selected = model_rows(spec, args.model)
        valid = verify(spec, selected)
        print(f"verified={valid} rows={len(selected)}")
        raise SystemExit(0 if valid else 1)
