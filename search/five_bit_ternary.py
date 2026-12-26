"""Five bits with two ternary tags and one arbitrary tag.

All tests are necessary conditions. No designated private labels or
mandatory tag moves are assumed. Run with the masks of five_bit_planes
and the path to drat-trim. See the accompanying note for the case split.
"""
import argparse
from functools import lru_cache, partial
from itertools import combinations_with_replacement, permutations, product
import json
from pathlib import Path

from five_bit_search import BITS, GROUPS, encode, lex_max, shattered_pairs, words
from rank_budget import bound
from replay_proofs import replay

BASE = Path(__file__).resolve().parent
SURVIVORS = {
    1: (2079295, 28036527),
    2: (996159, 996223, 997247, 1012607, 2045759, 2046783, 2061183, 2076351,
        2079423, 18838399, 18852799, 20949935, 26196923, 28036591, 28037039,
        28037071),
    3: (16381, 16383, 1013631, 2047807, 2062207, 2079679, 4153151, 18856895,
        19887999, 20949949, 20949951, 20950959, 28036603, 28036607, 28037103,
        28048811, 28049291, 28049323),
}
COST = {m: t for t, masks in SURVIVORS.items() for m in masks}
LIGHT = (996159, 996223, 16383, 1013631)
DISTINGUISHED = (996159, 16383, 1013631)


@lru_cache(None)
def cube_maps():
    result = []
    for p in permutations(BITS):
        perm = [sum(1 << p[i] for i in BITS if w >> i & 1) for w in range(32)]
        for offset in range(32):
            result.append(tuple(w ^ offset for w in perm))
    return result


def image(mask, f):
    return sum(1 << f[w] for w in words(mask))


@lru_cache(None)
def stabilizer(mask):
    return [f for f in cube_maps() if image(mask, f) == mask]


def center_representatives(mask):
    # Apply the linear part of each affine cube isometry to unit vectors.
    return sorted({min((f[1 << i] ^ f[0]).bit_length() - 1
                       for f in stabilizer(mask)) for i in BITS})


def valid(mask):
    return all(len({w & (31 ^ (1 << j)) for w in words(mask)}) < 16 for j in BITS)


@lru_cache(None)
def candidates(x, m):
    images = {image(m, f) for f in cube_maps()}
    return sorted(y for y in images if valid(x | y))


@lru_cache(None)
def representatives(x, m):
    return sorted({min(image(y, f) for f in stabilizer(x)) for y in candidates(x, m)})


def initial_tasks(planes):
    cases = [tuple(map(int, row.split())) for row in planes.read_text().splitlines()]
    assert len(cases) == len({m for t, m in cases}) == 777
    assert {(t, m) for m, t in COST.items()} <= set(cases)
    for t, m in cases:
        if m not in COST:
            yield dict(test="local", mask=m)
    for m, t in COST.items():
        if m not in LIGHT:
            yield dict(test="weight", mask=m)
        if m in LIGHT and t == 2:
            for j in range(4):
                assert GROUPS[2][j] == (0, j+1)
                yield dict(test="center", mask=m, other=j+1)
        if t <= 2:
            for i in center_representatives(m):
                yield dict(test="blocked", mask=m, center=i)
        if t == 1:
            for q in (3, 4):
                yield dict(test="extend", mask=m, q=q)
        if t == 2 and m != 996159:
            yield dict(test="extend", mask=m, q=3)


def initial_formula(row, cnf):
    m, test = row["mask"], row["test"]
    if test == "extend":
        return encode(row["q"], m, cnf, "AA", peel=False, quota=COST[m])
    caps = []
    if test == "weight":
        caps = [(shattered_pairs(m), 30)]
    elif test == "center":
        caps = [([(0, row["other"])], 3)]
    elif test == "blocked":
        caps = [([pair], 2) for pair in GROUPS[2] if row["center"] in pair]
    elif test != "local":
        raise ValueError(test)
    return encode(0, m, cnf, "AA", constraints=caps)

def merged_tasks():
    for y, z in combinations_with_replacement(DISTINGUISHED, 2):
        yield dict(test="merged", x=996159, y=y, z=z)


def restrict_axes(form, rows, union, shattered, masks):
    """Select one distinguished value on each of the three ternary tags."""
    x, y, z = masks
    labels = list(product(range(3), repeat=3))
    options = ([x], representatives(x, y), candidates(x, z))
    keys = []
    for j, choices in enumerate(options):
        cells = union((j,), (0,))
        selectors = []
        for mask in choices:
            sel = form.var()
            selectors.append(sel)
            for w, v in cells.items():
                form.add(-sel, v if mask >> w & 1 else -v)
        form.add(*selectors)
        keys.append(selectors)
        # Each remaining value costs at least three, and ten triples
        # are available altogether.
        for value in (1, 2):
            ts = [shattered((j,), (value,), p) for p in GROUPS[3]]
            bound(form, [-v for v in ts], 7)
            bound(form, ts, 5 if masks[j] == 996159 else 4)
        if masks[j] == 996159:
            # At the distinguished label every pair through the center
            # occurs in at least four cells. At each other label it
            # occurs in at most two, by the two-value comparison.
            for pair in GROUPS[2]:
                guards = []
                for value in range(3):
                    g = [shattered((0, 1, 2), h, pair) for h in labels if h[j] == value]
                    trigger = form.var()
                    if value == 0:
                        bound(form, [-v for v in g] + [trigger]*4, 9)
                    else:
                        bound(form, g + [trigger]*7, 9)
                    guards.append(trigger)
                for m, sel in zip(choices, selectors):
                    centers = [i for i in BITS if all(m >> (w ^ (1 << i)) & 1 for w in words(m))]
                    assert len(centers) == 1
                    if centers[0] in pair:
                        for guard in guards:
                            form.add(-sel, guard)

        def swap(h):
            return h[:j] + (3-h[j] if h[j] else 0,) + h[j+1:]

        lex_max(form, ((rows[h, w], rows[swap(h), w]) for w in range(32) for h in labels), 80)
    for a, va in zip(options[1], keys[1]):
        for b, vb in zip(options[2], keys[2]):
            if not valid(x | a | b):
                form.add(-va, -vb)


def merged_formula(row, cnf):
    masks = row["x"], row["y"], row["z"]
    return encode(3, masks[0], cnf, "AA", symmetry=False, peel=False,
                  extra=partial(restrict_axes, masks=masks))


def regenerate(row, cnf):
    if row["test"] == "merged":
        return merged_formula(row, cnf)
    return initial_formula(row, cnf)


def all_tasks(planes):
    yield from initial_tasks(planes)
    yield from merged_tasks()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("planes", type=Path, help="output of five_bit_planes")
    parser.add_argument("checker", type=Path, help="drat-trim executable")
    args = parser.parse_args()
    manifest = BASE / "five_bit_ternary_proofs.json"
    records = json.loads(manifest.read_text())
    expected = list(all_tasks(args.planes))
    if len({r["proof"] for r in records}) != len(expected) or len(records) != len(expected):
        raise RuntimeError("wrong number of proofs")
    for record, test in zip(records, expected):
        if any(record.get(k) != v for k, v in test.items()):
            raise RuntimeError(f"case mismatch for {test}")
    replay(str(args.checker.resolve()), BASE / "five_bit_ternary_proofs.tar.xz",
           manifest, regenerate=regenerate)
