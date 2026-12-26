"""Enumerate original profiles and their reductions by erasing redundant labels.

The table at a position stores one tuple of component labels per factor,
in a common order of the joint symbols.  Count multisets up to swapping
both factors simultaneously.  The historical search batches remain intact.
"""
import argparse
import json
import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_profiles import local_tables, canonical_labels

TABLES = tuple(local_tables(3) + local_tables(4))


def transpose(pair):
    a, b = pair
    return min((canonical_labels(b[i] for i in order),
                canonical_labels(a[i] for i in order))
               for order in permutations(range(len(a))))


def letter(labels):
    return {(3,): "C", (4,): "C", (1, 1, 1): "P", (1, 1, 1, 1): "Q",
            (2, 2): "B", (1, 1, 2): "T"}[tuple(sorted(Counter(labels).values()))]


SWAP = tuple(TABLES.index(transpose(t)) for t in TABLES)
assert all(SWAP[SWAP[i]] == i for i in range(len(TABLES)))
KINDS = tuple((letter(a), letter(b)) for a, b in TABLES)


def choices(table):
    a, b = table
    q = len(a)
    out = []
    if len(set(a)) == q:
        out.append(TABLES.index((tuple(range(q)), (0,)*q)))
    if len(set(b)) == q:
        out.append(TABLES.index(((0,)*q, tuple(range(q)))))
    return tuple(out) or (TABLES.index(table),)


OPTIONS = tuple(choices(t) for t in TABLES)
REDUCED = tuple(i for i, options in enumerate(OPTIONS) if options == (i,))


def canonical(indices):
    return min(tuple(sorted(indices)), tuple(sorted(SWAP[i] for i in indices)))


def profiles(indices):
    for p in combinations_with_replacement(indices, 8):
        if p <= tuple(sorted(SWAP[i] for i in p)):
            yield p


def shape(p, side):
    return "".join(sorted((KINDS[i][side] for i in p), key="PQTBC".index))


@lru_cache(None)
def passes_side(s, two_ternary, small_marginal, four_bits=False, five_bits=False, three_tags=False, mixed_two=False, mixed_three=False):
    if s.count("C") > 2 or s.count("P") + s.count("Q") > 2:
        return False
    n = 8 - s.count("B") - s.count("C")
    if n < 3 or (n == 3 and s.count("B") == 3):
        return False
    if four_bits and n == 3 and s.count("B") == 4:
        return False
    if five_bits and n == 3 and s.count("Q") < 2:
        return False
    if three_tags and n == 3:
        return False
    if mixed_two and n == 4 and s.count("B") == 2 and ("T" in s or "P" in s):
        return False
    if mixed_three and n == 4 and s.count("B") == 3 and s.count("Q") <= 2:
        return False
    if s.startswith("PP"):
        # The earlier theorems already exclude all such marginals
        # with constants or fewer than two T coordinates.
        if two_ternary or "C" in s or s.count("T") < 2:
            return False
    if small_marginal and s.count("C") == 2 and "Q" not in s and s.count("B") == 2:
        return False
    return True


def disjoint_pair(table):
    a, b = table
    return (letter(a) == letter(b) == "T"
            and all(a.count(x) == 1 or b.count(y) == 1 for x, y in zip(a, b)))


def count_by_size(group):
    return Counter(sum(len(TABLES[i][0]) == 4 for i in p) for p in group)


def verify(two_ternary, small_marginal, four_bits=False, five_bits=False, three_tags=False, mixed_two=False, disjoint=False, one_square=False, mixed_three=False):
    remaining = set()
    for p in profiles(REDUCED):
        if disjoint and all(disjoint_pair(TABLES[i]) for i in p):
            continue
        if one_square and sum(disjoint_pair(TABLES[i]) for i in p) == 7 and any(KINDS[i] == ("B", "B") for i in p):
            continue
        if all(passes_side(shape(p, side), two_ternary, small_marginal, four_bits, five_bits, three_tags, mixed_two, mixed_three) for side in (0, 1)):
            remaining.add(p)
    # Every choice at a doubly injective position preserves a witness.
    # An original profile is impossible if any one of its images is excluded.
    survivors = []
    images = set()
    for p in profiles(range(len(TABLES))):
        if any(sum(KINDS[i][side] in "PQ" for i in p) > 2 for side in (0, 1)):
            continue
        targets = {canonical(t) for t in product(*(OPTIONS[i] for i in p))}
        if targets <= remaining:
            survivors.append(p)
            images.update(targets)
    assert remaining == images
    return sorted(survivors), sorted(remaining)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write the final reduced profiles to a new JSON file")
    args = parser.parse_args()
    for title, pair, small in (("Erasure", False, False), ("Ternary pairs", True, False),
                               ("Four ternary and two binary", True, True)):
        raw, reduced = verify(pair, small)
        print(title, len(raw), dict(sorted(count_by_size(raw).items())),
              "reduced", len(reduced), dict(sorted(count_by_size(reduced).items())))
        if not pair:
            assert count_by_size(raw) == {6: 854, 7: 4068, 8: 5455}
            assert count_by_size(reduced) == {6: 318, 7: 722, 8: 797}
        elif not small:
            assert count_by_size(raw) == {6: 596, 7: 4068, 8: 5455}
            assert count_by_size(reduced) == {6: 214, 7: 722, 8: 797}
        else:
            assert count_by_size(raw) == {6: 489, 7: 3512, 8: 5042}
            assert count_by_size(reduced) == {6: 185, 7: 649, 8: 753}
    raw, reduced = verify(True, True, True)
    print("Three tags and four bits", len(raw), dict(sorted(count_by_size(raw).items())),
          "reduced", len(reduced), dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 448, 7: 3154, 8: 4480}
    assert count_by_size(reduced) == {6: 154, 7: 544, 8: 673}
    raw, reduced = verify(True, True, True, True)
    print("Three tags with two private ternary alphabets", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 448, 7: 3119, 8: 4370}
    assert count_by_size(reduced) == {6: 154, 7: 519, 8: 603}
    raw, reduced = verify(True, True, True, True, True)
    print("All three-tag shapes", len(raw), dict(sorted(count_by_size(raw).items())),
          "reduced", len(reduced), dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 448, 7: 3119, 8: 4340}
    assert count_by_size(reduced) == {6: 154, 7: 519, 8: 598}
    raw, reduced = verify(True, True, True, True, True, True)
    print("Four tags with a ternary label set and two bits", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 340, 7: 2303, 8: 3305}
    assert count_by_size(reduced) == {6: 140, 7: 471, 8: 558}
    raw, reduced = verify(True, True, True, True, True, True, disjoint=True)
    print("Disjoint doubled pairs", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 340, 7: 2303, 8: 3304}
    assert count_by_size(reduced) == {6: 140, 7: 471, 8: 557}
    raw, reduced = verify(True, True, True, True, True, True, disjoint=True, one_square=True)
    print("Seven disjoint doubled pairs with one square", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 340, 7: 2303, 8: 3303}
    assert count_by_size(reduced) == {6: 140, 7: 471, 8: 556}
    raw, reduced = verify(True, True, True, True, True, True, disjoint=True, one_square=True, mixed_three=True)
    print("Four tags with three bits", len(raw),
          dict(sorted(count_by_size(raw).items())), "reduced", len(reduced),
          dict(sorted(count_by_size(reduced).items())))
    assert count_by_size(raw) == {6: 286, 7: 1899, 8: 2696}
    assert count_by_size(reduced) == {6: 102, 7: 355, 8: 468}
    if args.export:
        with args.export.open("x", encoding="utf-8") as output:
            json.dump([[TABLES[i] for i in p] for p in reduced], output, separators=(",", ":"))
            output.write("\n")


if __name__ == "__main__":
    main()
