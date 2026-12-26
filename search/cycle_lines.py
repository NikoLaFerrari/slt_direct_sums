"""Checks for cycle_lines.pdf. Run with Python 3.10+ without -O."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random

import construct
from line_sums import indicators, rank as binary_rank


def rank(columns, p):
    """Sparse finite field elimination with input columns given as mappings."""
    pivots = {}
    for c in columns:
        v = {i: z % p for i, z in c.items() if z % p}
        while v:
            key = min(v)
            if key not in pivots:
                inv = pow(v[key], -1, p)
                pivots[key] = {i: inv*z % p for i, z in v.items()}
                break
            factor = v[key]
            for i, z in pivots[key].items():
                a = (v.get(i, 0) - factor*z) % p
                if a:
                    v[i] = a
                elif i in v:
                    del v[i]
    return len(pivots)


def signed_circuit(u, v, p):
    """Cycle visiting u[i], v[i], u[i+1], for i in circular order."""
    assert len(u) == len(v) >= 2 and len(set(u)) == len(set(v)) == len(u)
    d = {(x, y): 1 for x, y in zip(u, v)}
    d.update({(x, y): p-1 for x, y in zip(u[1:]+u[:1], v)})
    return d


def hamilton(sigma, p):
    return {(i, j): 1 if (j-sigma[i]) % 3 == 1 else p-1
            for i, j in product(range(3), repeat=2) if sigma[i] != j}


def column_check(vector, p):
    for i in (0, 1):
        for label in {e[i] for e in vector}:
            assert sum(a for e, a in vector.items() if e[i] == label) % p == 0


def score(vectors, weights=None):
    counts = Counter(e for v in vectors for e in v)
    if weights is None:
        weights = [{e: Q(1, len(v)) for e in v} for v in vectors]
    assert all(sum(w.values()) == 1 for w in weights)
    return sum(w.get(e, 0) for w in weights for e in w if counts[e] == 1)


def violations(vectors, p, weights=None):
    """All independent sublists passing the strict test (1) at uniform weights
    or at specified edge distributions. Use only for small candidate lists.
    """
    r = rank(vectors, p)
    for t in range(2, r):
        for indices in combinations(range(len(vectors)), t):
            line = [vectors[i] for i in indices]
            if rank(line, p) != t:
                continue
            cost = score(line, None if weights is None else [weights[i] for i in indices])
            if cost < Q(r-t, r-1):
                yield indices


def example():
    cases = list(permutations(range(3)))
    for p, r in [(2, 4), (3, 3)]:
        vecs = [hamilton(s, p) for s in cases]
        for c in vecs:
            column_check(c, p)
        assert rank(vecs, p) == rank(vecs[:4], p) == r
        assert not list(violations(vecs, p))
        restricted = [{e: a for e, a in c.items() if min(e)} for c in vecs[:4]]
        assert rank(restricted, p) == r
        rows = sorted((i,)+e for i, c in enumerate(vecs[:4]) for e in c)
        assert len(rows) == 24 and construct.peel(rows) == set(rows)
        assert all(not construct.peel(set(rows)-{v}) for v in rows)
        nullity = len(rows)-rank([{k: 1 for k in indicators(w, 2)} for w in rows], p)
        assert nullity == 4-r
        five = vecs[:4] + [signed_circuit((3, 4), (3, 4), p)]
        assert rank(five, p) == r+1
        z = list(violations(five, p))
        assert (len(z) == 9 and (0, 1, 2, 3) in z) if p == 2 else not z
        print("Field", p, "rank", r, "24 rows, nullity", nullity,
              "passing lines with a fifth cycle", z)


def short_examples():
    # All simple squares in K3,4 together span a six-dimensional space.
    vecs = [signed_circuit(u, v, 2) for u, v in
            product(combinations(range(3), 2), combinations(range(4), 2))]
    assert len(vecs) == 18 and rank(vecs, 2) == 6
    assert not list(violations(vecs, 2))
    print("18 squares of rank six, no qualifying sublist.")


def subdivide(vecs):
    """Replace each edge by a path of three edges, in characteristic two."""
    words, weights = [], []
    for c in vecs:
        new = {}
        for u, v in c:
            a = (1, u, v)
            for e in [((0, u), a), (a, a), (a, (0, v))]:
                new[e] = 1
        words.append(new)
        weights.append({e: Q(1, 3*len(c)) for e in new})
        column_check(new, 2)
    return words, weights


def extra():
    vecs = [hamilton(s, 2) for s in permutations(range(3))]
    expanded, weights = subdivide(vecs)
    assert rank(expanded, 2) == 4
    assert not list(violations(expanded, 2, weights))
    assert all(len(c) == 18 for c in expanded)
    rng = Random(538)
    # Check the two rank counts, including the direction of every inequality.
    successes = 0
    for _ in range(360):
        p = rng.choice((2, 3))
        v = [hamilton(s, p) for s in permutations(range(3))]
        s = sorted(w for w in product(range(2), repeat=4)
                   if 1 <= sum(w) <= 2 and rng.randrange(2))
        if not s:
            continue
        colors = [rng.choice(v) for w in s]
        h = {w+e for w, c in zip(s, colors) for e in c}
        if construct.dimension(h) > 3:
            continue
        assert construct.dimension(s) <= 2
        n = len(s)
        ell = binary_rank([indicators(w, 1) for w in s])
        r = rank(colors, p)
        columns = [{(a, e): z for a in indicators(w, 1) for e, z in c.items()}
                   for w, c in zip(s, colors)]
        assert rank(columns, p) == n
        lines = [line for j in range(4) for line in construct.lines(s, j)]
        total = sum(len(line)-rank([colors[i] for i in line], p) for line in lines)
        assert total <= n-r
        assert sum(len(line)-1 for line in lines) <= 2*n-ell-1
        successes += 1
    assert successes > 100
    print("Subdivisions checked. Binary ordinary-word tables", successes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    p = ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true")
    args = p.parse_args()
    example()
    short_examples()
    if args.test:
        extra()

