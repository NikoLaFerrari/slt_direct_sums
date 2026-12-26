"""Finite checks for positive_supports.tex. Python 3, standard library only.

Run with assertions enabled. These are separate tests of the finite claims,
not enumerations of the Ramsey hosts used for the compression examples.
"""
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import and_


def check_cuts():
    # A matrix with at least three entries passing every common cut must
    # occupy one row, one column, or only diagonal positions.
    count = passed = 0
    for m in range(1, 5):
        grid = list(product(range(m), repeat=2))
        tests = [[2*((t >> i) & 1)+((t >> j) & 1) for i, j in grid]
                 for t in range(1, 1 << (m-1))]
        for mask in range(1, 1 << (m*m)):
            s = [i for i in range(m*m) if (mask >> i) & 1]
            accepted = all(len({test[i] for i in s}) <= 2 for test in tests)
            expect = (len(s) <= 2 or len({grid[i][0] for i in s}) == 1
                      or len({grid[i][1] for i in s}) == 1
                      or all(grid[i][0] == grid[i][1] for i in s))
            assert accepted == expect
            count += 1
            passed += accepted
    print(count, "nonempty mark relations and", passed, "passing relations")


def ternary_caps():
    # Shifted ternary pair sets of size seven are the two Ferrers shapes
    # 3,3,1 and 3,2,2. A smaller downset is contained in at least one.
    seen = 0
    for r in range(2, 7):
        words = list(product(range(3), repeat=r))
        pairs = list(combinations(range(r), 2))
        masks = []
        allowed8 = (1 << len(words))-1
        for i, j in pairs:
            masks.append(tuple(sum(1 << k for k, v in enumerate(words)
                                   if v[a] < 2 or v[b] == 0) for a, b in ((i, j), (j, i))))
            allowed8 &= sum(1 << k for k, v in enumerate(words) if v[i]+v[j] < 4)
        counts = [reduce(and_, ms).bit_count() for ms in product(*masks)]
        assert max(counts) == 2**(r+1)-1
        assert allowed8.bit_count() == (r+2)*2**(r-1)
        seen += len(counts)
    print(seen, "oriented ternary bounds through six positions")


def orientation_value(t, k, bits):
    n = k*t
    edges = [(i, j) for i, j in combinations(range(n), 2) if i//t != j//t]
    forbidden = [0]*n
    for (i, j), reverse in zip(edges, bits):
        if reverse:
            i, j = j, i
        forbidden[j] |= 1 << i
    # The variables at support s are vertices with no incoming edge from s.
    val = 0
    counts = []
    for s in range(1 << n):
        free = [j for j in range(n) if (s >> j) & 1 and not (forbidden[j] & s)]
        assert len({j//t for j in free}) <= 1
        cnt = 1 << len(free)
        counts.append(cnt)
        val += cnt
    # Check deletion closure separately on every immediate sub-support.
    for s in range(1 << n):
        for j in range(n):
            if (s >> j) & 1:
                assert counts[s] <= 2*counts[s ^ (1 << j)]
    return val


def formula(t, k):
    return 2**(t*k)+(3**t-2**t)*sum(2**(t*j) for j in range(k))


def additive(t, k):
    return sum(2**a*(sum(comb(t, j) for j in range(a+1))**k
                      - sum(comb(t, j) for j in range(a))**k)
               for a in range(t+1))


def groups():
    total = 0
    for k, t in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (5, 1)):
        m = comb(k, 2)*t*t
        values = [orientation_value(t, k, bits) for bits in product(range(2), repeat=m)]
        best = max(values)
        assert best == formula(t, k)
        assert best <= additive(t, k)
        if k == t == 2:
            assert sorted(set(values)) == [34, 37, 41]
            assert additive(t, k) == 45
        total += len(values)
    print(total, "orientations of complete multipartite graphs")
    for k in (2, 3, 8, 20):
        print(f"sum / sharp maximum at k={k} and t=400 is "
              f"{additive(400, k)/formula(400, k):.5f}")


def min_erased(r, m):
    q, d = divmod(r, m)
    return 2**r+sum(2**r-2**(r-q-int(j < d)) for j in range(m))


def max_erased(r, m):
    return sum(comb(r, s)*(1+min(s, m)) for s in range(r+1))


def allocations(total, length):
    if length == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for rest in allocations(total-i, length-1):
                yield (i,)+rest


def test_binary():
    seen = 0
    for r in range(1, 11):
        for m in range(1, r+1):
            best = 0
            for counts in allocations(r, m):
                cost = 2**r+sum(2**r-2**(r-n) for n in counts)
                best = max(best, cost)
                seen += 1
            assert best == min_erased(r, m) <= max_erased(r, m)
            assert max_erased(r, m) == sum(1+min(m, mask.bit_count()) for mask in range(1 << r))
    assert [(min_erased(r, 2), max_erased(r, 2)) for r in range(1, 6)] == [
        (3, 3), (8, 8), (18, 19), (40, 42), (84, 89)]
    print(seen, "binary allocations through ten positions")


def test_fourth():
    supports = [frozenset(i for i in range(4) if (s >> i) & 1) for s in range(16)]
    exacts = set()
    seen = 0
    for m in (2, 3, 4):
        for deleted in supports:
            # At m=2 use only one distinguished pair. At m=3 any
            # collection of triples containing the last coordinate.
            j = {s: set(sorted(s)[:m]) for s in supports}
            if m == 2:
                if deleted not in (frozenset(), frozenset({0})):
                    continue
                if deleted:
                    j[frozenset({2, 3})].remove(3)
            if m == 3:
                if 3 in deleted:
                    continue
                for a in deleted:
                    j[frozenset(range(4))-{a}].remove(3)
            if m == 4 and deleted:
                continue
            assert all(j[s] & v <= j[v] and len(j[v]) <= len(j[s])
                       for s in supports for v in supports if v <= s)
            diagram = {tuple(0 if i not in s else (2 if i == a else 1) for i in range(4))
                       for s in supports for a in j[s] | {-1}}
            assert all(1+len(j[s]) == len({tuple(w[i] for i in sorted(s)) for w in diagram
                                           if all(w[i] for i in s)}) for s in supports)
            for phi in product(range(4), repeat=4):
                cost = sum(1+len(j[frozenset(phi[i] for i in s)]) for s in supports)
                seen += 1
                assert cost <= len(diagram)
            exacts.add(len(diagram))
    assert exacts == {41, 42, 44, 45, 46, 47, 48}
    assert min_erased(4, 2) == 40
    print(seen, "track maps in the examples at power four")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O")
    check_cuts()
    ternary_caps()
    groups()
    test_binary()
    test_fourth()
    print("All checks passed.")
