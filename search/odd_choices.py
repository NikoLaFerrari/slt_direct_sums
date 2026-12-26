"""Direct tests for Forced deletions in union covers. Standard Python 3.10+."""
from itertools import combinations, product
from math import comb


def masks(n, k):
    return [sum(1 << i for i in t) for t in combinations(range(n), k)]


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


def submasks(x):
    y = x
    while y:
        yield y
        y = (y-1) & x
    yield 0


def check_choices(a, b):
    # For every assignment on the first level, the one-point rule determines
    # every bit on the other level. Filter by the two-point rule.
    n = a + b + 1
    N = (1 << n) - 1
    L = masks(n, a + 1)
    R = masks(n, b + 1)
    overlaps = sorted(((u & v).bit_count(), u, v, u & v) for u in L for v in R)
    total = valid = larger = 0
    dual = [(v, [(w, (N ^ v) | w) for w in bits(v)]) for v in R]
    for choices in product(*(tuple(submasks(u)) for u in L)):
        total += 1
        C = dict(zip(L, choices))
        D = {v: sum(w for w, u in terms if not (C[u] & w)) for v, terms in dual}
        for count, u, v, inter in overlaps:
            if (C[u] ^ D[v]) & inter:
                continue
            assert count > 1
            if count == 2 and (D[v] & inter) != inter:
                break
        else:
            assert all(C.values()) != all(D.values())
            valid += 1
            for count, u, v, inter in overlaps:
                if count >= 3:
                    larger += 1
                    if not ((C[u] ^ D[v]) & inter):
                        assert (C[u] & inter).bit_count() >= 2
    assert total == 2**((a+1)*len(L)) and valid > 0
    print(f"a={a}, b={b}: {total} assignments, {valid} satisfy both rules, "
          f"{larger} larger overlaps checked")


def check_five():
    # On five positions there are 30 left-side bits. Check each local
    # constraint at the first node where all its variables are assigned.
    n, N = 5, 31
    L = masks(n, 3)
    rules = {f: [] for f in L}
    rank = {f: i for i, f in enumerate(L)}
    for f in L:
        for i, j in combinations(bits(f), 2):
            for k in bits(N ^ f):
                u, v = f ^ j ^ k, f ^ i ^ k
                rules[max((f, u, v), key=rank.get)].append((f, i, j, u, v))
    assert sum(map(len, rules.values())) == 60
    C = {}
    count = [0, 0, 0]

    def visit(step):
        if step == len(L):
            D = {g: sum(i for i in bits(g) if not C[(N ^ g) | i] & i) for g in L}
            assert all(C.values()) != all(D.values())
            assert all(C[g] != D[g] or C[g].bit_count() >= 2 for g in L)
            count[0] += 1
            count[1] += sum(C[g] == D[g] for g in L)
            return
        a = L[step]
        for z in submasks(a):
            C[a] = z
            for f, i, j, u, v in rules[a]:
                if (C[f] ^ C[u]) & i and (C[f] ^ C[v]) & j and C[f] & (i | j) != i | j:
                    count[2] += 8**(len(L)-1-step)
                    break
            else:
                visit(step + 1)
        C.pop(a)

    visit(0)
    assert count[0] + count[2] == 2**30
    print("a=b=2 exhaustive with pruning: valid, larger agreements, pruned", *count)


def odd_walk(n, t):
    h = 0
    for i in range(n):
        h += 1 if ((t >> i) & 1) == (h >= 0) else -1
    return h < 0


def check_walk(d):
    n = 2*d + 1
    B = {t for t in range(1 << n) if odd_walk(n, t)}
    assert len(B) == (1 << (n-1))
    forced = set()
    for t in range(1 << n):
        if t in B:
            continue
        moves = [i for i in bits(t) if t ^ i in B]
        assert moves
        if len(moves) == 1:
            forced.update(moves)
    assert forced == {1 << i for i in range(0, n, 2)}
    if d <= 4:
        patterns = {}
        for f in masks(n, d+1):
            p, = set(submasks(f)) - {y & f for y in B}
            patterns[f] = p
        certificate = set()
        for f, p in patterns.items():
            for g, q in patterns.items():
                if ((p ^ q) & f & g) or (f & g).bit_count() > 2:
                    continue
                i = p & q
                assert i
                if i.bit_count() == 1:
                    certificate.add(i)
        assert certificate == forced
    return len(forced)


def check_slices():
    # A critical VC-one union cover on three positions with one inactive
    # coordinate. Both candidate assignments on that coordinate matter.
    A, B = {0, 1, 2}, {0, 1, 4, 6}
    assert {x | y for x in A for y in B} == set(range(8))
    for L in A, B:
        assert all(len({x & f for x in L}) < 4 for f in masks(3, 2))
    for u in submasks(3):
        v = 3 ^ u

        def full_on(s):
            return {x for x in (0, 4)
                    if {y & s for y in B if y & 4 == x} == set(submasks(s))}
        X, Y = full_on(u), full_on(v)
        assert X.isdisjoint(Y) and X | Y == {0, 4}
        assert len(X) == sum(comb(1, j) for j in range(2-u.bit_count()))
    print("verified all four ordered cuts of the three-position example")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use Python without -O")
    for a, b in [(0, 0), (0, 3), (1, 1), (1, 2), (2, 1)]:
        check_choices(a, b)
    check_five()
    print("forced positions per walk for d=0,...,8", [check_walk(d) for d in range(9)])
    check_slices()
    print("all checks passed")
