"""Independent finite tests for the profile classification. Python 3."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def masks(n):
    return range(1 << n)


def no_four(R, n):
    """Test disjoint subsets of the common set of marks."""
    for left, right in disjoint(n):
        seen = 0
        for x, y in R:
            seen |= 1 << (2*((left >> x) & 1) + ((right >> y) & 1))
            if seen == 15:
                return False
    return True


def disjoint(n):
    all_bits = (1 << n) - 1
    for A in range(1, all_bits):
        m = all_bits ^ A
        B = m
        while B:
            yield A, B
            B = (B - 1) & m


def small_relations():
    tested = accepted = 0
    for n in range(1, 5):
        edge_set = list(product(range(n), repeat=2))
        tests = []
        for A, B in disjoint(n):
            parts = [0]*4
            for i, (x, y) in enumerate(edge_set):
                parts[2*((A >> x) & 1) + ((B >> y) & 1)] |= 1 << i
            tests.append(tuple(parts))
        for mask in range(1 << (n*n)):
            tested += 1
            if any(mask & a and mask & b and mask & c and mask & d for a, b, c, d in tests):
                continue
            accepted += 1
            R = [(x,y) for i,(x,y) in enumerate(edge_set) if mask >> i & 1]
            matching = len(set(x for x,_ in R)) == len(set(y for _,y in R)) == len(R)
            double_star = any(all(x == u or y == v for x,y in R)
                              for u,v in edge_set)
            assert matching or double_star
    print(tested, "small relations,", accepted, "passing every disjoint test")


def matchings():
    # Exhaust all injections on k of 7 marks for k >= 5. Produce one
    # explicit disjoint test against every non-identity injection.
    tested = proper = 0
    for k in range(5, 8):
        for domain in combinations(range(7), k):
            for img in permutations(range(7), k):
                tested += 1
                if img == domain:
                    proper += 1
                    continue
                R = tuple(zip(domain, img))
                x, y = next((x, y) for x, y in R if x != y)
                z = next(z for z in domain if z not in (x, y))
                A = {x, z}
                L = {b for a, b in R if a in A}
                H = {b for a, b in R if a not in A}
                B = {y, min(H-A)}
                assert A.isdisjoint(B) and len(L) == 2 and len(H) >= 3
                assert len({(a in A, b in B) for a,b in R}) == 4
    print(tested, "large matchings on 7 marks,", proper, "identities on their domains")


def seven():
    cube = list(product(range(2), repeat=3))
    D = cube[:-1]
    # The seven constant assignments pass all tests at all three pairs.
    pair = [(i,i) for i in range(len(D))]
    assert no_four(pair, len(D))
    # If all eight outputs were possible, the hidden marks of track one
    # alone would pass tests against the visible cuts of tracks two and
    # three. Try every assignment of these hidden marks without assuming
    # any relationship between distinct queried words.
    domains = [[i for i,w in enumerate(D) if w[0] == x[0]] for x in cube]
    tests = []
    for k, bit in product((1,2), range(2)):
        B = sum(1 << i for i,w in enumerate(D) if w[k] == bit)
        tests.extend((A,k,bit) for A in range(1,128) if not A & B)
    total = 0
    for witness in product(*domains):
        total += 1
        for A, k, bit in tests:
            flags = {(bool(A >> u & 1), w[k] == bit) for u, w in zip(witness, cube)}
            if len(flags) == 4:
                break
        else:
            raise AssertionError(witness)
    print(total, "attempts at an eighth word with joint hidden marks, none passed")


def complexes(n):
    """Generate all simplicial complexes including the empty face."""
    if n == 0:
        yield (0,)
        return
    for S in complexes(n-1):
        ordered = tuple(sorted(S))
        def ideals(i, chosen):
            if i == len(ordered):
                yield S + tuple(x | (1 << (n-1)) for x in chosen)
                return
            x = ordered[i]
            yield from ideals(i+1, chosen)
            if all(x ^ (1 << j) in chosen for j in range(n-1) if x >> j & 1):
                yield from ideals(i+1, chosen+(x,))
        yield from ideals(0, ())


def binary_profiles():
    count = Counter()
    seen = set()
    for D in complexes(5):
        sizes = [len({w & S for w in D}) for S in masks(5)]
        b = tuple(max(sizes[S] for S in masks(5) if S.bit_count() == k) for k in range(6))
        count[b[3]] += 1
        if b[2] == 4:
            seen.add(b[3])
        if b[2] <= 3:
            assert b == tuple(1+min(r,len(D)-1) for r in range(6))
        if b[3] < 8:
            assert all(x.bit_count() < 3 for x in D)
            t = sum(x.bit_count() == 1 for x in D)
            e = sum(x.bit_count() == 2 for x in D)
            if b[3] <= 5:
                assert b == tuple(1+min(r,t)+min(r//2,e) for r in range(6))
            if b[3] <= 6:
                assert e <= t*t//4
            assert len(D) <= 1+t+comb(t,2)
    assert sum(count.values()) == 7580
    assert seen == set(range(4,9))
    print("All 7580 nonempty downsets on five binary positions by triple width", dict(sorted(count.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    small_relations()
    matchings()
    seven()
    binary_profiles()
    print("All finite checks passed.")
