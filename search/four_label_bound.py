"""Integer checks for the four-joint-label theorem.

Run with Python 3.10+ and the file four_label_weights.json, from any path.
No external packages are needed.  --show D5B1P1C1 displays one whole system.
The digits count disjoint positions, bits, pure positions and constants.
The pure and constant positions allow arbitrarily large joint alphabets.
The separate two_stars.cpp program checks the bipartite graph lemma.
"""
import argparse
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path


def bit_lemma(n, d):
    """No nonempty subset of Q_n has minimum degree d and VC dimension < d."""
    words = range(1 << n)
    neighbors = [sum(1 << (x ^ (1 << j)) for j in range(n)) for x in words]
    # By symmetry include the origin and its first d neighbors.
    keep = 1 | sum(1 << (1 << i) for i in range(d))
    projections = []
    for axes in combinations(range(n), d):
        mask = sum(1 << i for i in axes)
        projections.append([sum(1 << x for x in words if x & mask == y)
                            for y in words if y & mask == y])

    @lru_cache(maxsize=None)
    def search(allowed):
        while True:
            old = allowed
            for x, near in enumerate(neighbors):
                if (allowed & near).bit_count() < d:
                    allowed &= ~(1 << x)
            if allowed & keep != keep:
                return
            if old == allowed:
                break
        best = None
        for parts in projections:
            if all(allowed & part for part in parts):
                choices = [part for part in parts if not part & keep]
                if best is None or len(choices) < len(best):
                    best = choices
        if best is None:
            raise ValueError(f"Possible counterexample in Q_{n} at mask {allowed}")
        for forbidden in best:
            search(allowed & ~forbidden)

    search((1 << (1 << n))-1)
    count = search.cache_info().misses
    search.cache_clear()
    return count


@lru_cache(maxsize=None)
def bit_statistics(b):
    """Group masks by the bit degrees, selected terms and marked incidences."""
    words = range(1 << b)
    order = sorted(words, key=lambda a: (a.bit_count(), a))
    monomial = {a: sum(1 << w for w in words if a & w == a) for a in order}
    out = {}
    for mask in range(1, 1 << (1 << b)):
        if b == 4 and mask == 65535:
            continue
        selected = [0]*4
        basis = {}
        for a in order:
            value = monomial[a] & mask
            while value:
                pivot = value & -value
                if pivot not in basis:
                    basis[pivot] = value
                    selected[a.bit_count()] += 1
                    break
                value ^= basis[pivot]
        degree = [0]*(b+1)
        marked = [[0]*b for _ in degree]
        for w in words:
            if mask & (1 << w):
                moves = [i for i in range(b) if mask & (1 << (w ^ (1 << i)))]
                degree[len(moves)] += 1
                for i in moves:
                    marked[len(moves)][i] += 1
        if sum(selected) != sum(degree):
            raise ValueError("Incomplete basis")
        key = (tuple(selected), tuple(degree), tuple(tuple(sorted(v)) for v in marked))
        out.setdefault(key, mask)
    return out


class Sum(dict):
    """Integer linear expressions. The empty tuple indexes the constant."""
    def __init__(self, value=0):
        if isinstance(value, int):
            if value:
                self[()] = value
        else:
            super().__init__(value)

    def __add__(self, value):
        out = Sum(self)
        for key, weight in Sum(value).items():
            out[key] = out.get(key, 0) + weight
            if not out[key]:
                del out[key]
        return out

    def __mul__(self, value):
        if type(value) is not int:
            raise TypeError(value)
        return Sum({k: w*value for k, w in self.items()}) if value else Sum()

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    __radd__ = __add__
    __rmul__ = __mul__


def var(*name):
    return Sum({name: 1})


def name(t, b, p, c):
    return f"D{t}B{b}P{p}C{c}"


CASES = {name(8-b-p-c, b, p, c): (8-b-p-c, b, p, c)
         for p, c in ((0, 0), (0, 1), (1, 1))
         for b in range(5 if c == 0 else 3)}
WEIGHTS = Path(__file__).with_name("four_label_weights.json")


def system(case):
    t, b, p, c = CASES[case]
    rows = []
    supports = range(t+1)
    degrees = range(4)
    levels = range(min(3, b)+1)
    stats = bit_statistics(b)

    def le(a, other, reason):
        row = Sum(a) - other
        if row:
            rows.append((reason, row))

    def eq(a, other, reason):
        le(a, other, reason)
        le(other, a, reason)

    def N(k):
        return var("N", k)

    def C(k):
        return var("C", k)

    def U(k):
        return var("U", k) if 0 <= k < t else Sum()

    def I(k):
        return var("I", k) if k else Sum()

    def count(k, weight):
        return sum((weight(z, a, m)*var("x", k, mask)
                    for (z, a, m), mask in stats.items()), Sum())

    # Global terms use j bits, A flags, d signs, f pure indicators.
    g = {}
    for j, A, d, f in product(levels, degrees, degrees, range(p+1)):
        idx = (j, A, d, f)
        if sum(idx) > 3 or A+d > t:
            continue
        v = g[idx] = var("g", *idx)
        for u, factor in enumerate((b-j+1, t-A-d+1, t-A-d+1)):
            if idx[u]:
                lower = list(idx)
                lower[u] -= 1
                le(idx[u]*v, factor*g[tuple(lower)], "global divisors")
    eq(g[0, 0, 0, 0], 1, "constant")

    def G(weight):
        return sum((weight(*idx)*v for idx, v in g.items()), Sum())

    # At a fixed support all flags are constant.
    h = {}
    for k in supports:
        for j, d, f in product(levels, range(k+1), range(p+1)):
            if j+d+f > 3:
                continue
            v = h[k, j, d, f] = var("h", k, j, d, f)
            if d:
                le(d*v, (k-d+1)*h[k, j, d-1, f], "local sign divisors")

    def H(k, weight):
        return sum((weight(j, d, f)*v for (l, j, d, f), v in h.items() if k == l), Sum())

    for j in levels:
        eq(sum(v for (k, i, d, f), v in h.items() if i == j),
           G(lambda i, A, d, f: int(i == j)), "basis sizes")
        for a in range(1, 4-j):
            le(sum(v for (k, i, d, f), v in h.items() if i == j and d+f >= a),
               G(lambda i, A, d, f: int(i == j and d+f >= a)), "local degree quotient")

    le(sum(I(k) for k in supports), G(lambda j, A, d, f: d), "global sign flips")
    le(sum(I(k)+U(k) for k in supports), G(lambda j, A, d, f: A+d), "global deletions")
    le(p*sum(N(k) for k in supports), 2*G(lambda j, A, d, f: f), "global pure moves")
    for k in supports:
        for j in levels:
            eq(H(k, lambda i, d, f: int(i == j)), count(k, lambda z, a, m: z[j]), "bit slices")
        eq(N(k), count(k, lambda z, a, m: sum(a)), "size")
        le(I(k), H(k, lambda j, d, f: d), "local flips")
        le(k*N(k), 2*I(k)+U(k-1), "missing flips")
        le(p*N(k), 2*H(k, lambda j, d, f: f), "local pure moves")

        # A critical row has no active disjoint star.
        i = 5-k-p
        le(C(k), count(k, lambda z, a, m: a[i]) if 0 <= i <= b else Sum(), "eligible rows")
        le(U(k), (t-k)*(N(k)-C(k)), "inactive stars")
        for v in range(b+1):
            if t+p+v < 5 or (t+p+v == 5 and k < t):
                le(count(k, lambda z, a, m: a[v]), 0, "impossible degree")
            elif t+p+v == 5:
                le(count(k, lambda z, a, m: a[v]), C(k), "necessarily critical")
        le(count(k, lambda z, a, m: sum(max(6-k-p-u, 0)*a[u] for u in range(b+1))),
           U(k)+C(k), "minimum degree")

    if p != c:
        return rows

    # These are averages of the two systems. A marked support at k forces
    # a binary face on the opposite support at r=t-k.
    for k in supports:
        i = 5-k-p
        if not 0 <= i <= b:
            continue
        r = t-k
        s = b-i
        if r+s+p != 3:
            raise ValueError("Invalid face dimension")
        marks = [var("M", k, j) for j in range(s+1)]
        for j in range(s+1):
            if j:
                le((s+1-j)*marks[j-1], j*marks[j], "inclusions of marks")
            for d, f in product(range(r+1), range(p+1)):
                le(comb(r, d)*marks[j], h[r, j, d, f], "opposite faces")

        for m in range(2 if i else 1):
            base = i*marks[s] if m else marks[0]
            factor = i if m else 1
            terms = Sum()
            for d, f in product(range(k+1), range(p+1)):
                if d+f+m > 3:
                    continue
                z = var("Z", k, m, d, f)
                le(z, h[k, m, d, f], "marked terms")
                if not f:
                    le(z, comb(k, d)*base, "marked supports")
                terms += z

            def incidence(a, marked):
                return marked[i] if m else (a[i],)

            thresholds = {v for z, a, marked in stats for v in incidence(a, marked) if v}
            for w in sorted(thresholds):
                over = count(k, lambda z, a, marked: sum(max(0, v-w) for v in incidence(a, marked)))
                le(factor*C(k), over+w*terms, "critical rows at marked supports")

    return rows


def verify(case, proof, show=False):
    rows = system(case)
    chosen = {}
    for i, w in proof:
        if type(i) is not int or type(w) is not int or not 0 <= i < len(rows) or i in chosen or w <= 0:
            raise ValueError("Invalid certificate entry")
        chosen[i] = w
    total = Sum()
    for i, (reason, row) in enumerate(rows):
        if show:
            print(i, chosen.get(i, 0), reason, dict(row), "<= 0")
        if i in chosen:
            total += chosen[i]*row
    if total.get((), 0) <= 0 or any(v < 0 for v in total.values()):
        raise ValueError(f"No integer contradiction for {case}")
    return len(rows), len(chosen), total[()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", choices=CASES, help="print a single system with weights")
    args = parser.parse_args()
    if not args.show:
        for n, d in ((5, 3), (6, 4)):
            print("bits", n, "minimum degree", d, "checked", bit_lemma(n, d), "masks")
    weights = json.loads(WEIGHTS.read_text(encoding="utf-8"))
    if set(weights) != set(CASES):
        raise ValueError("Wrong set of cases")
    for case in CASES:
        if not args.show or args.show == case:
            n, m, constant = verify(case, weights[case], bool(args.show))
            print(case, "checked", m, "of", n, "inequalities, positive constant", constant)


if __name__ == "__main__":
    main()
