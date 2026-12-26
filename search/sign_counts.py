"""Verify the sign and support inequalities in the research note.

Running this file takes only the Python standard library. The certificate for
each shape is a positive integer combination of numbered inequalities. Print a
shape with --show 4120 to see all its inequalities, with the multipliers.
"""
import argparse
import json
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path

# t disjoint pairs, u further ternary positions, b bits, q labels on
# the single compulsory position (0 if absent). The other positions are
# constant. The last three cases impose paired conditions on both factors.
SINGLE = ("3043", "3123", "4024", "4033", "4040", "4113", "4120",
          "5103", "6004", "6010", "6013", "7000", "7003", "8000")
PAIRED = ("5030", "6020", "7010")
CERTIFICATES = Path(__file__).with_name("sign_certificates.json")


class Linear(dict):
    """Integer coefficients, with () denoting the constant term."""
    def __init__(self, value=0):
        if isinstance(value, int):
            if value:
                self[()] = value
        else:
            super().__init__(value)

    def __add__(self, other):
        out = Linear(self)
        for key, coefficient in Linear(other).items():
            value = out.get(key, 0) + coefficient
            if value:
                out[key] = value
            else:
                out.pop(key, None)
        return out

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, factor):
        if not isinstance(factor, int):
            raise TypeError(factor)
        return Linear({k: c*factor for k, c in self.items()}) if factor else Linear()

    __rmul__ = __mul__
    __radd__ = __add__


def variable(*name):
    return Linear({name: 1})


@lru_cache(None)
def signatures(b):
    """Distinct statistics of the bit slices, with an example mask for each."""
    words = range(1 << b)
    monomials = sorted(words, key=lambda a: (a.bit_count(), a))
    cols = {a: sum(1 << w for w in words if w & a == a) for a in monomials}
    result = {}
    for mask in range(1, 1 << (1 << b)):
        if b == 4 and mask == 65535:
            continue
        pivots = {}
        z = [0]*4
        for a in monomials:
            v = cols[a] & mask
            while v:
                pivot = v.bit_length()
                if pivot not in pivots:
                    pivots[pivot] = v
                    z[a.bit_count()] += 1
                    break
                v ^= pivots[pivot]
        degree = [0]*(b+1)
        marked = [[0]*b for _ in degree]
        for w in words:
            if (mask >> w) & 1:
                active = [i for i in range(b) if (mask >> (w ^ (1 << i))) & 1]
                degree[len(active)] += 1
                for i in active:
                    marked[len(active)][i] += 1
        if sum(degree) != sum(z):
            raise ValueError("Incomplete bit basis")
        key = (tuple(degree), tuple(z), tuple(tuple(sorted(m)) for m in marked))
        result.setdefault(key, mask)
    return result


def system(shape):
    t, u, b, q = map(int, shape)
    pure = int(q > 0)
    ranks = range(4)
    levels = range(min(b, 3)+1)
    supports = list(product(range(t+1), range(u+1)))
    cells = signatures(b)
    rows = []

    def le(a, other, reason):
        row = Linear(a) - other
        if row:
            rows.append((reason, row))

    def eq(a, other, reason):
        le(a, other, reason)
        le(other, a, reason)

    def stats(k, l, weight):
        return sum((weight(a, z, m)*variable("x", k, l, mask)
                    for (a, z, m), mask in cells.items()), Linear())

    def total(k, l):
        return variable("N", k, l)

    def critical(k, l):
        return variable("C", k, l)

    def up(k, l, axis):
        if not (0 <= k <= t and 0 <= l <= u):
            return Linear()
        if (k == t if axis == 0 else l == u):
            return Linear()
        return variable("U", k, l, axis)

    def flip(k, l, axis):
        if (k, l)[axis] == 0:
            return Linear()
        return variable("I", k, l, axis)

    # Global bases of the nonbit traces. A and B count the two types of
    # flags, d and e the two types of signs, f the compulsory position.
    global_terms = {}
    for j, A, d, B, e, f in product(levels, ranks, ranks, ranks, ranks, range(pure+1)):
        index = (j, A, d, B, e, f)
        if sum(index) > 3 or A+d > t or B+e > u:
            continue
        v = global_terms[index] = variable("g", *index)
        caps = (b-j+1, t-A-d+1, t-A-d+1, u-B-e+1, u-B-e+1, q-1)
        for i, count in enumerate(index):
            if count:
                lower = list(index)
                lower[i] -= 1
                le(count*v, caps[i]*global_terms[tuple(lower)], "global divisors")
    eq(global_terms[(0,)*6], 1, "constant")

    def global_sum(weight):
        return sum((weight(*index)*v for index, v in global_terms.items()), Linear())

    # Separate bases at each support. The local flags are constants.
    terms = {}
    for k, l in supports:
        terms[k, l] = {}
        for j, d, e, f in product(levels, range(k+1), range(l+1), range(pure+1)):
            if j+d+e+f > 3:
                continue
            index = (j, d, e, f)
            v = terms[k, l][index] = variable("h", k, l, *index)
            for i, cap in ((1, k-d+1), (2, l-e+1), (3, q-1)):
                if index[i]:
                    lower = list(index)
                    lower[i] -= 1
                    le(index[i]*v, cap*terms[k, l][tuple(lower)], "local divisors")

    def local_sum(k, l, weight):
        return sum((weight(*index)*v for index, v in terms[k, l].items()), Linear())

    for j in levels:
        eq(sum(local_sum(k, l, lambda i, d, e, f: int(i == j)) for k, l in supports),
           global_sum(lambda i, A, d, B, e, f: int(i == j)), "total sizes")
        for a in range(1, 4-j):
            le(sum(local_sum(k, l, lambda i, d, e, f: int(i == j and d+e+f >= a))
                   for k, l in supports),
               global_sum(lambda i, A, d, B, e, f: int(i == j and d+e+f >= a)),
               "quotient by local degrees")

    for axis in (0, 1):
        le(sum(flip(k, l, axis) for k, l in supports),
           global_sum(lambda j, A, d, B, e, f: (d, e)[axis]), "global sign flips")
        le(sum(flip(k, l, axis) + up(k, l, axis) for k, l in supports),
           global_sum(lambda j, A, d, B, e, f: (A+d, B+e)[axis]), "global deletions")
    if pure:
        le(sum(total(*s) for s in supports),
           2*global_sum(lambda j, A, d, B, e, f: f), "compulsory global moves")

    for k, l in supports:
        n, c = total(k, l), critical(k, l)
        for j in levels:
            eq(local_sum(k, l, lambda i, d, e, f: int(i == j)),
               stats(k, l, lambda a, z, m: z[j]), "bit slices")
        eq(n, stats(k, l, lambda a, z, m: sum(a)), "size")
        for axis in (0, 1):
            v = flip(k, l, axis)
            le(v, local_sum(k, l, lambda j, d, e, f: (d, e)[axis]), "local flips")
            incoming = up(k-1, l, 0) if axis == 0 else up(k, l-1, 1)
            le((k, l)[axis]*n, 2*v+incoming, "missing flips")
        if pure:
            le(n, 2*local_sum(k, l, lambda j, d, e, f: f), "compulsory local moves")
        le(up(k, l, 0), (t-k)*(n-c), "no active disjoint star")
        high = t+u+pure
        low = k+l+pure
        le(c, stats(k, l, lambda a, z, m:
                    sum(v for i, v in enumerate(a) if low+i <= 5 <= k+u+pure+i)),
           "eligible critical rows")
        for i in range(b+1):
            if high+i < 5 or (high+i == 5 and k < t):
                le(stats(k, l, lambda a, z, m: a[i]), 0, "impossible degree")
            elif high+i == 5:
                le(stats(k, l, lambda a, z, m: a[i]), c, "necessarily critical")
        le(stats(k, l, lambda a, z, m:
                 sum(max(0, 6-low-i)*v for i, v in enumerate(a))),
           up(k, l, 0)+up(k, l, 1)+c, "minimum degree")

    if shape not in PAIRED:
        return rows

    # For disjoint pairs and squares take means over the two factors.
    def h(k, d, j):
        return terms[k, 0].get((j, d, 0, 0), Linear())

    for k in range(5-b, 6):
        i = 5-k
        r = t-k
        s = 3-r
        M = [variable("M", r, a) for a in range(s+1)]
        for a in range(s+1):
            for d in range(r+1):
                le(comb(r, d)*M[a], h(r, d, a), "forced faces")
            if a:
                le((s+1-a)*M[a-1], a*M[a], "face inclusions")

        for bit in (0, 1):
            if bit and not i:
                continue

            def counts(a, marked):
                return marked[i] if bit else (a[i],)

            threshold = {v for a, z, marked in cells for v in counts(a, marked) if v}
            factor = i if bit else 1
            base = i*M[s] if bit else M[0]
            for w in sorted(threshold):
                excess = stats(k, 0, lambda a, z, m: sum(max(0, v-w) for v in counts(a, m)))
                for cutoff in range(1, min(4-bit, k+1)+1):
                    tail = sum(h(k, d, bit) for d in range(cutoff, 4-bit))
                    initial = sum(comb(k, d) for d in range(cutoff))
                    le(factor*critical(k, 0), excess + w*(tail + initial*base),
                       "critical rows with marked bit" if bit else "critical rows")
    return rows


def verify(shape, proof, show=False):
    rows = system(shape)
    weights = {}
    for i, w in proof:
        if type(i) is not int or type(w) is not int or not (0 <= i < len(rows)) or w <= 0 or i in weights:
            raise ValueError("Invalid row index or multiplier")
        weights[i] = w
    aggregate = Linear()
    for i, (reason, row) in enumerate(rows):
        if show:
            print(i, weights.get(i, 0), reason, dict(row), "<= 0")
        if i in weights:
            aggregate += row * weights[i]
    if aggregate.get((), 0) <= 0 or any(c < 0 for c in aggregate.values()):
        raise ValueError(f"{shape} does not give a contradiction")
    return len(rows), len(weights), aggregate[()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", choices=SINGLE+PAIRED)
    args = parser.parse_args()
    proofs = json.loads(CERTIFICATES.read_text(encoding="utf-8"))
    if set(proofs) != set(SINGLE+PAIRED):
        raise ValueError("Missing or unexpected shapes")
    for shape in SINGLE+PAIRED:
        if not args.show or args.show == shape:
            n, used, constant = verify(shape, proofs[shape], bool(args.show))
            print(shape, "checked", used, "of", n, "rows, positive constant", constant)


if __name__ == "__main__":
    main()
