"""Verify the obstruction on seven disjoint positions and an arbitrary eighth.

Python 3.10+ and the standard library only.  The integer weights live alongside
this file.  Pass --show to display the weighted inequalities, or --all-masks
to omit the four-bit symmetry reduction.
"""
import argparse
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path


DIRECTIONS = range(4)
ALL = (1 << 16) - 1
LOW = [sum(1 << x for x in range(16) if not x & (1 << i)) for i in DIRECTIONS]


def flip(mask, i):
    shift = 1 << i
    return ((mask & LOW[i]) << shift) | ((mask & ~LOW[i]) >> shift)


def submasks(mask):
    original = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & original


def edges(mask):
    return sum((mask & flip(mask, i)).bit_count() for i in DIRECTIONS) // 2


def shadow(mask):
    return sum(1 << i for i in DIRECTIONS if mask | flip(mask, i) == ALL)


def representatives(all_masks):
    """Translations and permutations of the binary coordinates."""
    if all_masks:
        yield from range(1, ALL)
        return
    seen = set()
    for mask in range(1, ALL):
        if mask in seen:
            continue
        yield mask
        for perm in permutations(DIRECTIONS):
            bits = [sum(1 << perm[i] for i in DIRECTIONS if x & (1 << i))
                    for x in range(16) if mask & (1 << x)]
            for offset in range(16):
                seen.add(sum(1 << (x ^ offset) for x in bits))


def survives(mask, faces):
    """Test the signs plus the designated complete one-star faces."""
    while mask:
        faces &= shadow(mask)
        old = mask
        for i in DIRECTIONS:
            if not faces & (1 << i):
                mask &= flip(mask, i)
        if mask == old:
            return True
    return False


def incoming(mask):
    """Largest number of incoming lifts that avoid a four-position core."""
    best = -1
    for faces in submasks(shadow(mask)):
        if faces.bit_count() > best and not survives(mask, faces):
            best = faces.bit_count()
    if best < 0:
        raise ValueError("Full sign cube")
    return best


@lru_cache(maxsize=None)
def retained(mask):
    """Maximum number of edges internal to a partition into VC <= 2 sets."""
    if not shadow(mask):
        return edges(mask)
    root = mask & -mask
    return max(edges(part | root) + retained(mask ^ (part | root))
               for part in submasks(mask ^ root) if not shadow(part | root))


def expand(mask, free):
    other = mask
    for i in free:
        other |= flip(mask, i)
    return other


def common_pair_test(mask, free):
    """A component and its neighbors share a pair of exceptional labels."""
    while mask:
        part = mask & -mask
        while True:
            enlarged = expand(part, free)
            if enlarged & mask == part:
                break
            part = enlarged & mask
        if shadow(enlarged):
            return False
        mask ^= part
    return True


def four_bits(all_masks=False):
    """Test inequality (local). Start with zero cost for all unknown cuts."""
    shapes = tests = candidates = refinements = tight = 0
    for mask in representatives(all_masks):
        shapes += 1
        n = mask.bit_count()
        edge = edges(mask)
        j = incoming(mask)
        delta = 17*n - 31 - 2*edge - 33*j
        # Unmarked, so no outgoing lifts and no all-critical words.
        if delta + 21*(edge == 0) < 0:
            raise ValueError(("unmarked", mask))
        for forced in range(16):
            tests += 1
            free = [i for i in DIRECTIONS if not forced & (1 << i)]
            z = forced.bit_count()
            allowed = mask
            for i in free:
                allowed &= flip(mask, i)
            fixed = delta + 54 + 33*z + 168*(z == 4)
            bound = allowed.bit_count()
            if fixed > 24*bound:
                continue
            for q in submasks(allowed):
                size = q.bit_count()
                if size > bound or fixed > 24*size:
                    continue
                candidates += 1
                if z == 2:
                    # Keep exactly the words on complete free squares.
                    squares = q
                    for i in free:
                        squares &= flip(squares, i)
                    if any(squares & flip(squares, i) for i in DIRECTIONS if i not in free):
                        continue
                if not common_pair_test(q, free):
                    continue
                layer = expand(q, free)
                missing = sum((layer & ~flip(mask, i)).bit_count() for i in DIRECTIONS)
                gap = fixed - 24*size + 2*missing
                if gap <= 0:
                    refinements += 1
                    gap += 2*(edges(layer) - retained(layer))
                if gap < 0:
                    raise ValueError(("marked", mask, forced, q, j, gap))
                tight += int(gap == 0)
    print(f"{shapes} masks, {tests} choices of forced directions, "
          f"{candidates} subsets to test, {refinements} partition checks, "
          f"{tight} marked equalities")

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


WEIGHTS = Path(__file__).with_name("seven_disjoint_weights.json")


def system():
    """Each returned linear expression must be nonpositive."""
    rows = []
    sizes = range(8)

    def le(a, b, label):
        row = Sum(a) - b
        if row:
            rows.append((label, row))

    def eq(a, b, label):
        le(a, b, label)
        le(b, a, label)

    def counts(name, domain=sizes):
        return {k: var(name, k) if k in domain else Sum() for k in range(-1, 8)}

    m, p, D, A = (counts(name) for name in ("m", "p", "D", "A"))
    I, e, J = (counts(name, range(1, 8)) for name in ("I", "e", "J"))
    U, u, V = (counts(name, range(7)) for name in ("U", "u", "V"))
    C, M = (counts(name, (4, 5)) for name in ("C", "M"))
    N = {k: p[k]+D[k] for k in sizes}
    W = {k: A[k]+D[k] for k in sizes}

    for k in sizes:
        if k < 4:
            eq(m[k], m[7-k], "complement")
        le(A[k], D[k], "extra labels")
        le(A[k], p[k], "multiple labels")
        le(m[k], p[k], "supports")
        le(I[k], e[k]+J[k], "intersections")
        le(I[k], 3*(N[k]-m[k]), "edges at fixed label")
        le(k*N[k], 2*I[k]+U[k-1], "required moves")
        le(k*p[k], 2*e[k]+u[k-1], "projected moves")
        le(k*A[k], 2*e[k]+V[k-1], "multiple moves")
        le((6-k)*(p[k]-A[k]) - (C[5] if k == 5 else 0), u[k]-V[k],
           "single label")
        le((5-k)*W[k] - (C[4] if k == 4 else 0), U[k]-u[k]+V[k],
           "several labels")
        le((5-k)*A[k] - (C[4] if k == 4 else 0), V[k], "union of moves")
        le(V[k], u[k], "inclusion")
        le(u[k], U[k], "inclusion")
        if k in (4, 5):
            le(C[k], W[k] if k == 4 else p[k]-A[k], "critical type")
            le(C[k], N[k]-m[k]+M[k], "unmarked support")
            le(M[k], m[k], "marked supports")
            le(M[k], C[k], "marked rows")

    for t in (0, 1):
        rank = 3-t
        pairs = [(a, d) for a in range(rank+1) for d in range(rank+1-a)]

        def g(a, d):
            return var("g", t, a, d)

        def h(k, d):
            return var("h", t, k, d)

        size = D if t else p
        edge = J if t else e
        if t == 0:
            eq(g(0, 0), 1, "constant")
        for a, d in pairs:
            if a:
                le(a*g(a, d), (8-a-d)*g(a-1, d), "flag divisors")
            if d:
                le(d*g(a, d), (8-a-d)*g(a, d-1), "sign divisors")
        for k in sizes:
            top = min(k, rank)
            if t == 0:
                eq(h(k, 0), m[k], "local constant")
            eq(size[k], sum(h(k, d) for d in range(top+1)), "local count")
            le(edge[k], sum(d*h(k, d) for d in range(top+1)), "local edges")
            for d in range(1, top+1):
                le(d*h(k, d), (k+1-d)*h(k, d-1), "local divisors")
        eq(sum(g(a, d) for a, d in pairs), sum(size.values()), "global count")
        le(sum(edge.values()), sum(d*g(a, d) for a, d in pairs), "global edges")
        cost = sum(I[k]+U[k]-e[k]-u[k] if t else e[k]+u[k] for k in sizes)
        le(cost, sum((a+d)*g(a, d) for a, d in pairs), "deletion")
        for b in range(1, rank+1):
            le(sum(h(k, d) for k in sizes for d in range(b, min(k, rank)+1)),
               sum(g(a, d) for a, d in pairs if d >= b), "quotient")

    le(12*M[4], e[3], "full triple")
    le(8*M[4], p[3], "triple words")
    le(4*M[5], A[2], "two-label square")
    le(4*M[5], e[2], "square edges")
    le(4*M[5], J[2], "common labels on squares")
    le(40*M[5], U[2]+8*p[5]-4*C[5]-8*(m[5]-M[5]), "five signs")
    le(2*N[4]-W[4]-C[4]+m[4]-M[4], U[4]+e[3]-12*M[4], "no opposite flip")
    le(31*m[4]+2*e[4]+24*(C[4]-D[4]),
       17*p[4]+54*M[4]+21*(U[3]-3*N[3]+W[3])+2*(V[3]+4*(D[4]-A[4])),
       "four signs")
    return rows


def show(row):
    return " ".join(f"{weight:+d}" + (" " + "_".join(map(str, key)) if key else "")
                    for key, weight in sorted(row.items()))


def verify(weights, verbose=False):
    rows = system()
    total = Sum()
    seen = set()
    for i, multiplier in weights:
        if type(i) is not int or i in seen or not 0 <= i < len(rows):
            raise ValueError(f"Invalid inequality index {i}")
        if type(multiplier) is not int or multiplier <= 0:
            raise ValueError(f"Invalid weight on inequality {i}")
        seen.add(i)
        label, row = rows[i]
        total += multiplier*row
        if verbose:
            print(f"{i:3} {label:27} {multiplier} ( {show(row)} ) <= 0")
    if total.get((), 0) <= 0 or any(v < 0 for v in total.values()):
        raise ValueError(f"No contradiction: {show(total)}")
    if verbose:
        print(f"Sum: {show(total)} <= 0")
    print(f"{len(seen)} of {len(rows)} inequalities, "
          f"constant {total[()]}, all coefficients nonnegative")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-masks", action="store_true")
    parser.add_argument("--show", action="store_true")
    options = parser.parse_args()
    four_bits(options.all_masks)
    verify(json.loads(WEIGHTS.read_text()), options.show)

