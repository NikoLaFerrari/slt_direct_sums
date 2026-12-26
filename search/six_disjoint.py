"""Verify the obstruction for six disjoint positions and two constants.

The two partner alphabets need only satisfy (q1-1)(q2-1) <= 9.
All the variables count actual sets or basis terms and are nonnegative.
Use --show to display the inequalities with their integer multipliers.
"""
import argparse
import json
from itertools import product
from math import comb
from pathlib import Path

from sign_counts import Linear, variable


CERTIFICATE = Path(__file__).with_name("six_disjoint_certificate.json")


def system():
    rows = []

    def le(a, b, reason):
        row = Linear(a) - b
        if row:
            rows.append((reason, row))

    def eq(a, b, reason):
        le(a, b, reason)
        le(b, a, reason)

    supports = range(7)
    degrees = range(4)
    indices = [(a, d) for a, d in product(degrees, repeat=2) if a+d <= 3]

    def N(k):
        return variable("N", k) if k in supports else Linear()

    def C(k):
        return variable("C", k) if 3 <= k <= 5 else Linear()

    def X(k):
        return N(k) - C(k)

    def U(k):
        return (6-k)*N(k) - C(k)

    def I(k):
        return variable("I", k) if k else Linear()

    def L(k):
        return variable("L", k) if k else Linear()

    def M(k):
        return variable("M", k)

    def g(a, d):
        return variable("g", a, d)

    def h(k, d):
        return variable("h", k, d) if d <= k else Linear()

    for k in supports:
        le(C(k), N(k), "critical rows")
        eq(k*N(k)+L(k), 2*I(k)+U(k-1), "line incidences")
        eq(N(k), sum(h(k, d) for d in degrees), "local basis")
        le(I(k), sum(d*h(k, d) for d in degrees), "local flips")
        for d in range(1, min(3, k)+1):
            le(d*h(k, d), (k+1-d)*h(k, d-1), "local divisors")
        if 3 <= k <= 5:
            for c in range(1, 5):
                initial = sum(comb(k, d) for d in range(c))
                tail = sum(h(k, d) for d in range(c, 4))
                le(C(k), initial*M(k)+tail, "supports with a critical row")

    for a, d in indices:
        if a:
            le(a*g(a, d), (7-a-d)*g(a-1, d), "delete flag")
        if d:
            le(d*g(a, d), (7-a-d)*g(a, d-1), "delete sign")
    eq(g(0, 0), 1, "constant")
    eq(g(1, 0), 6, "flags")
    eq(g(0, 1), 6, "signs")
    eq(sum(N(k) for k in supports), sum(g(a, d) for a, d in indices), "global basis")
    le(sum(I(k)+U(k) for k in supports),
       sum((a+d)*g(a, d) for a, d in indices), "deletion losses")
    for c in range(1, 4):
        le(sum(h(k, d) for k in supports for d in range(c, 4)),
           sum(g(a, d) for a, d in indices if d >= c), "local degree quotient")
    le(X(3), L(4)+4*X(4), "three stars")

    # Group the six possible inactive positions by their marked subsets.
    groups = [(a, b, m) for a, b in product(range(2), repeat=2)
              for m in range(4-a-2*b)]
    Y, H, T, free = {}, {}, {}, {}
    for group in groups:
        a, b, m = group
        Y[group] = variable("Y", *group)
        cells = [(r, f) for r, f in indices if r <= m and f <= 5-m]
        for r, f in cells:
            v = H[group, r, f] = variable("H", *group, r, f)
            if r:
                le(r*v, (m+1-r)*H[group, r-1, f], "marked divisors")
            if f:
                le(f*v, (6-m-f)*H[group, r, f-1], "unmarked divisors")
        le(H[group, 0, 0], Y[group], "supports with one star")
        if a or m:
            le(Y[group], H[group, 0, 0], "required supports with one star")
        T[group] = sum(H[group, r, f] for r, f in cells)
        free[group] = sum(f*H[group, r, f] for r, f in cells)

    eq(sum(Y.values()), 6, "inactive positions")
    eq(M(5), sum(a*Y[a, b, m] for a, b, m in groups), "empty marks")
    le(M(4), sum(m*Y[a, b, m] for a, b, m in groups), "singleton marks")
    le(M(3), sum(b*Y[a, b, m] for a, b, m in groups), "two-element marks")
    for d in degrees:
        eq(h(5, d), sum(v for (_, r, f), v in H.items() if r+f == d), "degree split")
    le(C(5), sum(a*T[a, b, m] for a, b, m in groups), "critical with one star")
    incoming = sum(m*T[a, b, m] for a, b, m in groups)
    le(C(4), incoming, "lifting a singleton mark")
    le(C(4)+2*I(5), L(5)+incoming+2*sum(free.values()), "flips on marked positions")
    return rows


def verify(proof, show=False):
    rows = system()
    weights = {}
    for i, w in proof:
        if type(i) is not int or type(w) is not int or not (0 <= i < len(rows)) or w <= 0 or i in weights:
            raise ValueError("Invalid row index or multiplier")
        weights[i] = w
    total = Linear()
    for i, (reason, row) in enumerate(rows):
        if show:
            print(i, weights.get(i, 0), reason, dict(row), "<= 0")
        if i in weights:
            total += row * weights[i]
    if total.get((), 0) <= 0 or any(c < 0 for c in total.values()):
        raise ValueError("The indicated combination does not give a contradiction")
    return len(rows), len(weights), total[()]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true")
    args = parser.parse_args()
    proof = json.loads(CERTIFICATE.read_text(encoding="utf-8"))
    n, used, constant = verify(proof, args.show)
    print("checked", used, "of", n, "rows, positive constant", constant)
