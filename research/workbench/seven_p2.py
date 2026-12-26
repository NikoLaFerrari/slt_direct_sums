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

