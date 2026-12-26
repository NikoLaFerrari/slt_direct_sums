#!/usr/bin/env python3
"""Check the posterior coupling and local curvature for coverage_entropy.tex.
Rational probability vectors. Comparisons involving logs and numerical roots
are diagnostics, with the tolerances specified below. No third-party packages.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod, log, fsum
from symmetric_assignment import saddle

def bit(x, j):
    return int(bool(x & (1 << j)))

def bern_product(probs):
    return {x: prod(z if bit(x, j) else 1-z for j, z in enumerate(probs))
            for x in range(1 << len(probs))}

def marginal(P, i):
    row = defaultdict(F)
    for t, u in P.items():
        row[t[i]] += u
    return dict(row)

def kl(P, R):
    return fsum(float(u)*log(float(u/R[t])) for t, u in P.items() if u)

def normalized(P):
    assert all(v >= 0 for v in P.values()) and sum(P.values()) == 1

def param(p, b, n):
    q = 1-p
    D = 1-b*q**n
    th = p*D/(D-b*p*q**n)
    assert th == (1-th)*p + th*p/D
    return D, th

def extend(P, i, n, b, ps, check=False):
    """Add one training row from a fresh draw of the test posterior."""
    r = len(ps)
    lam = []
    for p in ps:
        q = 1-p
        den = 1-b*q**(n-i+1)
        z = p*b*q**(n-i)/den
        assert p + q*z == p/den
        assert 0 < (n-i+1)*z <= 1
        lam.append(z)
    masks = bern_product(lam)
    by_uncovered = {}
    for u in range(1 << r):
        keep = defaultdict(F)
        for mask, w in masks.items():
            if w:
                keep[mask & u] += w
        by_uncovered[u] = keep
    def reveal(t):
        u = t[0]
        for x in t[1:]:
            u &= ~x
        return by_uncovered[u]
    joint = defaultdict(F)
    retained = defaultdict(F)
    for t, u in P.items():
        for z, w in reveal(t).items():
            joint[t[0], z] += u*w
            retained[z] += u*w
    posterior = defaultdict(dict)
    for (x, z), w in joint.items():
        assert x & z == z and w > 0
        posterior[z][x] = w / retained[z]
    for z, law in posterior.items():
        normalized(law)
        if check:
            ref = bern_product([F(1) if bit(z, j) else p for j, p in enumerate(ps)])
            assert law == {y: u for y, u in ref.items() if u}
    answer = defaultdict(F)
    for t, u in P.items():
        for z, w in reveal(t).items():
            for y, prob in posterior[z].items():
                answer[t+(y,)] += u*w*prob
    normalized(answer)
    assert marginal(answer, i) == marginal(P, 0)
    return dict(answer), dict(joint), dict(retained)

def direct_ref(n, b, ps, pi, i):
    """Independent derivation by summing out all unobserved training rows."""
    r = len(ps)
    par = bern_product(ps)
    D = [param(p, b, n)[0] for p in ps]
    ref = {}
    for t in product(range(1 << r), repeat=i+1):
        mass = pi[t[0]]*prod(par[y] for y in t[1:])
        u = t[0]
        for x in t[1:]:
            u &= ~x
        for j in range(r):
            if bit(t[0], j):
                mass /= D[j]
            if bit(u, j):
                mass *= 1-b*(1-ps[j])**(n-i)
        if mass:
            ref[t] = mass
    normalized(ref)
    return ref

def tilted_law(pi, strength, dims):
    """Parity perturbation on the first dims bits, preserving all marginals."""
    step = min(w for t, w in pi.items() if t < 2**dims) * strength
    mu = {}
    for t, w in pi.items():
        u = w + ((-1)**t.bit_count()*step if t < 2**dims else 0)
        if u:
            mu[t] = u
    normalized(mu)
    return mu

def check_couplings():
    cases = states = steps = 0
    for (r, n), m in product(((2, 2), (3, 2), (2, 3), (2, 4)), (2, 5, 0)):
        b = F(m-1, m) if m else F(1)
        ps = [F(1, 4), F(2, 5), F(4, 7)][:r]
        parms = [param(p, b, n) for p in ps]
        theta = [s for _, s in parms]
        pi = bern_product(theta)
        refs = [({(x,): w for x, w in pi.items()}, None, None)]
        for i in range(1, n+1):
            ref = extend(refs[-1][0], i, n, b, ps, True)
            assert ref[0] == direct_ref(n, b, ps, pi, i)
            refs.append(ref)
        for dims, strength in product(range(2, r+1), (F(-1), F(-1, 2), F(1, 2), F(1))):
            mu = tilted_law(pi, strength, dims)
            assert [sum(w*bit(x, j) for x, w in mu.items()) for j in range(r)] == theta
            T = kl(mu, pi)
            Q = {(x,): u for x, u in mu.items()}
            prev = T
            for i in range(1, n+1):
                Q, joint, z = extend(Q, i, n, b, ps)
                R, joint_ref, z_ref = refs[i]
                row_cost = kl(Q, R)
                joint_cost = kl(joint, joint_ref)
                assert row_cost <= prev + joint_cost-kl(z, z_ref) + 1e-10
                assert joint_cost <= T+(prev-T)/(n-i+1) + 1e-10
                prev = row_cost
                steps += 1
            cases += 1
            states += len(Q)
            assert all(marginal(Q, i) == mu for i in range(n+1))
            assert prev <= (1+n*(n+1)/2)*T + 1e-10
            if m == 0:
                for t in Q:
                    u = t[0]
                    for y in t[1:]:
                        u &= ~y
                    assert not u
            phi = fsum(float(s)*log(float(D)) + n*kl({1:s,0:1-s},{1:p,0:1-p})
                       for p, (D, s) in zip(ps, parms))
            def payoff(t, mass):
                u = t[0]
                for y in t[1:]:
                    u &= ~y
                a = 0. if m == 0 else -log(m)*u.bit_count()
                return float(mass)*(a-log(float(mass/prod(mu[y] for y in t))))
            score = fsum(payoff(t, mass) for t, mass in Q.items())
            assert abs(score - (phi+(n+1)*T-prev)) < 1e-10
    print("Rational couplings, steps and final support cells", cases, steps, states)
    print("Relative-entropy identities and bounds checked numerically to 1e-10")

def check_scalar():
    checked = 0
    for n, m in product(range(2, 12), (0, 2, 3, 7, 100)):
        q, theta, _, _, curvature, _ = saddle(n, m)
        b = 1-1/m if m else 1
        rho = (1-q)*b*q**n/(1-b*q**n)
        c = theta/(1-theta)
        assert 0 < rho < 1/n and 0 < c < 1
        for l in range(1, 51):
            t = (-c*rho)**l
            v = rho**l
            denom = 1+(n-1)*t-n*v*v
            lam = n*(2*v+(n-1)*t-(n+1)*v*v)/denom
            assert lam > 0 and denom > 0
            if l == 1:
                assert abs(lam-curvature*theta*(1-theta)) < 1e-11
            checked += 1
    print("Numerical Hessian entries", checked)

def check_weighted():
    count = 0
    for r in range(2, 9):
        for weights in ((1,)*r, tuple(range(1, r+1)), tuple(2**j for j in range(r))):
            mass = {x: prod(w for j, w in enumerate(weights) if bit(x, j))
                    for x in range(2**r)}
            e = [sum(w for x, w in mass.items() if x.bit_count() == k) for k in range(r+1)]
            for k in range(1, r):
                z = F(e[k-1], e[k])
                assert z <= F(e[k], e[k+1])
                prod_law = bern_product([z*w/(1+z*w) for w in weights])
                Z = sum(v for x, v in prod_law.items() if x.bit_count() == k)
                assert Z >= F(1, r+1)
                assert all(v/Z == F(mass[x], e[k]) for x, v in prod_law.items()
                           if x.bit_count() == k)
                count += 1
    print("Fixed-size rational product representations", count)

if __name__ == "__main__":
    check_couplings()
    check_scalar()
    check_weighted()
