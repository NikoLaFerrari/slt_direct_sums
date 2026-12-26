#!/usr/bin/env python3
"""Finite arithmetic and assignment checks for Three candidates after one example.

Run with python3 -B search/three_candidates.py. Only the standard library
is required. All numeric comparisons use integers or fractions.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def earlier_demands():
    pairs = list(combinations(range(3), 2))
    N = 0
    # Common earlier weight v and three earlier pair weights in tenths.
    for v in range(11):
        for weights in product(range(v, 11), repeat=3):
            for threshold in (6, 8, 9, 10):
                selected = [k for k in range(3) if weights[k] >= threshold]
                for bits in range(8):
                    U = [i for i in range(3) if bits >> i & 1]
                    pairset = [k for k, (i, j) in enumerate(pairs)
                               if i in U and j in U]
                    demand = sum(weights[k]-v for k in pairset)
                    demand += v*max(0, len(U)-1)
                    if len(selected) == 3:
                        base = max(0, len(U)-1)
                    else:
                        base = len(set(selected).intersection(pairset))
                    assert demand >= threshold*base
                    assert demand <= 15*max(0, len(U)-1)
                    N += 1
    print("Earlier triple subsets and cutoffs:", N)


def check_caps(W, c):
    assert min(c) >= 0 and sum(c) >= W
    assert min(x+y for x, y in combinations(c, 2)) >= 1


def reductions():
    C, B = Q(159, 100), Q(141, 100)
    assert 4*(Q(2, 9) + Q(2, 1000)) < 1
    assert 75**2 < 4*20*72
    assert 2*C > 3 and B + C == 3
    assert Q(23, 9) + Q(1, 1000) + Q(3, 400) < 1+C
    assert C+Q(1, 5) < Q(9, 5)-Q(1, 200)
    N = 0
    for i in range(301):
        W = Q(i, 100)
        a, b = max(1, min(C, W-1)), max(1, W-C)
        assert a <= C and b <= B
        assert (a == 1 or a <= W-1) and (b == 1 or b <= W-1)
        for j in range(21):
            y = b*Q(j, 20)
            check_caps(W, (a, y, b-y))
            N += 1
        check_caps(W, (0, max(1, W/2), max(1, W/2)))
        N += 1
    print("Reduced triple capacities and lifts:", N)

    N = 0
    for d in (Q(9, 5), Q(19, 10), Q(2)):
        for q in (Q(4, 5), d/2-Q(1, 1000)):
            limit = max(2*q, d-Q(1, 200))
            goal = (limit+d)/2
            for i in range(61):
                W = Q(i, 20)
                for a in {1, max(1, W-C), max(1, W/2), max(1, min(C, W-1))}:
                    assert 1-q + a <= goal and q <= goal/2
                    for j in range(61):
                        W2 = Q(j, 20)
                        if W+W2 > 25*d/9+Q(1, 1000):
                            continue
                        b = max(1, W2-C)
                        outer = max(0, b-goal/2)
                        assert a+outer <= goal and 2*(b-outer) <= goal
                        N += 1
    print("Feasible path ends with allowable adjacent totals:", N)


def move(length, destination):
    # Initially miss vertex i on the edge (i-1,i). Relocate the miss at 0.
    ans = list(range(length))
    i = 0
    while i != destination:
        ans[i] = (i-1) % length
        i = ans[i]
    return ans


def orientation_tests():
    N = 0
    for L in range(6, 44, 2):
        paths = [move(L, v) for v in range(1, L)]
        for assignment in paths:
            assert all(x in ((i-1) % L, i) for i, x in enumerate(assignment))
            assert Counter(assignment)[0] == 0
        assert Counter(x for path in paths for x in path) == {
            i: L for i in range(1, L)}
        half = L//2
        big = Counter(move(L, half))
        assert big[half] == 2 and big[0] == 0
        residual = Counter()
        for j in range(1, half):
            charges = []
            for start in (0, half):
                for i in range(1, half+1):
                    charges.append(start+i-int(i > j))
            assert len(charges) == L and not {0, half}.intersection(charges)
            assert max(Counter(charges).values()) == 2
            residual.update(charges)
        for u in (Q(51, 100), Q(11, 20), Q(2, 3), Q(3, 4), Q(25, 26)):
            for i in range(L):
                cost = u*big[i]+(1-u)*residual[i]/(half-1)
                if i == 0:
                    assert cost == 0
                elif i == half:
                    assert cost == 2*u
                else:
                    assert cost == u+(1-u)*L/(L-2)
                    if u >= Q(3, 4):
                        assert cost <= 2*u
                N += 1
    print("Charges on even cycles, including opposite vertices:", N)


def triple_tests():
    N = 0
    for p, alpha, x, n in product((Q(1, 1024), Q(1, 9999)),
                                   (Q(1, 101), Q(1, 6), Q(3, 10)),
                                   (Q(1, 2**k) for k in (3, 9, 17)),
                                   (1, 2, 3, 8, 19, 57)):
        c = p*(1-x)
        s = p*(1-alpha*x)
        w = s-c
        V = c**n
        T = s**n - V
        block = 1-c-3*w
        A = (1-s)*s**n - (1-c)*V/3
        assert V*(w + 2*block/3) + T*(1-s) == A
        z = Q(1, 4) - w*V/(4*(1-s)*T)
        assert 0 <= z <= Q(1, 4)
        leaf = V*(w + block) + T*(1-s)*2*(1-z)
        center = V*(w + block/2) + T*(1-s)*(Q(1, 2)+z)
        assert leaf == 2*center == 3*A/2
        assert 0 < A <= (1-p)*p**n
        assert 3*(V*(2*(1-c)-3*w)+3*T*(1-s)) == 6*leaf
        N += 1
    print("Exact risks of a triple and a triangle of triples:", N)


def endpoints():
    N = 0
    for i in range(501, 1000):
        ell = Q(i, 1000)
        u = 1/(2*ell)
        k = 1 + (1//(1-u))
        assert 1-Q(1, k) >= u
        if ell <= Q(2, 3):
            top = min(1, 9*ell/(3+4*ell))
            for h in (3*ell/2, top):
                P = h*(u+Q(2, 3))
                assert 1 < P <= Q(3, 2)
                assert P <= u+Q(2, 3) <= 2*u
                assert h/ell < Q(9, 5)
                assert max(2-u, u+Q(2, 3)) == u+Q(2, 3)
                N += 1
    assert Q(117, 127)/Q(13, 25) == Q(225, 127)
    print("Admissible endpoints at a varying coefficient:", N)


def new_paths():
    # Test the general path extension, including the boundary q=3/4.
    N = 0
    for d in (Q(7, 4), Q(9, 5), Q(63, 32), Q(199, 100), Q(2)):
        C, B = d-Q(1, 4), Q(13, 4)-d
        E = 4*d/7
        assert Q(5, 4) <= B <= Q(3, 2) <= C <= Q(7, 4)
        assert 5*E-1-C <= 3*d/2-Q(1, 28)
        for q in (d-E, d/2-Q(1, 1000)):
            lower = max(2*q, d-Q(1, 200))
            if q > Q(3, 4):
                lower = max(lower, d-q+Q(3, 4))
            target = (lower+d)/2
            assert q < target/2
            if q == Q(3, 4):
                assert E == 1 and B < target-1+target/2
                assert 1-q <= target-1 and q <= target/2
            else:
                assert C + 1-q < target
            if E >= Q(9, 8):
                assert B-target/2 < Q(31, 100)
                assert 1-q < Q(31, 100)
                assert B + Q(62, 100) < target
            for i in range(61):
                W = Q(i, 20)
                costs = {1, max(1, W-C), max(1, W/2), max(1, min(C, W-1))}
                for a in costs:
                    assert a <= C and (a <= 1 or a <= W-1)
                    for j in range(61):
                        W2 = Q(j, 20)
                        if W+W2 > 5*E + Q(1, 1000):
                            continue
                        b = max(1, W2-C)
                        assert max(0, b-target/2) + a <= target
                        N += 1
    print("Refined path and branch charge comparisons:", N)


def branch_counts():
    N = 0
    for t in range(61):
        for s in range(t % 2, 61, 2):
            if t+s == 0:
                continue
            for z in range(t+1):
                b = t-z
                paths = (2*b+t+3*s)//2
                # A slightly weakened size bound allows for the o(1) term.
                min_v = (349*(t+s)+99)//100
                max_deficit = 2*paths - (min_v-b)
                assert max_deficit < t-2*z
                N += 1
    print("Possible branch counts and strict deficit estimates:", N)


def clique_laws():
    total_laws = total_masks = 0
    for t, k in [(7, 1), (8, 1), (9, 1), (10, 1), (13, 2), (16, 2)]:
        marks = [i for i in range(t) if 2*k*(i+1)//t > 2*k*i//t]
        assert len(marks) == 2*k
        assert all((i+1) % t not in marks for i in marks)
        edges = [(i, (i+1) % t) for i in range(t)]
        edges += list(zip(marks[::2], marks[1::2]))
        edge_masks = [(1 << a) + (1 << b) for a, b in edges]
        for W in range(1, 1 << t):
            num = sum(W & e == e for e in edge_masks)
            assert num*t <= (t+k)*W.bit_count()
            total_laws += 1
        x = 2-Q(t, t+k)
        bound = 3*(2-x)/(5-3*x)
        assert Q(3*t, 2*t-k) == bound
        if t > 10:
            continue
        triples = [0]*t
        for bit, (i, j) in enumerate(edges):
            triples[i] |= 1 << bit
            triples[j] |= 1 << bit
        size = len(edges)
        for i in range(t):
            if triples[i].bit_count() < 3:
                triples[i] |= 1 << size
                size += 1
        assert size == 2*t-k and all(M.bit_count() == 3 for M in triples)
        assert all((A & B).bit_count() <= 1 for A, B in combinations(triples, 2))
        baseline_tight = peak_tight = False
        for U in range(1, 1 << size):
            u = U.bit_count()
            cuts = [(U & M).bit_count() for M in triples]
            a, b = cuts.count(2), cuts.count(3)
            assert (a+2*b)*(t+k) <= (t+2*k)*u
            assert (a+3*b)*size <= 3*t*u
            baseline_tight |= (a+2*b)*(t+k) == (t+2*k)*u
            peak_tight |= (a+3*b)*size == 3*t*u
            total_masks += 1
        assert baseline_tight and peak_tight
    print("Cycle and matching subsets:", total_laws)
    print("Subsets in the associated triple families:", total_masks)


def star_repairs():
    # Integers in thousandths. Each root has one incident atomic edge to
    # a distinct outside target. Check all subsets both before and after
    # redirecting the residual misses away from a tight set.
    total = 0
    for m, W, d, q in [(4, 3000, 1750, 875), (5, 2500, 1760, 880),
                       (5, 2480, 1780, 890)]:
        roots = (1 << m) - 2
        all_core = (1 << m) - 1
        contacts = [(1 << i, 1 << (m+i-1)) for i in range(1, m)]
        ordinary = [(7, W), (9, 1000)] if m == 4 else [(7, W), (25, W)]

        def demand(U):
            loss = 0
            for T, weight in ordinary:
                size = (U & T).bit_count()
                loss += weight if size == 3 else 1000 if size == 2 else 0
            return loss

        bad = []
        for U in range(1, 1 << (2*m-1)):
            orig = (U & roots).bit_count()*1000
            new = sum(q*bool(a & U)+(1000-q)*bool(b & U) for a, b in contacts)
            k = sum((not a & U) and bool(b & U) for a, b in contacts)
            atomic = sum(bool(a & U) and bool(b & U) for a, b in contacts)
            delta = U.bit_count()*1000-demand(U)
            assert delta >= atomic*1000
            if k:
                assert delta >= 750*k
            if orig+demand(U) >= d*U.bit_count():
                bad.append(U)
            assert new+demand(U) < d*U.bit_count()
            total += 1
        assert bad == [all_core], bad
    print("Subset and transfer tests on tight stars:", total)


def four_targets():
    N = 0
    for i in range(889, 1000):
        u = Q(i, 1000)
        first = 3*(1+u)/4
        second = 1+3*u/4
        assert 2-u < first < second < 2*u
        for W, target in [(2, first), (3, second)]:
            for U in range(1, 16):
                # v is bit 0, the three marked roots are bits 1,2,3.
                k = (U & 7).bit_count()
                loss = W if k == 3 else int(k == 2)
                loss += int(U & 9 == 9)
                assert loss <= U.bit_count()
                value = (loss+u*(U & 14).bit_count())/U.bit_count()
                assert value <= target
                if U == 15:
                    assert value == target
                N += 1
    print("Subsets in the four-target construction:", N)


def boundary():
    N = 0
    for i in range(386, 441):
        ell = Q(i, 770)
        h1 = 9*ell/(3+4*ell)
        h2 = 18*(1-ell)/(5*(5-6*ell))
        assert (h1 < h2) == (ell > Q(6, 11))
        assert (h1 == h2) == (ell == Q(6, 11))
        assert max(h1, h2) < 9*ell/5
        for j in range(101):
            E = 1+(2*ell-1)*j/100
            P = 3*(2-E)/(5-3*E)
            F = E/(2*ell)+Q(2, 3)
            assert P/F <= max(h1, h2)
            if j < 100 and ell > Q(6, 11):
                assert P/F < h2
            N += 1
    assert h2 == Q(54, 55)
    assert Q(48, 49) < h2
    assert Q(7, 8)+Q(3, 4)*Q(7, 8) == Q(49, 32)
    assert 4*Q(1, 4) == 1
    for m in range(3, 1000):
        count = m-m//3
        assert 4*count <= 3*m or m == 5
        assert (4*count == 3*m) == (m in {4, 8})
        if m >= 9:
            assert 11*count <= 8*m
    print("Boundary quotients and endpoint comparisons:", N)



if __name__ == "__main__":
    earlier_demands()
    reductions()
    orientation_tests()
    triple_tests()
    endpoints()
    new_paths()
    branch_counts()
    clique_laws()
    star_repairs()
    four_targets()
    boundary()
    print("All checks passed.")

