"""Exact tests of the finite resampling proof. Python standard library only."""
from itertools import combinations


def subsets(x):
    y = x
    while y:
        yield y
        y = (y-1) & x
    yield 0


def parity_selections(n=4):
    # Distributions are integer weights with an implicit common denominator.
    edges = [e for e in range(1 << n) if e.bit_count() >= 2]
    all_bits = (1 << n)-1
    choices = {e: [all_bits ^ a for a in subsets(e) if a.bit_count() % 2]
               for e in edges}
    assert all(len(choices[e]) == 1 << (e.bit_count()-1) for e in edges)
    independent = 0
    for H in range(1 << len(edges)):
        graph = [e for i, e in enumerate(edges) if H >> i & 1]
        degree = [sum(e >> v & 1 for e in graph) for v in range(n)]
        delta = max(degree)
        q_den = 1 << (delta+1)
        law = {all_bits: 1}
        for e in graph:
            new = {}
            for keep in choices[e]:
                for mask, w in law.items():
                    new[mask & keep] = new.get(mask & keep, 0) + w
            law = new
        for v, d in enumerate(degree):
            new = {}
            denom = 1 << (delta+1-d)
            for mask, w in law.items():
                new[mask] = new.get(mask, 0) + w
                t = mask & ~(1 << v)
                new[t] = new.get(t, 0) + w*(denom-1)
            law = new
        mass = sum(law.values())
        for s in subsets(all_bits):
            k = s.bit_count()
            allowed = all(s & e != e for e in graph)
            # All inclusion probabilities on an independent set characterize
            # the full law of independent Bernoulli decisions there.
            incl = sum(w for m,w in law.items() if m & s == s)
            assert incl * q_den**k == (mass if allowed else 0)
            independent += allowed
            miss = sum(w for m,w in law.items() if not m & s)
            assert miss**(delta+1) * q_den**k <= mass**(delta+1)*(q_den-1)**k
    print(1 << len(edges), "hypergraphs and", independent, "independent sets checked")


def shrink_and_overlap(n=3):
    N = 1 << n
    # All pairs of indicator functions. For fixed M, score[M] is
    # 2^(2n) times the probability of hitting both families.
    shrinks = [(m,k) for m in range(N) for k in subsets(m)]
    families = [list(i for i in range(N) if s >> i & 1) for s in range(1 << N)]
    denoms = (2, 3, 4)
    for f in families:
        for h in families:
            counts = [0]*N
            for x in f:
                for y in h:
                    counts[x ^ y] += 1
            for i in range(n):
                for m in range(N):
                    if m >> i & 1:
                        counts[m] += counts[m ^ (1 << i)]
            score = [count << (n - m.bit_count()) for m, count in enumerate(counts)]
            assert all(score[k]**2 <= N*N*score[m] for m,k in shrinks)
            for d in denoms:
                joint = sum(z*(d-1)**(n-m.bit_count()) for m,z in enumerate(score))
                # joint / (N^2 d^n) >= (|f| |h| / N^2)^d
                assert joint * (N*N)**(d-1) >= (len(f)*len(h))**d * d**n
    print(len(families)**2*len(shrinks), "mask restrictions and",
          len(families)**2*len(denoms), "reverse bounds checked")


def agreement(n=4):
    # For each of the 64 graphs L precompute the largest E that agrees
    # on an edge of L with every member of F, simultaneously for all F.
    N = 1 << n
    full = (1 << N)-1
    edges = [(1 << i) | (1 << j) for i,j in combinations(range(n), 2)]
    def maximum_sizes(L):
        agree = [sum(1 << y for y in range(N) if any(
                    e & (x ^ y) == 0 for i,e in enumerate(edges) if L >> i & 1))
                 for x in range(N)]
        allowed = [full]
        for x in range(N):
            allowed += [mask & agree[x] for mask in allowed]
        return bytes(mask.bit_count() for mask in allowed)
    sizes = [maximum_sizes(h) for h in range(1 << len(edges))]
    cases = 0
    for H in range(1,1 << len(edges)):
        # Characterization of forest by all induced subgraphs.
        if any(sum(s & e == e for i,e in enumerate(edges) if H >> i & 1)
               >= s.bit_count() for s in range(1,N)):
            continue
        tests = {tuple(subsets(H)), tuple(1 << i for i in range(len(edges)) if H >> i & 1)}
        for L in subsets(H):
            if L < (H ^ L):
                tests.add((L,H ^ L))
        for test in tests:
            eps_num = max(sum(t >> i & 1 for t in test) for i in range(len(edges)))
            m = len(test)
            for s, vals in enumerate(zip(*(sizes[t] for t in test))):
                a, b = s.bit_count(), sum(vals)
                # With a whole forest available the error is zero.
                assert a*b*m <= eps_num*(N-a)*(m*N-b)
            cases += 1 << N
    print(cases, "forest agreement instances checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    parity_selections()
    shrink_and_overlap()
    agreement()
    print("All finite checks passed.")
