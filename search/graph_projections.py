"""Finite checks for Projections and unequal graph dimensions.

Python 3.10+ standard library. Run with assertions enabled.
Integers encode words by position and families by word.
"""
from functools import lru_cache
from fractions import Fraction
from math import comb
from random import Random


@lru_cache(maxsize=16384)
def subs(x):
    answer = []
    y = x
    while y:
        answer.append(y)
        y = (y-1) & x
    return tuple(answer) + (0,)


def bits(x):
    while x:
        i = x & -x
        yield i
        x -= i


def members(b):
    return [i.bit_length() - 1 for i in bits(b)]


def family(words):
    return sum(1 << x for x in set(words))


def expand(b, r):
    return family((y & ~r) | t for y in members(b) for t in subs(r))


def make_expansions(n):
    # Table of the cube over one word, subsequently used for unions.
    return [[expand(1 << y, r) for y in range(1 << n)]
            for r in range(1 << n)]


def unite(cubes, b):
    answer = 0
    for y in members(b):
        answer |= cubes[y]
    return answer


def all_families(n):
    return range(1, 1 << (1 << n))


@lru_cache(maxsize=100000)
def g(n, d):
    return sum(comb(n, i) for i in range(d+1))


def check_fibers(n):
    count = 0
    for b in all_families(n):
        c = members(b)
        # Include every size in the same downward-closed test, even the empty mask.
        exact = [[0]*(n+1) for _ in range(n+1)]
        for j in range(1 << n):
            d = max((j & y).bit_count() for y in c)
            exact[j.bit_count()][d] += 1
        joint = [0]*(n+1)
        for ell in range(n+1):
            num = 0
            for d in range(n+1):
                num += exact[ell][d]
                joint[d] += num
                assert len(c)*joint[d] <= (1 << n)*g(n,d)
                count += 1
    return count


def check_repair(n):
    # Check every fixed X on every R, with counts before normalization.
    size = 1 << n
    full = size - 1
    tables = make_expansions(n)
    upper = [family(t for t in range(size) if t & x == x) for x in range(size)]
    count = 0
    for b in all_families(n):
        e = [unite(cubes, b) for cubes in tables]
        repairs = [upper[x] & e[x] for x in range(size)]
        for r in range(size):
            delta = [0]*size
            for k in range(1, size):
                i = k & -k
                delta[k] = delta[k-i] + (e[r | i] & ~e[r]).bit_count()
            for x in range(size):
                k = x & ~r
                hits = (repairs[x] & ~e[r]).bit_count()
                assert k or not hits
                assert k.bit_count()*hits <= delta[k]
                count += 1
        r = 0
        start = size - b.bit_count()
        best = Fraction(1)
        for s in range(1, n+1):
            left = size - e[r].bit_count()
            if not left:
                break
            i = max(bits(full ^ r), key=lambda h: e[r | h].bit_count())
            gain = Fraction((e[r | i] & ~e[r]).bit_count(), left)
            best = min(best, gain)
            r |= i
            assert start*(1-best)**s >= size - e[r].bit_count()
    return count


def check_overlap(n, families):
    # For every R, Q and admissible pair Y, J, compare the gain
    # computed directly with the fiber expression given W = Q union J.
    full = (1 << n)-1
    tables = make_expansions(n)
    cases = overlap = totals = 0
    for b in families:
        words = members(b)
        dim = max(s.bit_count() for s in shattered(n, words))
        e = [unite(cubes, b) for cubes in tables]
        for r in range(full):
            # For this R, count (Q,Y,J) directly. Do not group them by fiber.
            counts = {}
            for q in subs(full ^ r):
                if not q:
                    continue
                q_and_r = q | r
                for y in members(e[r]):
                    free = full & ~r & ~y
                    for j in subs(free):
                        gain = max(i.bit_count() for i in subs(j)
                                   if (e[q_and_r] >> (y | i)) & 1)
                        w = q | j
                        c = [z & w for z in words if not ((z ^ y) & ~(w | r))]
                        assert y & w in c
                        other = (q & j).bit_count() + max((z & j & ~q).bit_count() for z in c)
                        assert other == gain
                        assert max((z & j).bit_count() for z in c) <= gain
                        cases += 1
                        overlap += bool(j & q)
                        key = (q.bit_count(), j.bit_count(), gain)
                        counts[key] = counts.get(key, 0) + 1
            N = n - r.bit_count()
            for t in range(1,N+1):
                for a in range(n+1):
                    coeff = comb(N+a,t+a)
                    assert coeff == sum(comb(N,t+u)*comb(a,u) for u in range(a+1))
                    assert coeff*comb(t+a,a) == comb(N,t)*comb(N+a,a)
                    free_count = max(N-t-a,0)
                    prefix = (1 << (n-free_count))*g(free_count,dim)
                    num = 0
                    for d in range(a+1):
                        num += sum(counts.get((t,ell,d),0) for ell in range(a+1))
                        assert num <= coeff*prefix*g(t+a,d)
                        totals += 1
    return cases, overlap, totals


def shattered(n, rows):
    return [s for s in range(1 << n) if len({s & x for x in rows}) == 1 << s.bit_count()]


def check_traces(n):
    """Check the intermediate bound before averaging for all first families.

    For fixed second word Y, all residuals D form a trace of the first
    family restricted to a hereditary family of allowable differences.
    Enumerate all possible hereditary restrictions, including the empty one.
    """
    full = (1 << n)-1
    ideals = [set()]
    for b in all_families(n):
        rows = set(members(b))
        if all((t ^ i) in rows for t in rows for i in bits(t)):
            ideals.append(rows)
    cases = 0
    for b in all_families(n):
        rows = members(b)
        a = max(s.bit_count() for s in shattered(n, rows))
        for free in range(full+1):
            trace = {x & free for x in rows}
            for h in ideals:
                usable = {d for d in h if not (d & ~free)}
                z = trace & usable
                j = set(shattered(n, z))
                assert j <= usable
                assert len(z) <= len(j) <= sum(u.bit_count() <= a for u in usable)
                cases += 1
    return cases


def check_growth(n):
    # Test the growth path on each fixed covering pair X, V.
    full = (1 << n)-1
    tables = make_expansions(n)
    cases = 0
    for b in all_families(n):
        e = [unite(cubes, b) for cubes in tables]
        for v in members(b):
            for x in range(full+1):
                target = x | v
                choices = [v | d for d in subs(target & ~v)]
                y = [max((z for z in choices if bk >> z & 1), key=int.bit_count) for bk in e]
                for r in range(full):
                    assert target == (x | y[r]) and not (target & r & ~y[r])
                    for j in bits(full ^ r):
                        new = r | j
                        gain = y[new].bit_count() - y[r].bit_count()
                        assert gain >= 0
                        for i in subs(target & ~y[r]):
                            if (e[new] >> (y[r] | i)) & 1:
                                assert i.bit_count() <= gain
                        cases += 1
                assert y[full].bit_count()-y[0].bit_count() <= x.bit_count()
    return cases


def upper_tests(n, a, b):
    # The first failed length suffices by restriction. Fraction arithmetic.
    # Return the witness step or -1 for no failure.
    z = Fraction(1, g(n, a))
    sparse = greedy = -1
    for s in range(n-b):
        p = Fraction(g(n-s, b), 1 << (n-s))
        if z > p and greedy < 0:
            greedy = s
        if g(s, a) > p*g(n, a) and sparse < 0:
            sparse = s
        if s == 0:
            basic = 0 if z > p else -1
        if greedy >= 0 and sparse >= 0:
            break
        if greedy < 0:
            z += (1-z)/(g(n-s, a)-1)
    return basic, greedy, sparse


def rows_for_paper():
    for a, b in ((2, 2), (2, 20), (2, 100), (2, 200), (3, 100)):
        values = [None]*3
        first = 2*b
        upper = 10*b+1
        while first+1 < upper:
            n = (first+upper)//2
            if (1 << n) > g(n, a)*g(n, b):
                upper = n
            else:
                first = n
        values[0] = (first, 0)
        # Find certified exclusions close to the ordinary counting bound.
        # Only the final positive tests are used by the paper.
        for mode in (1, 2):
            lo = 2*b
            hi = upper
            while lo+1 < hi:
                mid = (lo+hi)//2
                if upper_tests(mid, a, b)[mode] < 0:
                    lo = mid
                else:
                    hi = mid
            assert upper_tests(hi, a, b)[mode] >= 0
            values[mode] = (hi-1, upper_tests(hi, a, b)[mode])
        for i, (n, s) in enumerate(values):
            assert upper_tests(n+1, a, b)[i] == s
        print("upper bounds", a, b, *(n for n, s in values),
              "exclusion steps", *(s for n, s in values), flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    rows_for_paper()
    print("fiber inequalities", sum(check_fibers(n) for n in range(1, 5)), flush=True)
    print("hereditary trace restrictions", sum(check_traces(n) for n in range(1, 4)), flush=True)
    print("growth transitions", sum(check_growth(n) for n in range(1, 4)), flush=True)
    rng = Random(260036)
    samples = [(n, all_families(n)) for n in range(1, 4)]
    samples += [(n, [rng.randrange(1, 1 << (1 << n)) for _ in range(k)])
                for n, k in ((4, 60), (5, 15), (6, 3))]
    counts = [check_overlap(n, families) for n, families in samples]
    print("fiber and direct counts agree", sum(x for x, y, z in counts),
          "including overlaps", sum(y for x, y, z in counts), flush=True)
    print("aggregated triple counts", sum(z for x, y, z in counts), flush=True)
    print("fixed-set inequalities", sum(check_repair(n) for n in range(1, 5)), flush=True)
    print("OK")


if __name__ == "__main__":
    main()
