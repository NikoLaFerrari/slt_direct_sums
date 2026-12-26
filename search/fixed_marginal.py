"""Exact finite checks for fixed_marginal.tex. Standard library only.

Run with python3 -B search/fixed_marginal.py. All probability checks use
integer counts or exact fractions.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate, combinations, product
from math import ceil, comb, factorial, floor, prod


def compositions(mass, length):
    if length == 1:
        yield (mass,)
        return
    for first in range(mass+1):
        for other in compositions(mass-first, length-1):
            yield (first,)+other


def quantiles():
    count = 0
    for den, k in product(range(1, 13), range(1, 5)):
        for mass in compositions(den, k):
            for m in range(1, 14):
                kept = [0]*k
                for j in range(1, m+1):
                    at = next(i for i, t in enumerate(accumulate(mass))
                              if (m+1)*t >= j*den)
                    kept[at] += 1
                for p, hits in zip(mass, kept):
                    assert den*(m-hits) <= (m+1)*(den-p)
                count += 1
    print(count, "finite quantile distributions and budgets")


def orders():
    count = 0
    for q, n in product(range(2, 6), range(1, 7)):
        counts = Counter(tuple(sorted(x)) for x in product(range(q), repeat=n))
        for x, size in counts.items():
            assert size*prod(factorial(k) for k in Counter(x).values()) == factorial(n)
        assert len(counts) == comb(n+q-1, q-1)
        assert F(len(counts), q**n) <= F(q+1, 2*q)**(n//2)
        count += q**n
    print(count, "ordered training strings grouped by permutations")


def schedule(q, n, r):
    # Enumerate input histories, index each by its position within its mask,
    # and test the schedule at every possible target. A column's n+1 bits
    # are an integer, the test input is the least significant bit.
    N = 2**(n+1)
    assert N % q**(r-1) == 0
    counters = Counter()
    guesses = Counter()
    for inputs in product(range(N), repeat=r):
        unknown = tuple(i for i, u in enumerate(inputs) if u == 1)
        size = len(unknown)
        count = (N-1)**(r-size)
        sign = (-1)**(r-size)
        base = (count-sign)//q**size
        assert base*q**size+sign == count
        index = counters[unknown]
        counters[unknown] += 1
        if index < base+sign:
            guess = (0,)*size
        else:
            assert base
            guess_index = 1+(index-base-sign)//base
            assert guess_index < q**size
            guess = tuple((guess_index//q**k) % q for k in range(size))
        guesses[unknown, guess] += 1
    assert len(counters) == 2**r and sum(guesses.values()) == N**r
    successes = []
    for target in product(range(q), repeat=r):
        successes.append(sum(guesses[unknown, tuple(target[i] for i in unknown)]
                             for unknown in counters))
    prior = (N-1+F(1, q))**r
    assert F(sum(successes), len(successes)) == prior
    assert min(successes) == floor(prior) and max(successes) == ceil(prior)
    assert max(successes)-min(successes) <= 1
    return N**r, len(successes), N**r-min(successes)


def schedules():
    num = histories = targets = 0
    for q, n, r in product((2, 4, 8), range(1, 7), range(1, 6)):
        N = 2**(n+1)
        if N % q**(r-1) or N**r > 2**18:
            continue
        count, total, errors = schedule(q, n, r)
        if n == 5 and r == 2 and q in (2, 4):
            assert errors == {2: 64, 4: 96}[q]
            print("q", q, "n", n, "r", r, "worst error count", errors, "of", count)
        histories += count
        targets += total
        num += 1
    print(num, "schedules,", histories, "input histories,", targets, "target vectors")


def allocation():
    # Compute the maximum induced density in the agreement formula.
    # Check its sufficiency independently by routing integer copies of
    # each required success to group slots, via bipartite matching.
    def subsets(items):
        for i in range(1, len(items)+1):
            yield from combinations(items, i)

    def works(H, groups, level):
        q = level.denominator
        owner = {}
        def augment(f, used):
            for i, C in enumerate(groups):
                if f not in C:
                    continue
                for j in range(q):
                    slot = (i, j)
                    if slot not in used:
                        used.add(slot)
                        if slot not in owner or augment(owner[slot], used):
                            owner[slot] = f
                            return True
            return False
        for f in H:
            need = q*sum(f in C for C in groups) - level.numerator
            if any(not augment(f, set()) for _ in range(need)):
                return False
        return True

    count = 0
    for H in subsets(list(product(range(2), repeat=3))):
        if len(H) < 2:
            continue
        agreement = {pair: tuple(i for i in range(3) if pair[0][i] == pair[1][i])
                     for pair in combinations(H, 2)}
        most = max(map(len, agreement.values()))
        if not most:
            continue
        groups = list({frozenset(h for h in H if all(h[i] == f[i] for i in A))
                       for (f, _), A in agreement.items() if len(A) == most})
        R = max(F(sum(max(0, len(C.intersection(U))-1) for C in groups), len(U))
                for U in subsets(H))
        assert works(H, groups, R)
        assert not works(H, groups, R-F(1, R.denominator))
        if len(H) == 8:
            assert R == F(3, 2)
        count += 1
    print(count, "finite allocation problems on three inputs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    quantiles()
    orders()
    schedules()
    allocation()
    print("All checks passed.")

