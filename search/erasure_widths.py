"""Independent finite tests for finite_label_compression.pdf.

Run with Python 3 and the standard library, with assertions enabled.
Letters start at one. Erasure is represented by zero.
"""
from itertools import combinations, product


def subsets(indices):
    indices = tuple(indices)
    for k in range(len(indices)+1):
        yield from combinations(indices, k)


def nonempty_families(universe):
    for sub in subsets(universe):
        if sub:
            yield sub


def erased(words, phi):
    # Explicit closure by erasing one further letter at a time.
    out = {tuple(x[t] if t is not None else 1 for t in phi) for x in words}
    for i in range(len(phi)):
        out.update({w[:i]+(0,)+w[i+1:] for w in out})
    return out


def charge(words, phi):
    answer = 0
    for indices in subsets(range(len(phi))):
        scope = sorted(set(phi[i] for i in indices if phi[i] is not None))
        answer += len({tuple(x[t] for t in scope) for x in words})
    return answer


def check_cost():
    count = 0
    for n, cap in ((1, 7), (2, 5), (3, 3)):
        for D in nonempty_families(product((1, 2), repeat=n)):
            for r in range(cap+1):
                for phi in product([None]+list(range(n)), repeat=r):
                    assert len(erased(D, phi)) == charge(D, phi), (D, phi)
                    count += 1
    print(f'{count:,} direct erasure counts with repeats and fillers')


def check_pair_trade():
    diagrams = cases = 0
    for a in range(1, 5):
        for b in range(1, 5):
            seen = {w: set() for w in range(max(a, b), a*b+1)}
            seen_square = {w: set() for w in seen}
            for D in nonempty_families(product(range(1, a+1), range(1, b+1))):
                w = len(D)
                if w not in seen:
                    continue
                v = len(erased(D, (0, 1)))
                seen[w].add(max(v, 2*(a+1), 2*(b+1)))
                if a == b:
                    seen_square[w].add(max(v, 1+3*a))
                diagrams += 1
            for w, values in seen.items():
                sigma = min(x+y for x in range(1, a+1) for y in range(1, b+1)
                            if x*y >= w)
                upper = 1+a+b+w
                lower = max(2*(a+1), 2*(b+1), 1+w+sigma)
                assert values == set(range(lower, upper+1)), (a, b, w)
                cases += 1
                if a == b:
                    lower_square = max(1+3*a, 1+w+sigma)
                    assert seen_square[w] == set(range(lower_square, upper+1))
                    cases += 1
    print(f'{diagrams:,} pair diagrams and {cases:,} conditional spectra')


def check_total():
    pairs = squares = 0
    for b in range(2, 61):
        for a in range(2, b+1):
            # For each possible total width build the prescribed rectangle.
            for v in range(2*b, a*b+1):
                x, y = (v+b-1)//b-1, b-1
                w = v-1-x-y
                assert 1 <= x < a and 1 <= y < b and max(x, y) <= w <= x*y
                if b <= 7:
                    D = {(1+i % x, 1+i) for i in range(y)}
                    for e in product(range(1, x+1), range(1, y+1)):
                        if len(D) == w:
                            break
                        D.add(e)
                    assert len(erased(D, (0, 1))) == v
                pairs += 1
        for v in range(3*b-2, b**2+1):
            w = v-2*b+1
            assert b-1 <= w <= (b-1)**2
            squares += 1
    print(f'{pairs:,} finite total pair targets, {squares:,} square targets')


def check_gap():
    # Use a gap in a periodic sequence of all masks, without assuming
    # a particular selection strategy for the stored indices.
    count = 0
    for factors in range(1, 5):
        period = 2**factors
        for d in range(4):
            length = d+(d+1)*period
            for k in range(d+1):
                for indices in combinations(range(length), k):
                    ends = (-1,)+indices+(length,)
                    assert any(len({s % period for s in range(i+1, j)}) == period
                               for i, j in zip(ends, ends[1:]))
                    count += 1
    print(f'{count:,} selections of indices for periodic erasures')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    check_cost()
    check_pair_trade()
    check_total()
    check_gap()
    print('All checks passed.')
