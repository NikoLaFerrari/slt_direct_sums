"""Finite checks for the counting proof in compression_products.pdf.

Run with Python 3 and assertions enabled. No nonstandard libraries.
"""
from collections import Counter
from itertools import combinations, product
from math import comb


def words(table, cols):
    return {tuple(row[i] for i in cols) for row in table}


def lines(table, i):
    return Counter(row[:i]+row[i+1:] for row in table)


def cube(table, q):
    """Does the table contain a nonempty subtable with line sizes >=q?"""
    while table:
        old = len(table)
        for i in range(len(next(iter(table)))):
            weights = lines(table, i)
            table = {row for row in table if weights[row[:i]+row[i+1:]] >= q}
        if old == len(table):
            return True
    return False


def box(table, q):
    alph = [set(col) for col in zip(*table)]
    return any(all(row in table for row in product(*choices))
               for choices in product(*(combinations(a, q) for a in alph)))


def dimension(table, q, test):
    n = len(next(iter(table)))
    for t in range(n, -1, -1):
        for cols in combinations(range(n), t):
            if test(words(table, cols), q):
                return t
    raise AssertionError("an empty projection of a nonempty table has one row")


def check_density(table, k):
    d = dimension(table, k+1, cube)
    n = len(next(iter(table)))
    # Unequal frequencies test the weighted form of the density inequality.
    weights = {row: 1+(j*j+7*j+4) % 9 for j, row in enumerate(sorted(table))}
    for length in range(1, n+1):
        for subset in combinations(range(n), length):
            proj = Counter()
            for row, w in weights.items():
                proj[tuple(row[j] for j in subset)] += w
            missed = 0
            for i in range(length):
                counts = {}
                for row, w in proj.items():
                    counts.setdefault(row[:i]+row[i+1:], []).append(w)
                missed += sum(sum(sorted(terms, reverse=True)[k:])
                              for terms in counts.values())
            assert missed <= d*sum(weights.values())


def check_matches(table, q, k):
    n = len(next(iter(table)))
    v = dimension(table, q, box)
    for i in range(n):
        assert min(lines(table, i).values()) >= q
    # Clear all denominators in the exponential moment bound of Section 6.
    rhs = sum(comb(n, j)*comb(k, q)**j*(2*q-1)**(n-j)
              for j in range(v+1))
    choices = [tuple(combinations(range(max(c)+1), min(k, max(c)+1)))
               for c in zip(*table)]
    count = 0
    for lists in product(*choices):
        lhs = sum(2**sum(x in a for x, a in zip(row, lists)) for row in table)
        assert lhs*q**n <= rhs*len(table)
        count += 1
    return count


def main():
    dense = 0
    tests = 0
    for alphabet in ((2, 2, 3), (3, 3)):
        ambient = tuple(product(*(range(a) for a in alphabet)))
        for mask in range(1, 1 << len(ambient)):
            tab = {row for i, row in enumerate(ambient) if mask & (1 << i)}
            for k in (1, 2):
                check_density(tab, k)
                dense += 1
            if all(min(lines(tab, i).values()) >= 2 for i in range(len(alphabet))):
                tests += check_matches(tab, 2, 2)
    for q in (2, 3, 4):
        for n in (2, 3, 4):
            tab = {x for x in product(range(q+1), repeat=n) if sum(x) % (q+1)}
            check_density(tab, q)
            dense += 1
            tests += check_matches(tab, q, q)
    print(f"{dense:,} table and rank choices with weighted projection checks")
    print(f"{tests:,} exact exponential moment checks")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are active.")
    main()
