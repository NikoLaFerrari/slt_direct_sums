"""Finite checks for the exact initial segment of the UC curve.

No solver or external Python package is required. Run with assertions enabled.
"""
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
import re


def embeds(pattern, source):
    """Delete symbols, and allow a surviving one to be repeated."""
    remainder = iter(source)
    return all(c in remainder for c in re.sub("1+", "1", pattern))


def close(seeds):
    # Reversal and subsequences of the generators after contracting 1-runs.
    basis = set(seeds) | {g[::-1] for g in seeds} | {"1"}
    basis = {g for g in basis if not any(
        g != h and embeds(g, h) for h in basis)}
    return tuple(sorted(basis))


@lru_cache(None)
def options(basis, length):
    # Maximal zero sets are enough. Keep inclusion-minimal sets of ones.
    words = []
    for weight in range(length+1):
        for positions in combinations(range(length), weight):
            mask = sum(1 << i for i in positions)
            if any(w & mask == w for w in words):
                continue
            word = format(mask, "0%db" % length)
            if any(embeds(word, g) for g in basis):
                words.append(mask)
    return words


def cover(factors, length):
    current = {(1 << length)-1}
    for basis in factors:
        current = {x & y for x in current for y in options(basis, length)}
    return 0 in current


@lru_cache(None)
def profile(basis):
    def ok(w):
        return any(embeds(w, g) for g in basis)

    limit = max(s.count("0") for s in basis)
    values = range(limit+1)
    p = max(0, limit-1)
    rho = max(k for k in values if ok("1"+"0"*k+"1"))
    a = max(k for k in values if ok("0"*k+"1"))
    c = max(j+k for j in values for k in values
            if ok("0"*j+"1"+"0"*k))
    return p, rho, a, c


def check_product(factors):
    pars = [profile(t) for t in factors]
    middle = sum(t[1] for t in pars)
    longest = max(t[0] for t in pars)
    for i, (_, rho, a, c) in enumerate(pars):
        longest = max(longest, middle-rho+c-1)
        for j, (_, d, b, _) in enumerate(pars):
            if i != j:
                longest = max(longest, middle-rho-d+a+b-1)
    if longest:
        assert cover(factors, longest+1), (factors, longest)
    assert not cover(factors, longest+2), (factors, longest)
    if len(set(factors)) == 1:
        p, rho, a, c = pars[0]
        r = len(factors)
        assert longest == max(p, c+(r-1)*rho-1, 2*a+(r-2)*rho-1)


def profile_tests():
    seeds = set()
    for length in range(1, 8):
        for symbols in product("01", repeat=length):
            s = "".join(symbols)
            if s.count("0") <= 3 and "11" not in s:
                seeds.add(s)
    bases = {close(pair) for pair in combinations_with_replacement(seeds, 2)}
    bases = sorted(bases)
    checks = 0
    for a in bases:
        for r in (2, 3, 4):
            check_product((a,)*r)
            checks += 1
    for a, b in combinations(bases, 2):
        check_product((a, b))
        checks += 1
    print(len(bases), "finite template families,", checks, "product tests")


def parity_tests():
    funcs = list(product(range(2), repeat=2))
    observations = [(i, j, a, b) for i, j, a, b in product(range(2), repeat=4)
                    if a ^ b == i*j]
    assert len(observations) == 8
    isolated = set()
    for f, g in product(funcs, repeat=2):
        success = [z for z in observations
                   if (f[z[0]], g[z[1]]) == z[2:]]
        if len(success) == 1:
            isolated.add(success[0])
    assert len(isolated) == 8
    print(len(isolated), "observations individually correct in the square")

    rows = [(0, 0), (0, 1), (1, 1)]
    columns = [(0, 0), (1, 1), (0, 1)]
    matrix = [[int(h[x] == y) for x, y in columns] for h in rows]
    assert matrix == [[1, 0, 0], [1, 1, 0], [0, 1, 1]]
    checks = 0
    for r in range(1, 8):
        level = [x for x in product(range(3), repeat=r) if sum(x) == r]
        assert len(level)*(2*r+1) >= 3**r
        for x, y in product(level, repeat=2):
            assert all(matrix[i][j] for i, j in zip(x, y)) == (x == y)
            checks += 1
    print(checks, "level matrix entries through power 7")


def check_examples():
    tests = 0
    for k in range(1, 5):
        n = 2*k+5
        full = (1 << n)-1
        holes = {sum(1 << i for i in t)
                 for d in range(k+1) for t in combinations(range(n), d)}
        intervals = {((1 << j)-1) ^ ((1 << i)-1)
                     for i in range(n) for j in range(i, n+1)}
        words = {(full ^ b) | s for b in intervals for s in holes}
        assert holes <= words
        assert (1 << (k+2))-2 not in words
        assert full ^ ((1 << k)-1) ^ (1 << (n-1)) not in words
        for t in combinations(range(n), k+2):
            forced = sum(1 << j for j in range(n)
                         if j <= t[0] or j >= t[-1] or j in t)
            assert forced in words
            tests += 1
    print(tests, "interval patterns with up to 4 exceptions")


def sequence_tests():
    checked = 0
    for k in range(1, 41):
        curves = set()
        for c in range(k+2):
            for a in range(c+1):
                for rho in range(a+1):
                    curve = tuple(max(0, (r-1)*rho+c-1-r*k, (r-2)*rho+2*a-1-r*k)
                                  for r in range(2, 31))
                    curves.add(curve)
                    checked += 1
        assert curves == {(0,)*29, (1,)+(0,)*28, (1,)*29, tuple(range(1, 30))}
    print(checked, "parameter choices for the four binary sequences")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the verification")
    profile_tests()
    parity_tests()
    check_examples()
    sequence_tests()
    print("All checks passed.")
