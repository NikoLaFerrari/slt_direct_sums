"""Verify the cyclic five-input product construction and its size formula.

Run from the project directory with Python 3.10+ and the local construct.py.
"""
import argparse
from collections import Counter
from itertools import product
from math import gcd

from construct import Product, active_counts, dimension


def rows(m, step=3):
    """Two incidence cycles, with a prescribed set of missing pairs (b,d)."""
    forbidden = {x % m for x in (0, 1, -step, 1 - step)}
    for b, d in product(range(m), repeat=2):
        if (d - step * b) % m in forbidden:
            continue
        for i, j in product(range(2), repeat=2):
            yield ((b + i) % m, b, (d + j) % m, d)


def moves(H):
    lines = [Counter(w[:i] + w[i + 1:] for w in H) for i in range(len(H[0]))]
    assert all(max(t.values()) <= 2 for t in lines)
    return {w: {i for i, t in enumerate(lines) if t[w[:i] + w[i + 1:]] > 1}
            for w in H}


def verify(m, step=3, explicit=False):
    f = list(rows(m, step))
    n = 4 * m * (m - 4)
    assert len(set(f)) == n == len(f)
    assert dimension(f) == 2
    assert active_counts(f) == {3: 16 * m, 4: n - 16 * m}
    active = moves(f)
    assert all({0, 2} <= v and len(v) >= 3 for v in active.values())
    assert sum(3 not in v for v in active.values()) == 8 * m
    # Each input label is realized at some row with the last input active.
    for i in range(4):
        assert {w[i] for w in f if 3 in active[w]} == set(range(m))
    left = [w + (None,) for w in f]
    right = [(None, c, b, d, a) for a, b, c, d in f]
    core = Product(left, right).solve()
    assert len(core) == n * n - (8 * m) ** 2
    assert core.history == [n * n, len(core)]
    if explicit:
        # Reconstruct the predicted set without using the bit-set peeling code.
        for i, x in enumerate(f):
            expected = sum(1 << j for j, y in enumerate(f)
                           if 3 in active[x] or 3 in active[y])
            assert core.bits[i] == expected
        W = {tuple(zip(x, y)) for x, y in core.pairs()}
        assert len(W) == len(core)
        assert [len(set(v)) for v in zip(*W)] == [m, m * m, m * m, m * m, m]
        for j in range(5):
            fibers = Counter(w[:j] + w[j + 1:] for w in W)
            assert min(fibers.values()) >= 2
    print(f"m={m}, step={step}, marginal size {n:,}, "
          f"product core {len(core):,} of {n*n:,}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int, default=[10, 11, 13, 16, 20])
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are enabled.")
    for m in args.sizes:
        if m < 10 or gcd(m, 3) != 1:
            parser.error("Use sizes at least 10 and coprime to 3.")
        verify(m, explicit=(m == 10))
    # A separate example, found before reducing the step size to three.
    verify(18, 5)


if __name__ == "__main__":
    main()
