"""Direct checks for Score limits for graph products.

A row is an integer with prediction at score z stored in bit z.
Bit i in the integer for a word is position i+1, in reading order.
Run with standard Python 3.10+ and assertions enabled.
"""
from itertools import combinations
from math import comb

MAXIMUM = {
    # (length, deletions, score cap or VC bound) : bit set of words
    (7, 2, 2): 0x10f3700310003551105030511,
    (9, 2, 3): int(
        "2020000020a000a00000000470f444c000200e2020200ea00000080000000cc"
        "020a003a020a003a00000020570f7f7f130351fb130351fb030200a2533351ff", 16),
}
TABLES = {
    (6, 3, 1): (1, 1, 1, 3, 2, 2),
    (8, 3, 2): (1, 1, 3, 2, 6, 3, 2, 4),
    (11, 3, 3): (1, 1, 1, 3, 3, 13, 6, 5, 12, 8, 8),
    (15, 3, 5): (1, 1, 3, 10, 22, 11, 44, 13, 53, 25, 48, 48, 16, 16, 32),
    (10, 4, 2): (1, 1, 1, 3, 3, 6, 6, 4, 4, 4),
}


def trace_check(B, n, k, b):
    """Check all unions and projections directly, independently of scores."""
    assert all(0 <= y < 1 << n for y in B)
    assert len(B) == sum(comb(n, j) for j in range(b + 1))
    for j in (b, b + 1):
        for I in combinations(range(n), j):
            mask = sum(1 << i for i in I)
            assert len({y & mask for y in B}) == 2**j - (j > b)
    covered = set()
    for j in range(k + 1):
        for I in combinations(range(n), j):
            x = sum(1 << i for i in I)
            covered.update(y | x for y in B)
        assert (len(covered) == 1 << n) == (j == k)
    print(f"n={n} k={k} b={b} rows={len(B)} unions={len(covered)} "
          f"projections={comb(n,b) + comb(n,b+1)}")


def score(rows, y):
    z = 0
    for i, row in enumerate(rows):
        z += (y >> i & 1) == (row >> z & 1)
    return z


def minima(rows, x, k):
    """Reference method using every eligible subword."""
    costs = [len(rows) + 1] * (k + 1)
    y = x
    while True:
        j = (x ^ y).bit_count()
        if j <= k:
            costs[j] = min(costs[j], score(rows, y))
        if not y:
            break
        y = (y - 1) & x
    for j in range(1, k + 1):
        costs[j] = min(costs[j - 1], costs[j])
    return tuple(costs)


def step(S, row, bit):
    return tuple(z + int((row >> z & 1) == bit
                         and (j == 0 or bit == 0 or S[j-1] > z))
                 for j, z in enumerate(S))


def invariant(states, t):
    def has(a, b, c):
        return any(x >= a and y >= b and z >= c for x, y, z in states)
    for h in range((t + 1) // 2, t + 1):
        if has(h, t - h, t - h) and all(
                has(i, i, t - 1 - i) for i in range((t + 1) // 2, h)):
            return True
    return False


def balance(rows, k):
    # Count on the actual prefix, retaining even the predictions at ties.
    S = (0,) * (k + 1)
    odd = set()
    x = 0
    for i, row in enumerate(rows):
        bits = tuple(row >> z & 1 for z in S)
        key = tuple(v ^ bits[0] for v in bits)
        bit = bits[0] ^ int(key in odd)
        odd.symmetric_difference_update({key})
        x |= bit << i
        S = step(S, row, bit)
    assert len(rows) - 2*S[-1] <= k * (1 << (k-1)) + 2*k
    return x, S


def run():
    assert __debug__
    for key, mask in MAXIMUM.items():
        assert mask.bit_length() <= 1 << key[0]
        trace_check({i for i in range(1 << key[0]) if mask >> i & 1}, *key)
    for key, rows in TABLES.items():
        n, k, b = key
        assert n == len(rows)
        trace_check({y for y in range(1 << n) if score(rows, y) <= b}, *key)
        for x in range(1 << n):
            S = (0,) * (k+1)
            for i, row in enumerate(rows):
                S = step(S, row, x >> i & 1)
            assert S == minima(rows, x, k) and S[-1] <= b

    # Recursively visit every table with n <= 5, using precisely the
    # prediction bits that can be read in row i (there are i such bits).
    counts = [0, 0, 0]

    def visit(rows, states):
        t = len(rows)
        counts[0] += 1
        counts[1] += len(states)
        for x, S in enumerate(states):
            assert S == minima(rows, x, 3)
        assert invariant([s[:3] for s in states], t)
        for k in (1, 2, 3):
            y, w = balance(rows, k)
            assert w == states[y][:k+1]
            counts[2] += 1
        if t < 5:
            for r in range(1 << (t+1)):
                visit(rows+(r,), [step(S, r, bit) for bit in (0, 1)
                                  for S in states])
    visit((), [(0, 0, 0, 0)])
    print("exhaustive through n=5, including n=0")
    print("tables, target prefixes, balancing checks", *counts)
    print("all checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("use Python without -O")
    run()
