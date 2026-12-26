"""Direct checks of moving windows in powers of DS classes.

Run with Python 3 and assertions enabled. No solver or external packages.
"""
from collections import defaultdict
from itertools import combinations, product
from math import factorial

# Rows use (center, left, right) before encoding the moving background.
PLANES = (("100", "111", "011"), ("111", "011", "101"), ("011", "101", "110"))
PATCH = [(l, c, r) for r, plane in enumerate(PLANES)
         for c, line in enumerate(plane) for l, b in enumerate(line) if b == '1']


def windows(m):
    base = [0]*m
    out = {}
    groups = [[] for _ in range(m)]
    for turn in range(2*m):
        i = (-turn) % m
        for word in PATCH:
            row = base.copy()
            for step, letter in enumerate(word, -1):
                if letter:
                    # At a given input the two bits are reserved for the
                    # background. The other letters remember the turn.
                    row[(i+step) % m] = 1+2*turn+letter
            key = tuple(row)
            assert key not in out
            out[key] = i
            groups[i].append(key)
        base[(i-1) % m] ^= 1
    assert not any(base)
    return out, groups


def lines(rows):
    by_coord = []
    for i in range(len(next(iter(rows)))):
        buckets = defaultdict(list)
        for x in rows:
            buckets[x[:i]+x[i+1:]].append(x)
        by_coord.append({x: group for group in buckets.values() for x in group})
    return by_coord


def peel(rows, threshold):
    live = set(rows)
    while live:
        tables = lines(live)
        after = {x for x in live if sum(len(t[x]) > 1 for t in tables) >= threshold}
        if after == live:
            break
        live = after
    return live


def check_special_deletion():
    live = set(PATCH) - {(0, 0, 0)}
    while live:
        tables = lines(live)
        weak = {x for x in live if any(len(tab[x]) == 1
                and (i != 1 or x != (0, 1, 0)) for i, tab in enumerate(tables))}
        assert weak
        print('Delete', *sorted(f'{c}{l}{r}' for l, c, r in weak))
        live -= weak


def marginal(m):
    rows, _ = windows(m)
    neighbors = lines(rows)
    for x, i in rows.items():
        active = {j for j in range(m) if len(neighbors[j][x]) >= 2}
        assert active == {(i-1) % m, i, (i+1) % m}
    assert peel((x[:2] for x in rows), 2)
    tests = 0
    for s in range(3, m):
        for cols in combinations(range(m), s):
            assert not peel((tuple(x[j] for j in cols) for x in rows), 3), (m, cols)
            tests += 1
    print(f'{m} sites, {len(rows)} rows, {tests:,} proper projections emptied')


def legal(centers, m):
    s = sorted(centers)
    return sorted(y-x for x, y in zip(s, s[1:]+[s[0]+m])) == [2]*(len(s)-1) + [3]


def joint(t):
    m = 2*t+1
    rows, groups = windows(m)
    tables = lines(rows)
    total = 0
    visits = 0
    for centers in combinations(range(m), t):
        if not legal(centers, m):
            continue
        def accepts(k, new):
            c = centers[:k]+(new,)+centers[k+1:]
            return legal(c, m)
        movable = {}
        for k, i in enumerate(centers):
            for x in groups[i]:
                movable[k, x] = sum((1 << j) for j in range(m)
                    if any(y != x and accepts(k, rows[y]) for y in tables[j][x]))
        for actors in product(*(groups[i] for i in centers)):
            mask = 0
            for k, x in enumerate(actors):
                mask |= movable[k, x]
            assert mask == (1 << m)-1
            total += 1
            visits += m
    assert total == m*38**t
    print(f't={t}, {total*factorial(t):,} joint rows, {total:,} unordered rows,'
          f' {visits:,} representative moves')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    assert len(PATCH) == 19 and not peel(PATCH, 3)
    bad = [(x, j) for j, table in enumerate(lines(PATCH)) for x in PATCH if len(table[x]) == 1]
    assert bad == [((0, 0, 0), 0)]
    check_special_deletion()
    for m in (5, 6, 7, 8, 9):
        marginal(m)
    for t in (2, 3):
        joint(t)
    print('All checks passed.')
