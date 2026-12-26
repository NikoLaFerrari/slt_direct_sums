"""Direct checks for the sparse dimension-two class in sparse_powers.pdf.

Uses only the standard library and the assignment enumerator next to this file.
All ordinary labels and color labels are encoded as integers. The extra constant
input, queried opposite other participants' private colors, is implicit.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, isqrt, perm

from many_factors import explicit_witness


# Each string is a row of one t by x slice at fixed z.
SLICES = (("100", "111", "011"), ("111", "011", "101"), ("011", "101", "110"))
H = {(t, x, z) for t, x, z in product(range(3), repeat=3) if SLICES[z][t][x] == "1"}


def line(row, axis):
    return row[:axis] + row[axis + 1:]


def peel(table):
    """Simultaneous rounds of removing every row on a singleton line."""
    table = set(table)
    rounds = []
    while table:
        weak = {}
        for i in range(len(next(iter(table)))):
            sizes = Counter(line(row, i) for row in table)
            for row in table:
                if sizes[line(row, i)] == 1:
                    weak.setdefault(row, []).append(i)
        if not weak:
            break
        table.difference_update(weak)
        rounds.append(weak)
    return table, rounds


def test_patch():
    core, rounds = peel(H)
    assert len(H) == 19 and not core
    assert rounds[0] == {(0, 0, 0): [1]}
    assert [len(r) for r in rounds] == [1, 2, 2, 3, 3, 4, 3, 1]
    print("19 triples, only the slot line at t=z=0 is short")
    for h, layer in enumerate(rounds, 1):
        print(f"  round {h}", " ".join("".join(map(str, w)) for w in sorted(layer)))


def encode(p, q, d, u, v, w):
    t, x, z = w
    p1, p2 = divmod(p, v)
    q1, q2 = divmod(q, v)
    tag = 1 if t == 0 else 2 + 2 * (d*u + q1) + (t-1)
    slot = 1 + 3 * (d*u + p1) + x
    color = d if z == 0 else 2 + 2 * (d*v + (p2+q2) % v) + (z-1)
    return tag, slot, color


def marginal(r, u, v):
    groups = {}
    ordinary = (0,) * (2*r-1)
    groups[None, None] = {ordinary+(0,), ordinary+(1,)}
    for p in range(r):
        single = list(ordinary)
        single[p] = 1
        groups[p, None] = {tuple(single)+(d,) for d in (0, 1)}
        for q in range(r-1):
            rows = set()
            for d, w in product(range(2), H):
                row = list(ordinary)
                row[p], row[r+q], c = encode(p, q, d, u, v, w)
                rows.add(tuple(row)+(c,))
            groups[p, q] = rows
    return groups


def test_marginal(r, u, v):
    assert u*v >= r
    groups = marginal(r, u, v)
    whole = set().union(*groups.values())
    assert len(whole) == 2 + 2*r + 38*r*(r-1)
    assert all(0 <= b < 1 + 6*u for w in whole for b in w[:-1])
    assert all(0 <= w[-1] < 2+4*v for w in whole)
    assert all(sum(x != 0 for x in w[:-1]) <= 2 for w in whole)
    assert {(0, 0), (0, 1), (1, 0), (1, 1)} <= {(w[0], w[-1]) for w in whole}
    tests = 0
    for i, j, k in combinations(range(2*r), 3):
        core, rounds = peel({(w[i], w[j], w[k]) for w in whole})
        assert not core, (r, i, j, k, len(core))
        tests += 1
    for p, q in product(range(r), range(r-1)):
        rows = groups[p, q] | groups[p, None]
        block = {(w[p], w[r+q], w[-1]) for w in rows}
        assert len(block) == 40
        _, rounds = peel(block)
        assert rounds[0] == {(1, 0, d): [0] for d in (0, 1)}
    print(f"r={r}, {len(whole)} rows, {tests} triple projections empty,"
          f" u={u}, v={v}, at most {max(1+6*u,2+4*v)} labels")
    return groups


def test_joint(r, groups):
    table = set(explicit_witness(r, groups))
    total = sum(comb(r, k)*perm(r, k)*2**(r-k)*comb(k, j)*perm(r-1, j)
                * 2**(k-j)*38**j
                for k in (r-1, r) for j in range(min(k, r-1)+1))
    assert len(table) == total
    assert all(len(w) == 3*r-1 for w in table)
    for i in range(3*r-1):
        sizes = Counter(line(w, i) for w in table)
        assert min(sizes.values()) >= 2
    print(f"  {total} joint rows, {3*r-1} positions, {total*(3*r-1)} moves pass")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    test_patch()
    for r in (2, 3, 5, 9, 10):
        h = isqrt(r-1)+1
        groups = test_marginal(r, h, h)
        if r <= 3:
            test_joint(r, groups)
    for v in (1, 7):
        test_marginal(7, 7//v, v)
