"""Verify the three-input construction and the formula in choice_cubes.pdf.

Run with Python 3.10+ and without -O. The optional test checks projections
and products by explicit expansion, as well as a direct small case count.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from random import Random

import construct

BASE = """
001 003 010 012 021 023 030 032
101 102 112 113 120 123 130 131
200 202 210 211 220 221 231 232
301 303 311 313
"""
C = {tuple(map(int, row)) for row in BASE.split()}
V = ((0, 0, 0), (1, 0, 0))
LEFT, RIGHT = (0, 1, 2), (1, 2, 3)


def chain(m):
    """The common rows and m pairs of alternatives, with integer labels."""
    if m < 1:
        raise ValueError("The chain has positive length")
    shared, options = set(), []
    for k in range(m):
        # At input i the two joining labels have local indices i and i+1.
        # Both endpoints use the interval [3k,3k+3] and overlap at one label.
        labels = []
        for i in range(3):
            values = [i] + sorted(set(range(4)) - {i, i+1}) + [i+1]
            labels.append({x: 3*k+j for j, x in enumerate(values)})

        def display(w):
            return tuple(c[a] for c, a in zip(labels, w))

        keep = C.copy()
        if k:
            keep.remove(LEFT)
        if k+1 < m:
            keep.remove(RIGHT)
        shared.update(display(w) for w in keep)
        options.append(tuple(map(display, V)))
    return shared, options


def lines(rows):
    groups = defaultdict(set)
    for w in rows:
        for i in range(3):
            groups[i, w[:i]+w[i+1:]].add(w)
    return list(groups.values())


def project(rows, axes):
    return {tuple(w[i] for i in axes) for w in rows}


def double_graph(common, all_rows):
    edges = defaultdict(set)
    for line in lines(all_rows):
        if len(line) == 2:
            a, b = line
            if a in common and b in common:
                edges[a].add(b)
                edges[b].add(a)
    return edges


def connected(common, graph):
    todo = [next(iter(common))]
    found = set(todo)
    for w in todo:
        for v in graph[w] - found:
            found.add(v)
            todo.append(v)
    return common == found


def block_check():
    whole = C | set(V)
    blocks = lines(whole)
    assert len(whole) == 30
    assert Counter(map(len, blocks)) == {2: 33, 3: 8}
    assert [g for g in blocks if set(V) <= g] == [set(V) | {(2, 0, 0)}]
    assert all(len(g) == 3 for g in blocks if g & set(V))
    assert all(len(g) == 2 for g in blocks if g & {LEFT, RIGHT})
    graph = double_graph(C, whole)
    for deleted in (set(), {LEFT}, {RIGHT}, {LEFT, RIGHT}):
        reduced = C-deleted
        assert connected(reduced, {w: graph[w]-deleted for w in reduced})
    path = [tuple(map(int, w)) for w in "001 021 023 003 303 301".split()]
    assert all(v in graph[w] for w, v in zip(path, path[1:]))
    assert set(path).isdisjoint({LEFT, RIGHT})
    assert {(i, 0, 1) for i in (0, 1, 3)} in blocks
    for axes in combinations(range(3), 2):
        assert set(product(range(2), repeat=2)) <= project(C-{LEFT, RIGHT}, axes)
    print("Block verified, 33 two-row lines and 8 three-row lines.")


def binary_rank(rows):
    """Rank of the line-sum matrix over the binary field, by columns."""
    pivots = {}
    for w in rows:
        c = {(j, w[:j]+w[j+1:]) for j in range(len(w))}
        while c:
            key = min(c)
            if key not in pivots:
                pivots[key] = c
                break
            c ^= pivots[key]
    return len(pivots)


def check_chain(m):
    core, choices = chain(m)
    full = core.union(*choices)
    assert len(core) == 26*m+2 and len(full) == 28*m+2
    assert all(len(set(col)) == 3*m+1 for col in zip(*full))
    assert Counter(map(len, lines(full))) == {2: 30*m+3, 3: 8*m}
    assert connected(core, double_graph(core, full))
    assert binary_rank(full) == len(full)
    for pair in choices:
        assert not construct.peel(full-set(pair))
    assert all(construct.peel(full-{v}) == full-{v} for v in set().union(*choices))
    print("Length", m, "rows", len(full), "full binary rank", len(full))


def expanded(base, allowed):
    """allowed[w][j] is a nonempty subset of {0,1} at the j-th choice."""
    m = len(allowed[next(iter(base))])
    common, pairs = chain(m)
    result = set()
    for w in base:
        assert len(allowed[w]) == m
        permitted = common.copy()
        for pair, values in zip(pairs, allowed[w]):
            assert set() < set(values) <= {0, 1}
            permitted.update(pair[b] for b in values)
        result.update(w + z for z in permitted)
    return result


def joint(base, other):
    return {tuple(zip(w, u)) for w in base for u in other}


def cover(base, other, allowed, axes):
    """Greatest set covered by pseudocubes in every pair of options."""
    result = project(joint(base, other), axes)
    m = len(allowed[next(iter(base))])
    domains = [[project(joint({w for w in base if b in allowed[w][j]}, other), axes)
                for b in (0, 1)] for j in range(m)]
    while result:
        before = len(result)
        for left, right in domains:
            result = construct.peel(result & left) | construct.peel(result & right)
        if len(result) == before:
            break
    return result


def marginal(m):
    """The five nonconstant columns are X0, X1, A, B, C."""
    if m < 2:
        raise ValueError("The product uses at least two blocks")
    common, pairs = chain(m)
    general = common.union(*pairs[2:])
    root = general | set(pairs[1])
    out = {(0, 0) + w for w in root}
    for i, a in product(range(2), repeat=2):
        slot = tuple(a+1 if i == k else 0 for k in range(2))
        out.update(slot + w for w in general | {pairs[0][i], pairs[1][a]})
    return out


def align_three(table):
    left = [w + (0, 0) for w in table]
    right = [w[:3] + (0, 0) + w[3:] for w in table]
    return left, right


def nonempty_disjoint(w, v):
    return not (w[0]*v[0] or w[1]*v[1]) and any(w[:2] + v[:2])


def small_factor():
    """The rank-two factor from switch_graphs.pdf in the six-column order."""
    from switch_graphs import expand, one_switch

    return [(x, y, a, 0, 0, z) for a, x, y, z in expand(one_switch(), 1)]


def check_product(m, direct=False):
    base = marginal(m)
    assert len(base) == 140*m and construct.dimension(base) == 3
    assert construct.active_counts(list(base)) == {4: 112*m+1, 5: 28*m-1}
    left, right = align_three(base)
    joint_core = construct.Product(left, right).solve()
    assert len(joint_core) == 16*(28*m)**2
    assert all(nonempty_disjoint(w, v) for w, v in joint_core.pairs())
    if direct:
        actual = {tuple(zip(w, v)) for w in left for v in right
                  if nonempty_disjoint(w, v)}
        assert len(actual) == len(joint_core) and construct.peel(actual) == actual
    small = small_factor()
    assert len(small) == 32 and construct.dimension(small) == 2
    six = construct.Product([w+(0,) for w in base], small).solve()
    assert len(six) == 32*84*m
    assert all(w[v[2][0]] == 0 for w, v in six.pairs())
    print("Length", m, "marginal", len(base), "six-input core", len(six),
          "seven-input core", len(joint_core), flush=True)



def tests():
    for m in range(1, 6):
        common, pairs = chain(m)
        full = common.union(*pairs)
        active = []
        for z in product(((), (0,), (1,), (0, 1)), repeat=m):
            rows = common | {pair[b] for pair, bits in zip(pairs, z) for b in bits}
            keep = construct.peel(rows)
            assert keep == (rows if all(z) else set())
            if keep:
                active.append(len(keep))
                for axes in combinations(range(3), 2):
                    assert project(keep, axes) == project(full, axes)
        assert len(active) == 3**m and active.count(27*m+2) == 2**m
        print(m, "pseudocubes", len(active), "minimal", active.count(27*m+2))

    # Check every projection involving the three added inputs, including
    # projections where some of the original labels have been forgotten.
    rng = Random(819)
    calculations = 0
    for step in range(64):
        n = 1+step % 3
        alphabet = list(product(range(2), repeat=n))
        base = set(rng.sample(alphabet, rng.randint(1, len(alphabet))))
        other = set(rng.sample(alphabet, rng.randint(1, len(alphabet))))
        if step % 2:
            # One binary test per old input suffices for binary labels.
            allowed = {w: [(x,) for x in w] for w in base}
        else:
            m = rng.randint(1, 3)
            allowed = {w: [rng.choice(((0,), (1,), (0, 1))) for _ in range(m)]
                       for w in base}
        table = expanded(base, allowed)
        lifted = joint(table, {w+(0, 0, 0) for w in other})
        d = construct.dimension(joint(base, other))
        t = 0
        for size in range(1, n+1):
            for axes in combinations(range(n), size):
                calculated = cover(base, other, allowed, axes)
                full = project(lifted, axes+tuple(range(n, n+3)))
                actual = construct.peel(full)
                assert {w[:-3] for w in actual} == calculated
                t = max(t, size if actual else 0)
                calculations += 1
        if step % 2:
            assert t == construct.dimension(other)
        assert construct.dimension(lifted) == max(d+2, t+3)
    print("Checked 64 aligned products and", calculations, "old projections.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    block_check()
    for n in (1, 2, 5, 12, 32):
        check_chain(n)
    check_product(2, args.test)
    if args.test:
        check_product(3)
        tests()

