"""Exact checks for line_sums.pdf. Python 3.10+ without -O."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, count, product
from math import comb
from random import Random

import construct
from private_input import expanded
from private_paths import missing, relations


def dependencies(columns):
    """Basis of the kernel over GF(2), using columns indexed by finite sets."""
    indices, pivots, basis = {}, {}, []
    for j, labels in enumerate(columns):
        vec = 0
        for label in labels:
            vec ^= 1 << indices.setdefault(label, len(indices))
        witness = 1 << j
        while vec:
            pivot = vec.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = vec, witness
                break
            v, w = pivots[pivot]
            vec ^= v
            witness ^= w
        if not vec:
            basis.append(witness)
    return basis


def rank(cols):
    return len(cols) - len(dependencies(cols))


def indicators(word, order):
    return {(a, tuple(word[i] for i in a))
            for a in combinations(range(len(word)), order)}


def moment(rows, order):
    return rank([indicators(w, order) for w in rows])


def lines(rows):
    by_key = defaultdict(set)
    for w in rows:
        for i in range(len(w)):
            by_key[i, w[:i] + w[i+1:]].add(w)
    return list(by_key.values())


def components(rows):
    adj = defaultdict(set)
    for line in lines(rows):
        for w in line:
            adj[w].update(line)
    left = set(rows)
    while left:
        todo = [left.pop()]
        for w in todo:
            todo.extend(adj[w] & left)
            left.difference_update(adj[w])
        yield set(todo)


def line_data(table):
    rows = sorted(table)
    d = len(rows[0])
    kernels = dependencies(indicators(w, d-1) for w in rows)
    mask = 0
    for v in kernels:
        mask |= v
    union = {w for i, w in enumerate(rows) if mask >> i & 1}
    return len(kernels), union


def excess(table):
    return sum(max(0, len(line)-2) for line in lines(table))


def verify(table, rational=False):
    """Check all the input counts and the inequalities on the components."""
    assert table and not missing(table)
    for rows in components(table):
        d = len(next(iter(rows)))
        n = len(rows)
        nu, union = line_data(rows)
        k = len(list(components(union)))
        assert 2*nu <= excess(union) + 2*k
        if 2*nu == excess(union) + 2*k:
            assert all(len(line) % 2 == 0 for line in lines(union))
        ranks = [moment(rows, j) for j in range(1, d-1)]
        assert ranks[0] == sum(len(set(col)) for col in zip(*rows)) - d + 1
        if rational:
            words = sorted(rows)
            q = [n-len(relations(words, j)) for j in range(1, d)]
            assert q == ranks + [n-nu]
        a = d-2
        twice = 2*sum(ranks) - a*n
        assert twice <= 2*nu-2-excess(rows)
        if not union or union == rows:
            assert twice <= 0
            if not twice:
                assert all(len(line) % 2 == 0 for line in lines(rows))
        else:
            assert twice*(1+a*2**d) <= a*(n-2**(d+1))
        if d == 3:
            assert 9*ranks[0] < 5*n
            assert 2*ranks[0] <= n or 9*ranks[0] <= 5*n-8


def tree_example(d, r, seed=None):
    """Start with an alternating path, or a seeded properly colored tree."""
    rng = Random(seed)
    labels = count(1)
    words = [(0,) * d]
    free = {(0, i) for i in range(d)}
    while len(words) < r:
        j = len(words)
        if seed is None:
            v, i = j-1, (j-1) % 2
        else:
            v, i = rng.choice(sorted(free))
        w = words[v]
        words.append(w[:i] + (next(labels),) + w[i+1:])
        free.remove((v, i))
        free.update((j, k) for k in range(d) if k != i)
    assert {(words[j], i) for j, i in free} == missing(words)
    cubes = set()
    for j, i in sorted(free):
        alphabets = [(next(labels) if h == i else c, next(labels))
                     for h, c in enumerate(words[j])]
        cubes.update(product(*alphabets))
    return set(words), cubes


def check_tree(d, r, seed=None, rational=False):
    tree, cubes = tree_example(d, r, seed)
    table = tree | cubes
    k = (d-2)*r + 2
    assert len(table) == r + 2**d*k
    assert len(list(components(table))) == 1
    assert len(list(components(cubes))) == k
    assert line_data(table) == (k, cubes)
    assert excess(table) == k
    for j in range(1, d):
        assert moment(table, j) == r + k*sum(comb(d, i) for i in range(j+1))
    verify(table, rational=rational)
    if seed is None:
        print("Tree inputs", d, "vertices", r, "rows", len(table),
              "rank", moment(table, 1), "line nullity", k)


def xi(x):
    return {(-1, 0)} | {(i, c) for i, c in enumerate(x) if c}


def check_slots(table, split):
    """Compute (5) and the graph bounds, including an explicit kernel check."""
    by_y, by_e = defaultdict(set), defaultdict(set)
    columns = []
    for row in table:
        x, y = row[:split], row[split:]
        assert len(y) == 3
        by_y[y].add(x)
        col = {(0, y, a) for a in xi(x)}
        if sum(bool(c) for c in x) == 2:
            by_e[x].add(y)
            col.update((1, x, a) for a in indicators(y, 1))
        columns.append(col)
    assert not dependencies(columns)
    assert construct.dimension(table) <= 3
    for e, ty in by_e.items():
        assert not missing(ty)
        for y in ty:
            assert all((e, j) not in missing(by_y[y])
                       for j, c in enumerate(e) if c)
    lhs, gaps, count_y = 0, 0, 0
    for y, rows in by_y.items():
        edges = [e for e in rows if e in by_e]
        if not edges:
            continue
        count_y += 1
        base = rows - set(edges)
        assert rank(list(map(xi, base))) == len(base)
        dy = rank(list(map(xi, rows))) - len(base)
        lhs += dy
        singles = {z for x in base for z in xi(x) if z[0] >= 0}
        unsupported, counts = Counter(), Counter()
        for e in edges:
            ends = xi(e)-{(-1, 0)}
            counts[len(ends & singles)] += 1
            unsupported.update(ends-singles)
        assert not unsupported or min(unsupported.values()) >= 2
        g, b = counts[0], counts[2]
        delta = int((0,)*split not in base and b+g > 0)
        assert 2*len(unsupported) <= len(edges)-b+g
        assert dy <= len(unsupported)+delta
        gaps += bool(g)
    rhs = sum(len(t) - moment(t, 1) for t in by_e.values())
    assert 9*lhs >= 9*rhs > 4*sum(map(len, by_e.values()))
    return count_y, len(by_e), gaps, lhs, rhs


def local():
    for n in (156, 164):
        table = {tuple(0 if i < 2 and a == (0, ()) else a
                       for i, a in enumerate(row)) for row in expanded(n, 2)}
        result = check_slots(table, 2)
        print("H", n, "triples, layers, gaps, LHS, RHS", result)
        expected = {156: (216, 48, 152, 528, 436), 164: (216, 42, 152, 576, 478)}
        assert result == expected[n]


def additional():
    from choice_cubes import chain
    for d, r in [(3, 15), (4, 5), (5, 3)]:
        for seed in range(5):
            check_tree(d, r, seed)
    # A tree of three binary cubes with two shared lines of size four.
    glued = (set(product((0, 1), repeat=3))
             | set(product((2, 3), (0, 2), (0, 2)))
             | set(product((1, 4), (2, 3), (1, 4))))
    assert not missing(glued)
    assert excess(glued) == 4 and line_data(glued) == (3, glued)
    assert len(list(components(glued))) == 1
    verify(glued, rational=True)
    for m in (1, 2, 5):
        common, pairs = chain(m)
        full = common.union(*pairs)
        assert line_data(full) == (0, set())
        verify(full)
        for choices in product(*pairs):
            core = common.union(choices)
            assert all(not construct.peel(core-{w}) for w in core)
            verify(core)
    print("15 further trees, a union of thin pieces and 38 minimal pseudocubes checked.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    for dim, size in [(3, 1), (3, 2), (3, 9), (4, 1), (5, 1)]:
        check_tree(dim, size, rational=(dim <= 4))
    local()
    if args.test:
        additional()

