"""Direct tests for the paired-input construction with three vertex colors.
 
Use Python 3 and the standard library. See gated_pairs.pdf for the proofs.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from matched_pairs import EDGES, COLORS, peel, project


def task_rows(i, edge):
    # Color then tag and slot. The role names are red, blue and green.
    return {(z, e, x) for z, palette in zip((3+i, *edge), COLORS)
            for e in palette for x in EDGES[e-1]}


def table(edges):
    vertices = sorted({v for edge in edges for v in edge})
    t = len(edges)
    rows = {(v,) + (0, 0)*t for v in vertices}
    for i, edge in enumerate(edges):
        for z, e, x in task_rows(i, edge):
            rows.add((z,) + (0, 0)*i + (e, x) + (0, 0)*(t-i-1))
    assert len(rows) == 24*t+len(vertices)
    return rows


def graph(k):
    return [(0, 1)]*k+[(0, 2)]*k+[(1, 2)]


def marginal(k):
    G = graph(k)
    F = table(G)
    assert peel(project(x, (0, 1)) for x in F)
    seen = 0
    for triple in combinations(range(2*len(G)+1), 3):
        assert not peel(project(x, triple) for x in F)
        seen += 1
    print(f'k={k}: {len(F)} functions, {seen} triple projections empty')


def color_patterns():
    # Two distinct ordered endpoints per pair. Identify 0,1, or 2 of
    # the endpoints across the pair roles in each possible way.
    for i, j in permutations(range(4), 2):
        if i == 3 or (j == 3 and i != 2):
            continue
        yield [(0, 1), (i, j)]


def square():
    # The seven patterns can require four vertex colors, so shift the
    # two private reds further up in this check. Extra blank colors
    # cannot occur in a minimum-three-move table at five positions.
    sides = []
    for E in color_patterns():
        rows = {(v, 0, 0, 0, 0) for v in range(4)}
        for i, e in enumerate(E):
            for z, a, b in task_rows(1+i, e):
                rows.add((z,)+(0, 0)*i+(a, b)+(0, 0)*(1-i))
        sides.append(rows)
    assert len(sides) == 7
    tested = 0
    # Pair one on each side must contain the opposite color as its
    # slot. The two remaining ordinary sites may be interchanged.
    for F, G in product(sides, repeat=2):
        for order in ((2, 1, 0, 3, 4), (2, 1, 0, 4, 3)):
            other = [project(x, order) for x in G]
            assert not peel(tuple(7*a+b for a, b in zip(x, y))
                            for x in F for y in other)
            tested += 1
    print(tested, 'reduced square alignments checked')


def forcing():
    # Allow either endpoint release for free but forbid the other.
    # No nonempty set of occupied states can then survive. This tests
    # that an isolated actor must be able to request both releases.
    D = task_rows(0, (1, 2))
    for forbidden in (1, 2):
        live = set(D)
        while live:
            old = set(live)
            for i in range(3):
                counts = Counter(x[:i]+x[i+1:] for x in live)
                live = {x for x in live if counts[x[:i]+x[i+1:]] > 1
                        or (i == 1 and x[2] == 0 and x[0] == 3-forbidden)}
            assert old != live
    print('Both endpoint releases forced by direct peeling')


def joint(edges, palette, b):
    # Choose one pair and all b blanks, allowing every assignment of
    # their owners to these actors. A lifted move leaves all other
    # actors unchanged. Color inputs occupy distinct private positions.
    count = 0
    for i, e in enumerate(edges):
        occupied = task_rows(i, e)
        rows = set()
        for z, a, x in occupied:
            for blanks in permutations(palette, b):
                actors = [(z, a, x)] + [(c, 0, 0) for c in blanks]
                for perm in permutations(actors):
                    rows.add((tuple(u[1] for u in perm),
                              tuple(u[2] for u in perm),
                              *(u[0] for u in perm)))
        for p in range(b+3):
            lines = Counter(x[:p]+x[p+1:] for x in rows)
            assert min(lines.values()) >= 2
            count += len(rows)
    t = len(edges)
    total = factorial(t+b)*len(list(combinations(palette, b)))*24**t
    return count, total


def shared_ordinary():
    # Keep both owners on their original pairs. At each tag we allow
    # a free exit on exactly one vertex color, whichever was chosen.
    # This grants every move that the argument leaves open.
    D = task_rows(0, (1, 2))
    checks = 0
    for i, j in product((1, 2), repeat=2):
        def join(x, y):
            return (x[0], y[0], x[3-i], (x[i], y[j]), y[3-j])
        for a, b in product((1, 2), repeat=2):
            rows = {join(x, y): (x, y) for x, y in product(D, repeat=2)}
            live = set(rows)
            while live:
                old = len(live)
                for h in range(5):
                    c = Counter(z[:h]+z[h+1:] for z in live)
                    live = {z for z in live for x, y in [rows[z]]
                            if c[z[:h]+z[h+1:]] > 1
                            or (h == (3 if i == 1 else 2)
                                and x[2] == 0 and x[0] == a)
                            or (h == (3 if j == 1 else 4)
                                and y[2] == 0 and y[0] == b)}
                assert old != len(live), (i, j, a, b)
            checks += 1
    print(checks, 'shared ordinary positions and release choices peeled')

    # Fix both forbidden colors. On the three ordinary positions a
    # side can use its original pair or a single extra visible tag
    # with its slot fixed to zero off the three positions. Additional
    # labels at zero cost are impossible at the root in a vertex color.
    for i, j in product((0, 1), repeat=2):
        def local(u, t):
            p, q = (u, 1) if t else (1, u)
            return {(0, 0, 0), tuple(int(v == 2-u) for v in range(3))} | {
                tuple(e if v == p else x if v == q else 0 for v in range(3))
                for c, e, x in D if c == 1}
        live = peel({tuple(zip(x, y)) for x in local(0, i)
                     for y in local(2, j)})
        assert not any(all(z[h] == 0 for z in word for h in (0, 1))
                       for word in live)
        # No surviving move from two blanks can assign a lone
        # uncovered role at the other actor's private position.
        assert not any(sum(z != (0, 0) for z in word) == 1 and
                       (word[0] == (0, 1) or word[2] == (1, 0))
                       for word in live)
    print('All four tag orders checked at fixed forbidden colors')


def spectra():
    for r in range(2, 14):
        seen = {0}
        for t in range(2, r+1):
            q, s = divmod(r, 2*t+3)
            seen.update((r//t, r-(r+t-1)//t,
                         r-2*(r//(t+1))-min(2, r%(t+1)),
                         r-4*q-2*(s//(t+1))-min(2, s%(t+1))))
        assert set(range(r)) - seen == ({5} if r == 12 else set())
    print('All positive gains through r=13 found except gain 5 at r=12')


def limits(k):
    length = 2*k+3
    cost = [0]
    for r in range(1, 201):
        # Maximum r allowed by a given loss d is obtained by spending
        # two units on a blank whenever possible.
        d = next(x for x in range(1, 2*r+1)
                 if 2*r <= length*(x//2)+3*(x%2))
        q, s = divmod(r, length)
        feasible = 4*q + 2*(s//(k+1)) + min(2, s%(k+1))
        assert feasible-d == (s == k+3), (k, r, d, feasible)
        cost.append(min([cost[r-1]+1] +
                        [cost[r-i]+2 for i in range(2, min(k+1, r)+1)] +
                        ([cost[r-length]+4] if r >= length else [])))
        assert cost[r] == feasible
        if k == 2 and r == 8:
            assert 3*r-d == 19
    return 200


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    for k in (2, 3, 4):
        marginal(k)
    square()
    forcing()
    shared_ordinary()
    spectra()
    checks, amount = joint(graph(2), range(3), 2)
    print(f'k=2: {checks:,} local move tests for {amount:,} seven-factor rows')
    print(f'With a binary square on two more positions: {4*amount:,} rows')
    assert joint(graph(2)[:2], range(2), 1)[0] > 0
    print(sum(limits(k) for k in range(2, 102)), 'integer bounds checked')
    print('All checks passed.')
