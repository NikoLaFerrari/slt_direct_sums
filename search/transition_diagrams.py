"""Finite transition diagrams for DS products. See transition_diagrams.pdf.

Python 3.10+, standard library. Use --test for independent path checks
and --example to write a JSON input to standard output. For a diagram
file run this program with FILE K [K ...], specifying the forbidden
projection size of each side. The realization theorem is existential.
This program never constructs the finite covering group.
"""

from collections import Counter, defaultdict, deque
from itertools import combinations, product
import argparse
import json
import random


class Diagram:
    """One generator per edge. Tokens are local nonnegative integers.
    Each map is a list of images of 0,1,..., with -1 for undefined.
    Trailing undefined entries may be omitted. The inverse is implicit.
    """
    def __init__(self, types, slots, sides, edges=()):
        if min(types, slots, sides) < 1:
            raise ValueError("Nonempty sets of types, slots and sides required")
        self.n, self.d, self.s = types, slots, sides
        self.out = [[] for _ in range(self.n)]
        self.edges = []
        for e in edges:
            self.add(*e)

    def export(self):
        return dict(types=self.n, slots=self.d, sides=self.s, edges=self.edges)

    def add(self, v, w, perm, maps):
        if not (0 <= v < self.n and 0 <= w < self.n):
            raise ValueError("Bad endpoints")
        if sorted(perm) != list(range(self.d)):
            raise ValueError("Bad permutation")
        if len(maps) != self.s or any(len(m) != self.d for m in maps):
            raise ValueError("Wrong number of maps")
        t = 2 * len(self.edges)
        f = [[{} for _ in perm] for _ in maps]
        b = [[{} for _ in perm] for _ in maps]
        for h, layer in enumerate(maps):
            for i, images in enumerate(layer):
                for x, y in enumerate(images):
                    if type(y) is not int or y < -1:
                        raise ValueError("Bad token")
                    if y < 0:
                        continue
                    if y in b[h][perm[i]]:
                        raise ValueError("Map fails injectivity")
                    f[h][i][x] = y
                    b[h][perm[i]][y] = x
        inv = tuple(perm.index(i) for i in range(self.d))
        self.out[v].append((t, w, tuple(perm), f))
        self.out[w].append((t ^ 1, v, inv, b))
        self.edges.append((v, w, perm, maps))

    def degrees(self, sides=None):
        """Slots where an outgoing letter is a move on the given sides."""
        sides = tuple(range(self.s) if sides is None else sides)
        if not sides or not set(sides) <= set(range(self.s)):
            raise ValueError("Invalid choice of sides")
        result = []
        for edges in self.out:
            active = set()
            for _, _, _, maps in edges:
                bad = [i for i in range(self.d)
                       if any(maps[h][i].get(0) != 0 for h in sides)]
                if len(bad) == 1:
                    active.add(bad[0])
            result.append(active)
        return result

    def roots(self, k):
        if not 2 <= k <= self.d:
            raise ValueError("Projection size must be in [2, slots]")
        return {(v, u) for v in range(self.n)
                for u in combinations(range(self.d), k)}

    @staticmethod
    def mark(v, u, i):
        return v, i, tuple((j, 0) for j in u if j != i)

    def components(self, side, k):
        """Keep k-1 tokens. Only the slot of the omitted token is tracked."""
        if not 0 <= side < self.s:
            raise ValueError("Bad side")
        todo = {self.mark(v, u, i): ((v, u), i) for v, u in self.roots(k)
                for i in u}
        while todo:
            start = next(iter(todo))
            index = {start: 0}
            states = [start]
            marked, adj = {}, []
            for t, state in enumerate(states):
                if state in todo:
                    marked[t] = todo.pop(state)
                adj.append([])
                v, i, others = state
                for _, w, p, layers in self.out[v]:
                    m = layers[side]
                    if any(x not in m[j] for j, x in others):
                        continue
                    new = w, p[i], tuple(sorted((p[j], m[j][x])
                                                 for j, x in others))
                    if new not in index:
                        index[new] = len(states)
                        states.append(new)
                    adj[t].append((index[new], m[i]))
            yield marked, adj

    @staticmethod
    def consistent(adj, live):
        """Trim unmarked leaves, then propagate the omitted token."""
        deg = list(map(len, adj))
        queue = deque(i for i, v in enumerate(deg) if v <= 1 and i not in live)
        while queue:
            i = queue.popleft()
            deg[i] = -1
            for j, _ in adj[i]:
                if deg[j] >= 0:
                    deg[j] -= 1
                    if deg[j] == 1 and j not in live:
                        queue.append(j)
        values = {i: 0 for i in live}
        stack = list(live)
        while stack:
            i = stack.pop()
            for j, m in adj[i]:
                if deg[j] < 0:
                    continue
                x = m.get(values[i])
                if x is None:
                    return False
                if j not in values:
                    values[j] = x
                    stack.append(j)
                elif values[j] != x:
                    return False
        return True

    def peel(self, side, k):
        """Return the largest stable family, and simultaneous deletion sizes."""
        nodes = self.roots(k)
        active = list(self.components(side, k))
        layers = []
        while nodes:
            gone, left = set(), []
            for marked, adj in active:
                live = {t: v for t, (v, _) in marked.items() if v in nodes}
                if not live:
                    continue
                if self.consistent(adj, live):
                    gone.update(live.values())
                else:
                    left.append((marked, adj))
            if not gone:
                break
            active = left
            layers.append(len(gone))
            nodes -= gone
        return nodes, layers

    def reachable(self, side, start, j):
        """Independent BFS. Retain the last letter to enforce reduction."""
        v, u = start
        todo = [(self.mark(v, u, j), 0, -1)]
        seen = set(todo)
        goals = set()
        for (v, i, others), x, last in todo:
            if x != 0 and all(y == 0 for _, y in others):
                goals.add((v, tuple(sorted([i] + [a for a, _ in others]))))
            for t, w, p, layers in self.out[v]:
                if t == (last ^ 1):
                    continue
                m = layers[side]
                if any(y not in m[a] for a, y in others):
                    continue
                z = tuple(sorted((p[a], m[a][y]) for a, y in others))
                key = (w, p[i], z), m[i].get(x, -1), t
                if key not in seen:
                    todo.append(key)
                    seen.add(key)
        return goals

    def direct(self, side, k):
        nodes = self.roots(k)
        moves = {(v, i): self.reachable(side, v, i)
                 for v in nodes for i in v[1]}
        layers = []
        while nodes:
            gone = {v for v in nodes if any(not (moves[v, i] & nodes)
                                            for i in v[1])}
            if not gone:
                break
            layers.append(len(gone))
            nodes -= gone
        return nodes, layers


def switch_example(joint=True):
    """Quotient the one-switch example by slot and label involutions."""
    import switch_graphs
    seed = switch_graphs.one_switch()
    reps = sorted(w for w in seed if w[0] == 0 or w[0] == 2 and w[2] == 0)

    def put(r, h, own):
        a, x, z = r
        row = [a + 3 * own, 0, 0, 0, 0]
        row[own + 1] = x
        row[3 + h] = z
        return tuple(row)

    sides = 2 if joint else 1
    slots = sides + 3
    rows = [tuple(put(r, h, h)[:slots] for h, r in enumerate(pair))
            for pair in product(reps, repeat=sides)]
    diagram = Diagram(len(rows), slots, sides)

    def label(h, i, x, sym):
        flip = sym[h + 1]
        if i == 0:
            a = x % 3
            return 3 * ((x // 3) ^ sym[0]) + (1 - a if flip and a != 2 else a)
        if i == 3 + h and x != 2 and flip:
            return 1 - x
        return x

    def labels(h, i, x):
        size = 6 if i == 0 else (3 if i <= 2 or i == 3 + h else 1)
        return [x] + [y for y in range(size) if y != x]

    for sym in product(range(2), repeat=sides + 1):
        p = list(range(slots))
        if sym[0]:
            p[1], p[2] = p[2], p[1]
        for v, source in enumerate(rows):
            moved = [tuple(label(h, i, x, sym) for i, x in enumerate(r))
                     for h, r in enumerate(source)]
            for w in range(v, len(rows)):
                target = rows[w]
                if sum(any(r[i] != z[p[i]] for r, z in zip(moved, target))
                       for i in p) != 1:
                    continue
                maps = []
                for h, (r, z) in enumerate(zip(source, target)):
                    level = []
                    for i, x in enumerate(r):
                        dst = labels(h, p[i], z[p[i]])
                        level.append([dst.index(label(h, i, y, sym))
                                      for y in labels(h, i, x)])
                    maps.append(level)
                diagram.add(v, w, p, maps)
    return diagram


def partial_example():
    """A bridge to a loop. Reduction is essential at the loop vertex."""
    g = Diagram(2, 2, 1)
    g.add(0, 1, [0, 1], [[[], [0]]])
    g.add(1, 1, [0, 1], [[[0], []]])
    return g


def random_diagram(rng):
    n, d = rng.randint(1, 4), rng.randint(2, 4)
    g = Diagram(n, d, 1)
    for _ in range(rng.randint(1, 7)):
        p = list(range(d))
        rng.shuffle(p)
        maps = []
        for _ in p:
            a = list(range(2))
            rng.shuffle(a)
            if rng.randrange(2):
                j = a.index(0)
                a[j], a[0] = a[0], a[j]
            maps.append([x if rng.randrange(4) else -1 for x in a])
        g.add(rng.randrange(n), rng.randrange(n), p, [maps])
    return g


def report(g, sizes):
    if len(sizes) != g.s:
        raise ValueError("Provide one projection size for each side")
    moves = Counter(map(len, g.degrees()))
    print(f"{g.n} types, {len(g.edges)} generators, {g.d} slots")
    print(f"Joint move counts {dict(moves)}")
    success = min(moves) == g.d
    for side, k in enumerate(sizes):
        nodes, layers = g.peel(side, k)
        print(f"Side {side}, k={k}, removed {layers}, stable {len(nodes)}")
        success &= not nodes
    print("Product certified" if success else "Product test failed")
    return success


def test():
    g = partial_example()
    assert g.peel(0, 2) == (set(), [1, 1]) == g.direct(0, 2)
    # A reduced two-edge path through an already deleted type is valid.
    g.add(0, 1, [0, 1], [[[], [0]]])
    assert len(g.peel(0, 2)[0]) == 1
    assert g.peel(0, 2) == g.direct(0, 2)
    rng = random.Random(971)
    count = 0
    for _ in range(150):
        g = random_diagram(rng)
        for k in range(2, g.d + 1):
            assert g.peel(0, k) == g.direct(0, k)
            count += 1
    print(f"Checked {count} random projection tests by independent BFS")
    g = switch_example(False)
    assert min(map(len, g.degrees())) == 3
    assert g.peel(0, 3) == g.direct(0, 3)
    assert not g.peel(0, 3)[0] and g.peel(0, 2)[0]
    print("Single side", g.n, len(g.edges), g.peel(0, 3)[1])
    g = switch_example()
    assert report(g, [3, 3])
    for h in range(2):
        assert g.peel(h, 2)[0]
    assert Diagram(**json.loads(json.dumps(g.export()))).peel(0, 3) == g.peel(0, 3)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?")
    parser.add_argument("k", nargs="*", type=int)
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--example", action="store_true")
    args = parser.parse_args()
    if args.example:
        print(json.dumps(switch_example().export(), separators=(",", ":")))
    elif args.test:
        test()
    elif args.file:
        with open(args.file, encoding="utf-8") as file:
            diagram = Diagram(**json.load(file))
        raise SystemExit(0 if report(diagram, args.k) else 1)
    else:
        parser.print_help()
