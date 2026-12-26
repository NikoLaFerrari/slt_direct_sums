"""Binary linear lifts of finite move graphs. See linear_lifts.pdf.

Run --test with construct.py nearby. Use --example to write a JSON graph.
For a file, specify k (the forbidden projection size) and optionally a
limit on visited relation spaces. Zero means no limit. The search is
complete for this additive model when it runs to completion.
"""

from collections import defaultdict
from itertools import combinations
import argparse
import json
import random


def remainder(basis, x):
    """Normal form modulo the span. Vectors are bit masks, pivots high."""
    low = 0
    while x:
        j = x.bit_length() - 1
        if j in basis:
            x ^= basis[j]
        else:
            low |= 1 << j
            x ^= 1 << j
    return low


def insert(basis, x):
    while x:
        j = x.bit_length() - 1
        if j not in basis:
            basis[j] = x
            return
        x ^= basis[j]


def echelon(masks):
    basis = {}
    for x in masks:
        insert(basis, x)
    return basis


def canonical(basis):
    return tuple((1 << j) ^ remainder(basis, basis[j] ^ (1 << j))
                 for j in sorted(basis))


class Projection:
    """One connected component of ordered k-slot positions."""

    def __init__(self, graph, k, start, todo):
        self.m = graph.m
        self.k = k
        self.cycles = {}
        self.states = [start]
        self.potential = {start: 0}
        self.root = {}
        self.marks = []
        for j, state in enumerate(self.states):
            u, slots = state
            node = (u, tuple(sorted(slots)))
            todo.discard(node)
            self.root.setdefault(node, j)
            x = self.potential[state]
            self.marks.append((x, node))
            for i, v, p, e in graph.out[u]:
                target = v, tuple(p[t] for t in slots)
                y = x
                if i in slots:
                    y ^= 1 << (e + graph.m * slots.index(i))
                if target not in self.potential:
                    self.potential[target] = y
                    self.states.append(target)
                else:
                    insert(self.cycles, y ^ self.potential[target])

    def directions(self, basis):
        """Return the constraints testing each of the k directions."""
        span = self.cycles.copy()
        for i in range(self.k):
            for x in basis.values():
                insert(span, x << (i*self.m))
        values = [remainder(span, x) for x, _ in self.marks]
        for i in range(self.k):
            yield Direction(self, basis, span, values, i)


class Direction:
    """Map one copy of the label space to the quotient by closed walks."""

    def __init__(self, proj, basis, span, values, i):
        image = {}
        self.kernel = []
        for j in range(proj.m):
            if j in basis:
                continue
            x = remainder(span, 1 << (j + i*proj.m))
            y = 1 << j
            while x:
                b = x.bit_length() - 1
                if b not in image:
                    image[b] = x, y
                    break
                a, c = image[b]
                x ^= a
                y ^= c
            if not x:
                self.kernel.append(y)

        def split(x):
            z, y = 0, 0
            while x:
                b = x.bit_length() - 1
                if b in image:
                    a, c = image[b]
                    x ^= a
                    y ^= c
                else:
                    z |= 1 << b
                    x ^= 1 << b
            return z, y

        self.groups = defaultdict(set)
        self.starts = {}
        for j, ((_, node), x) in enumerate(zip(proj.marks, values)):
            key, label = split(x)
            self.groups[key].add((node, label))
            if proj.root[node] == j:
                self.starts[node] = key, label

    def demands(self, node, alive):
        """All labels which must vanish to remove this move to alive."""
        key, a = self.starts[node]
        changes = {a ^ b for target, b in self.groups[key]
                   if target in alive and a != b}
        changes.update(self.kernel)
        return changes


class LimitReached(Exception):
    pass


class Lift:
    """A connected graph. Each edge changes a slot and permutes the frame.

    An edge in zero is silent on this side. Other edge vectors must be
    nonzero. Supply the four entries [source, slot, target, permutation]
    for each edge in one orientation only. All indices start at zero.
    """
    def __init__(self, edges, k, zero=()):
        if not edges:
            raise ValueError("An edge list is required")
        self.edges = edges
        self.d = len(edges[0][3])
        self.m = len(edges)
        if not 1 <= k <= self.d:
            raise ValueError("Use 1 <= k <= number of slots")
        self.k = k
        self.zero = set(zero)
        if not self.zero <= set(range(self.m)):
            raise ValueError("Bad silent edge number")
        self.nonzero = set(range(self.m)) - self.zero
        self.out = defaultdict(list)
        for e, (u, i, v, p) in enumerate(edges):
            if (min(u, v) < 0 or i not in range(self.d)
                    or sorted(p) != list(range(self.d))):
                raise ValueError("Invalid edge")
            q = tuple(p.index(j) for j in range(self.d))
            self.out[u].append((i, v, tuple(p), e))
            self.out[v].append((p[i], u, q, e))
        todo = [0]
        seen = {0}
        for u in todo:
            for _, v, _, _ in self.out[u]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
        if len(seen) != len(self.out) or seen != set(range(len(seen))):
            raise ValueError("Use a connected graph on consecutive types")
        self.nodes = frozenset((v, u) for v in seen
                               for u in combinations(range(self.d), k))
        self.components = []
        todo = set(self.nodes)
        while todo:
            self.components.append(Projection(self, k, min(todo), todo))
        self.visited = set()

    def valid(self, basis):
        return all(remainder(basis, 1 << j)
                   for j in basis.keys() & self.nonzero) and all(
            remainder(basis, 1 << j) == 0 for j in self.zero)

    def test(self, basis):
        """Return the largest stable family, deletion counts and maps."""
        directions = [d for proj in self.components for d in proj.directions(basis)]
        alive = self.nodes
        layers = []
        while alive:
            gone = set()
            for d in directions:
                if d.kernel:
                    continue
                gone.update(u for u in d.starts if u in alive
                            and not d.demands(u, alive))
            if not gone:
                break
            layers.append(len(gone))
            alive -= gone
        return alive, layers, directions

    def search(self, limit=0):
        """Return a relation basis or None. Raise LimitReached on timeout."""
        self.visited.clear()
        stack = [echelon(1 << j for j in self.zero)]
        while stack:
            basis = stack.pop()
            key = canonical(basis)
            if key in self.visited:
                continue
            if limit and len(self.visited) >= limit:
                raise LimitReached
            self.visited.add(key)
            alive, _, directions = self.test(basis)
            if not alive:
                return basis
            choices = {}
            for d in directions:
                done = set()
                for u, (bucket, _) in d.starts.items():
                    if u not in alive or bucket in done:
                        continue
                    done.add(bucket)
                    nxt = basis.copy()
                    for value in d.demands(u, alive):
                        insert(nxt, value)
                    assert len(nxt) > len(basis)
                    if self.valid(nxt):
                        choices[canonical(nxt)] = nxt
            for key in sorted(choices, key=lambda a: (len(a), a), reverse=True):
                if key not in self.visited:
                    stack.append(choices[key])
        return None

    def rows(self, basis, limit=100000):
        """Optional explicit expansion. The limit counts lifted states."""
        if not self.valid(basis):
            raise ValueError("A required move collapsed or a silent edge changed")
        inc = [remainder(basis, 1 << j) for j in range(self.m)]
        todo = [(0, (0,)*self.d, tuple(range(self.d)))]
        seen = set(todo)
        rows = set()
        for u, x, p in todo:
            rows.add(x)
            for i, v, q, e in self.out[u]:
                y = list(x)
                y[p.index(i)] ^= inc[e]
                state = v, tuple(y), tuple(q[t] for t in p)
                if state not in seen:
                    if limit and len(todo) >= limit:
                        raise LimitReached
                    seen.add(state)
                    todo.append(state)
        return rows


def example():
    """The three lists join types by changes of A, X, Z respectively.
    At the four loops on A, the two slots numbered 1 and 3 swap.
    """
    groups = [
        [(0, 0), (8, 8), (1, 1), (9, 9), (2, 14), (10, 6), (3, 11),
         (4, 7), (12, 15), (5, 15), (13, 7)],
        [(0, 4), (8, 12), (1, 3), (9, 11), (2, 5), (10, 13), (6, 7), (14, 15)],
        [(0, 1), (8, 9), (2, 3), (10, 11), (4, 5), (12, 13), (6, 14), (7, 15)]
    ]
    edges = [(u, i, v, [0, 3, 2, 1] if u == v else [0, 1, 2, 3])
             for i, pairs in enumerate(groups) for u, v in pairs]
    return {"edges": edges, "k": 3}


def all_spaces(m):
    """Enumerate all subspaces by adding vectors. Tiny test graphs only."""
    todo = [{}]
    seen = {()}
    for basis in todo:
        for x in range(1, 1 << m):
            nxt = basis.copy()
            insert(nxt, x)
            key = canonical(nxt)
            if key not in seen:
                seen.add(key)
                todo.append(nxt)
    return todo


def random_test():
    import construct
    rng = random.Random(10561)
    spaces = {m: all_spaces(m) for m in range(1, 5)}
    assert [len(t) for t in spaces.values()] == [2, 5, 16, 67]
    expanded = 0
    yes = 0
    for _ in range(120):
        n = rng.randint(2, 3)
        k = rng.randint(1, n)
        m = rng.randint(1, 4)
        vertices = rng.randint(1, min(m+1, 3))
        edges = []
        for j in range(m):
            if j < vertices-1:
                u, v = j, j+1
            else:
                u, v = rng.randrange(vertices), rng.randrange(vertices)
            p = rng.sample(range(n), n)
            edges.append((u, rng.randrange(n), v, p))
        zero = [i for i in range(m) if rng.randrange(4) == 0]
        g = Lift(edges, k, zero)
        possible = False
        for basis in spaces[m]:
            if not g.valid(basis):
                continue
            stable, _, _ = g.test(basis)
            possible |= not stable
            if m <= 3 or rng.randrange(12) == 0:
                rows = g.rows(basis)
                core = next(construct.projections(rows, k), None)
                assert bool(core) == bool(stable)
                expanded += 1
        found = g.search()
        assert possible == (found is not None)
        if found is not None:
            yes += 1
            assert not g.test(found)[0]
    print(f"Exhaustive comparison on 120 graphs, {yes} feasible")
    print(f"Explicit comparisons on {expanded} lifts")


def self_test():
    import construct
    g = Lift(**example())
    b = g.search()
    assert b is not None
    h = g.rows(b)
    assert len(h) == 256 and construct.dimension(h) == 2
    assert [len(set(v)) for v in zip(*h)] == [48, 3, 24, 3]
    assert construct.active_counts(list(h)) == {3: 256}
    assert g.test(b)[1] == [44, 6, 4, 4, 4, 2]
    print(f"Example with {len(h)} rows found in {len(g.visited)} spaces")
    print("Relation masks", *canonical(b))
    left = [w + (0,) for w in h]
    right = [w[:2] + (0, w[3], w[2]) for w in h]
    paired = construct.Product(left, right).solve()
    assert paired.history == [65536, 32768]
    joint = {tuple(zip(x, y)) for x, y in paired.pairs()}
    assert len(joint) == 32768 and construct.peel(joint) == joint
    print(f"Joint pseudocube of {len(joint)} rows on five inputs")
    random_test()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?")
    parser.add_argument("--test", action="store_true")
    parser.add_argument("--example", action="store_true")
    parser.add_argument("--limit", type=int, default=0,
                        help="maximum number of relation spaces")
    parser.add_argument("--rows", type=int,
                        help="expand the answer with this state limit")
    args = parser.parse_args()
    if args.example:
        print(json.dumps(example(), separators=(",", ":")))
    elif args.test:
        if not __debug__:
            raise RuntimeError("Run without -O for the certificate checks")
        self_test()
    elif args.file:
        with open(args.file, encoding="utf-8") as file:
            g = Lift(**json.load(file))
        try:
            b = g.search(args.limit)
        except LimitReached:
            print("Unknown, relation space limit reached")
            return 2
        print("Visited", len(g.visited))
        if b is None:
            print("No lift in this binary additive model")
            return 1
        print("Relation masks", *canonical(b))
        print("Deleted layers", g.test(b)[1])
        if args.rows is not None:
            try:
                h = g.rows(b, args.rows)
            except LimitReached:
                print("Lift certified, explicit expansion exceeds the state limit")
            else:
                print(f"{len(h)} rows with widths", *(len(set(v)) for v in zip(*h)))
    else:
        parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
