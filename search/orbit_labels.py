"""Verify the row-transitivity obstruction. Python 3.10+ suffices.

With no arguments, check the 13 representatives printed in the note.
Pass a path to the compiled orbit_moves.cpp to reproduce the enumeration
on eight slots and independently classify and check all its output.
"""
import argparse
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import subprocess


# The number of fields distinguishes five loops from one pair and three
# loops. The last column gives the stable size in the label test.
EXAMPLES = """
0123456 0123546 0124356 2103456 1023465 4
0123456 0123546 3120456 4123056 1023465 7
012345 013254 312045 412305 102345 10
012435 013245 312045 210345 532140 12
0124356 0132546 3120456 4123056 0213465 12
0124356 0132546 3120456 4123056 3210465 12
123045 012345 452301 012345 8
123405 012345 012345 352041 2
1234065 0123456 0123456 3520416 2
123450 012345 012345 102345 12
123540 012345 214305 012345 9
123540 012345 412305 012345 3
1235460 0123654 4123056 0123456 28
"""


def inverse(p):
    return tuple(p.index(i) for i in range(len(p)))


def letters(generators):
    """Letters 2j and 2j+1 are inverse to one another."""
    n = len(generators[0][1])
    out = []
    used = set()
    for r, p in generators:
        assert sorted(p) == list(range(n))
        assert not used.intersection({r, p[r]})
        used.update((r, p[r]))
        out.extend(((r, p), (p[r], inverse(p))))
    assert used == set(range(5))
    return out


def canonical(generators, reduce=False):
    """Take a minimum under input permutations, reordering and reversal."""
    n = len(generators[0][1])
    active = set(range(5))
    if reduce:
        used = active.copy()
        while True:
            new = used | {p[i] for i in used for _, p in generators}
            if new == used:
                break
            used = new
    else:
        used = set(range(n))
    best = None
    for first in permutations(active):
        for last in permutations(used - active):
            slots = first + last
            config = []
            for r, p in generators:
                i = slots.index(r)
                q = tuple(slots.index(p[j]) for j in slots)
                config.append(min((i, q), (q[i], inverse(q))))
            key = tuple(sorted(config))
            if best is None or key < best:
                best = key
    return best


def initial_relation(steps):
    """Distinguished tokens are numbered 0 through n-1."""
    return {(i, w, j) for w, (r, p) in enumerate(steps)
            for i, j in enumerate(p) if i != r}


def extend(steps, relation, U, i, R):
    """Add all the equalities forced by one round under the failure hypothesis."""
    n = len(steps[0][1])
    moves = {(x, w): y for x, w, y in relation}
    assert len(moves) == len(relation)
    offset = 1 + max(x for x, w, y in relation)
    assert offset >= n
    start = (U - {i}, i)
    states = [start]
    index = {start: offset}
    edges = set(relation)
    # Grow a finite graph of triples of known tokens and a fourth slot.
    # A new symbolic token is associated with each reachable state.
    for T, k in states:
        for w, (_, p) in enumerate(steps):
            image = frozenset(moves.get((x, w), -1) for x in T)
            if -1 in image:
                continue
            assert len(image) == 3
            dest = (image, p[k])
            if dest not in index:
                index[dest] = offset + len(states)
                states.append(dest)
            edges.add((index[T, k], w, index[dest]))
    # All accepting states must carry distinguished fourth tokens.
    merge = {index[T, k]: k for T, k in states if max(T) < n and T | {k} in R}
    assert offset in merge
    while merge:
        # Merge from higher IDs to lower IDs, keeping distinguished IDs.
        def rename(x):
            while x in merge:
                x = merge[x]
            return x

        edges = {(rename(x), w, rename(y)) for x, w, y in edges}
        merge = {}
        target = {}
        for x, w, y in sorted(edges):
            first = target.setdefault((x, w), y)
            if first != y:
                assert first < y and y >= n
                merge[y] = first
    assert all((y, w ^ 1, x) in edges for x, w, y in edges)
    return edges


def connected(steps, U, i, R):
    """First test. Search the full component for a marked surviving edge."""
    start = (U - {i}, i)
    queue = [start]
    seen = {start}
    for T, k in queue:
        for r, p in steps:
            if r in T:
                continue
            Q = frozenset(p[x] for x in T)
            if r == k and T | {k} in R and Q | {p[k]} in R:
                return True
            dest = (Q, p[k])
            if dest not in seen:
                seen.add(dest)
                queue.append(dest)
    return False


def forced(steps, U, i, R):
    """Second test. A conflict at either round proves a move exists."""
    E = initial_relation(steps)
    for _ in range(2):
        E = extend(steps, E, U, i, R)
        if any((r, w, p[r]) in E for w, (r, p) in enumerate(steps)):
            return True
    return False


def check(generators, test):
    steps = letters(generators)
    n = len(steps[0][1])
    R = {frozenset(U) for U in combinations(range(n), 4)}
    while R:
        new = {U for U in R if all(test(steps, U, i, R) for i in U)}
        if new == R:
            return len(R)
        R = new
    return 0


def examples():
    targets = {}
    for number, line in enumerate(EXAMPLES.strip().splitlines(), 1):
        *words, size = line.split()
        slots = range(5) if len(words) == 5 else (0, 2, 3, 4)
        g = [(s, tuple(map(int, p))) for s, p in zip(slots, words, strict=True)]
        assert check(g, connected) == 0
        actual = check(g, forced)
        assert actual == int(size) > 0
        key = canonical(g, reduce=True)
        assert key not in targets
        targets[key] = (number, actual)
    assert len(targets) == 13
    print("All 13 displayed representatives verified.", flush=True)
    return targets


def run(binary, targets, n):
    counts = Counter()
    seen = set()
    for pairs, expected in enumerate({6: (2, 5, 0), 7: (6, 7, 0), 8: (68, 82, 0)}[n]):
        loops = 5 - 2 * pairs
        text = subprocess.check_output(
            [binary, str(n), str(loops), str(pairs)], text=True)
        lines = text.splitlines()
        assert len(lines) == expected
        for line in lines:
            g = [(int(w[0]), tuple(map(int, w[1:]))) for w in line.split()]
            assert len(g) == pairs + loops and len(g[0][1]) == n
            assert sum(p[r] != r for r, p in g) == pairs
            assert check(g, connected) == 0
            key = canonical(g)
            assert key not in seen
            seen.add(key)
            number, size = targets[canonical(g, reduce=True)]
            # Verify directly on the original slots as well.
            assert check(g, forced) == size
            counts[number] += 1
        print(n, "inputs,", pairs, "pairs,", expected, "survivors all excluded.",
              flush=True)
    if n == 8:
        assert set(counts) == set(range(1, 14))
    print("Multiplicities by representative", [counts[i] for i in range(1, 14)])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the certificate checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", nargs="?", type=Path)
    parser.add_argument("--all", action="store_true", help="Also test 6 and 7 slots.")
    args = parser.parse_args()
    targets = examples()
    if args.binary:
        for n in ([6, 7, 8] if args.all else [8]):
            run(args.binary.resolve(), targets, n)


if __name__ == "__main__":
    main()
