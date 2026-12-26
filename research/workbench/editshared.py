from pathlib import Path
p=Path("project/search/shared_color.py")
s=p.read_text()
a=s.index('    """Every nonempty four-move')
b=s.index('    from collections import deque',a)
s=s[:a]+'''    """Check that omitting any terminal cell clears its entire gate.

    Deletion here uses a threshold of four moves in the actual marginal.
    A gate has a fixed color and fixed slot assignments.
    """
'''+s[b:]
s=s.replace("        drop = {t}\n        while todo:\n            u = todo.popleft()\n", "        drop = set()\n        scheduled = {t}\n        while todo:\n            u = todo.popleft()\n            drop.add(u)\n")
s=s.replace("                    if degree[v] < 4:\n                        todo.append(v)\n                        drop.add(v)", "                    if degree[v] < 4 and v not in scheduled:\n                        todo.append(v)\n                        scheduled.add(v)")
a=s.index('        for t in indices:')
b=s.index('\n\ndef tail_numbers',a)
s=s[:a]+'''        if z < 2:
            tails = tail_numbers(z)
            indices = {t for t in indices if H[t][0][1] not in tails}
        assert len(indices) == 4*23
        for t in indices:
            assert indices <= deleted(t)
        shadow = {tuple(H[t][j0] for j0 in (0, 1+i, 4+j)) for t in indices}
        assert construct.peel(shadow)
'''+s[b:]
a=s.index('\ndef test_graphs')
s=s[:a]+r'''
def distance(r, s, L):
    m = 2*L-1
    return min(m-abs(r-s), 2*m-r-s)


def layers(L, explicit=False):
    """Check the peeling schedule by simulating both path coordinates."""
    path = range(2*L)
    current = set(product(path, repeat=2))
    t = 0

    def other(r):
        return r+1 if r % 2 else r-1

    while current:
        keep = {(r, s) for r, s in current
                if (r ^ 1, s) in current and (r, s ^ 1) in current
                and ((r, s) == (0, 0) or (other(r), s) in current
                     or (r, other(s)) in current
                     or (other(r), other(s)) in current)}
        assert current - keep == {(r, s) for r, s in current if distance(r, s, L) == t}
        current = keep
        t += 1
    assert t == 2*L
    if explicit:
        # Enumerate the actual rows of the two path blocks with opposite
        # slot assignments and compare their deletion times.
        words = {}
        for r, s in product(path, repeat=2):
            for j in (0, 1):
                X = sw.put(r//2, (r+1)//2, j)
                Y = sw.put(s//2, (s+1)//2, 1-j)
                words[tuple(zip(X, Y))] = distance(r, s, L)
        live = set(words)
        for t in path:
            counts = [Counter(w[:i]+w[i+1:] for w in live) for i in range(3)]
            keep = {w for w in live if all(c[w[:i]+w[i+1:]] > 1
                                           for i, c in enumerate(counts))}
            assert live - keep == {w for w in live if words[w] == t}
            live = keep
        assert not live


def first_step(L=1):
    """Simultaneous first step on the full product via bit sets."""
    G, K, cells = bounded(L)
    H = list(sw.expand(corners(G, K, cells), 2))
    left = [w + (0,) for w in H]
    right = [w[:-1] + (0, w[-1]) for w in H]
    bits = [(1 << len(H))-1]*len(H)
    for i in range(8):
        joint = construct.Product(left, right)
        joint.step(construct.lines(left, i), construct.shift_masks(right, i))
        bits = [x & y for x, y in zip(bits, joint.bits)]
    valid = defaultdict(int)
    for j, w in enumerate(H):
        if w[3][1] < L:
            valid[1-w[0][0], 1-w[3][0]] |= 1 << j
    for v, w in zip(bits, H):
        assert v == (valid[w[0][0], w[3][0]] if w[3][1] < L else 0)
    assert sum(v.bit_count() for v in bits) == 4*(64*L)**2
    print(f"Simultaneous first step checked on {len(H)**2} joint rows")


''' +s[a:]
s=s.replace('        test_graphs()','        first_step()\n        for L in range(1, 21):\n            layers(L, True)\n        test_graphs()')
p.write_text(s)

