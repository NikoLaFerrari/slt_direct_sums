"""Check which projected residual pairs are forced by a pure label at a context."""
from itertools import combinations
from functools import lru_cache
import json

@lru_cache(None)
def forest(edges):
    groups = {}
    for x, y in edges:
        a = (0, x)
        b = (1, y)
        ax = groups.setdefault(a, {a})
        by = groups.setdefault(b, {b})
        if ax is by:
            return False
        merged = ax | by
        for v in merged:
            groups[v] = merged
    return True

def obstruction(words, kinds, minimum=3):
    axes = range(len(kinds))
    n = len(words)
    neighbors = [[sum((1 << j for j, v in enumerate(words) if all((w[k] == v[k] for k in axes if k != i)) and w[i] != v[i])) for i in axes] for w in words]

    def core(state):
        prior = -1
        while state != prior:
            prior = state
            for k, w in enumerate(words):
                if not state >> k & 1:
                    continue
                active = [bool(m & state) for m in neighbors[k]]
                if sum(active) < minimum or any((t == 'T' and x < 2 and (not a) for t, x, a in zip(kinds, w, active))):
                    state ^= 1 << k
        return state
    allrows = (1 << n) - 1
    for i, j in combinations(axes, 2):
        pairs = {(w[i], w[j]) for w in words}
        missing = {p: core(sum((1 << k for k, w in enumerate(words) if (w[i], w[j]) != p))) for p in pairs}
        for h in range(n):
            forced = tuple(sorted((p for p, r in missing.items() if not r >> h & 1)))
            if not forest(forced):
                return True
    return False
if __name__ == '__main__':
    import argparse
    from pathlib import Path
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('shape')
    p.add_argument('contexts', type=Path)
    args = p.parse_args()
    words = json.loads(args.contexts.read_text())
    print('Projected pair forces a cycle:', obstruction(words, args.shape))
