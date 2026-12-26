def maxima(weights):
    """Sum the largest edge weights in separate positive components."""
    adj = defaultdict(list)
    for (x, y), w in weights.items():
        adj[0, x].append(((1, y), w))
        adj[1, y].append(((0, x), w))
    todo = set(adj)
    ans = 0
    while todo:
        comp = [todo.pop()]
        best = 0
        for v in comp:
            for t, w in adj[v]:
                best = max(best, w)
                if t in todo:
                    comp.append(t)
                    todo.remove(t)
        ans += best
    return ans


def subtable_test(h, seed=9752):
    """Check the weighted inequality on randomly thinned tables."""
    from random import Random
    rng = Random(seed)
    classes = defaultdict(list)
    for w in sorted(h):
        classes[normalize(w[:4], 10), normalize(w[4:], 10)].append(w)
    for _ in range(50):
        weights = {}
        subset = set()
        for edge, rows in classes.items():
            n = rng.randrange(141) - 40
            if n > 0:
                weights[edge] = n
                subset.update(rng.sample(rows, n))
        assert density(subset) <= 2*(len(subset) - maxima(weights))
    print("Checked the weighted bound on 50 subtables")



