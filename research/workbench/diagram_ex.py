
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
    """Collapse all but two vertex types along a three-edge path."""
    g = Diagram(2, 2, 1)
    g.add(0, 1, [0, 1], [[[], [0]]])
    g.add(1, 1, [0, 1], [[[0], []]])
    return g


def random_diagram(rng):
    n, d = rng.randint(1, 4), rng.randint(2, 5)
    g = Diagram(n, d, 1)
    for _ in range(rng.randint(1, 7)):
        p = list(range(d))
        rng.shuffle(p)
        maps = []
        for _ in p:
            a = list(range(3))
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
    for _ in range(300):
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
