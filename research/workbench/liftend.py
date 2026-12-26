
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
