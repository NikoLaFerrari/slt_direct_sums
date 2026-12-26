def pair_test(explicit=False):
    """Cover the copies by pairs using 01112 and link the pairs using 03102."""
    n = 164
    base = seed(n)
    missing = defects(base, {w: flags(n, COLS, w) for w in base})
    assert {((0, 1, 1, 1, 2), 2), ((0, 3, 1, 0, 2), 2)} <= missing
    rows = {w[1:] for w in base}
    start, link = (1, 1, 1, 2), (0, 1, 0, 2)
    assert len(rows) == 80 and link in rows
    used = {(i, x) for w in rows for i, x in enumerate(w)}
    optional = sorted(used - set(enumerate(start)) - {(0, 0)})
    assert len(optional) == 8
    results = []
    failed = 0
    for changes in product((False, True), repeat=len(optional)):
        mask = {(1, 1)} | {a for flag, a in zip(changes, optional) if flag}
        extra = {}
        for w in rows:
            single = {i for i, x in enumerate(w) if (i, x) in mask}
            extra[w] = single if len(single) == 1 else set()
        if not trim(rows, extra, 4)[0]:
            failed += 1
        extra[link].add(1)
        keep, _ = trim(rows, extra, 4)
        assert link in keep
        results.append(len(keep))
        if explicit:
            # Build the two labeled copies. Delete along one input at a
            # time in a different order. Only the linking move is assumed.
            lifted = {tuple((x, int(bit and (i, x) in mask))
                            for i, x in enumerate(w))
                      for bit in (0, 1) for w in rows}
            actual = set(lifted)
            while actual:
                size = len(actual)
                for j in (3, 0, 2, 1):
                    mult = Counter(omit(w, j) for w in actual)
                    actual = {w for w in actual if mult[omit(w, j)] > 1
                              or (j == 1 and tuple(x for x, bit in w) == link)}
                if len(actual) == size:
                    break
            assert actual == {w for w in lifted if tuple(x for x, bit in w) in keep}
    assert (len(results), min(results), max(results), failed) == (256, 24, 77, 28)
    print("Paired copies", len(results), "sizes", min(results), "to", max(results),
          "empty without the linking move", failed)


