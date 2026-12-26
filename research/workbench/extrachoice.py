def marginal(m):
    """The five nonconstant columns are X0, X1, A, B, C."""
    if m < 2:
        raise ValueError("The product uses at least two blocks")
    common, pairs = chain(m)
    general = common.union(*pairs[2:])
    root = general | set(pairs[1])
    out = {(0, 0) + w for w in root}
    for i, a in product(range(2), repeat=2):
        slot = tuple(a+1 if i == k else 0 for k in range(2))
        out.update(slot + w for w in general | {pairs[0][i], pairs[1][a]})
    return out


def align_three(table):
    left = [w + (0, 0) for w in table]
    right = [w[:3] + (0, 0) + w[3:] for w in table]
    return left, right


def nonempty_disjoint(w, v):
    return not (w[0]*v[0] or w[1]*v[1]) and any(w[:2] + v[:2])


def small_factor():
    """The rank-two factor from switch_graphs.pdf in the six-column order."""
    from switch_graphs import expand, one_switch

    return [(x, y, a, 0, 0, z) for a, x, y, z in expand(one_switch(), 1)]


def check_product(m, direct=False):
    base = marginal(m)
    assert len(base) == 140*m and construct.dimension(base) == 3
    assert construct.active_counts(list(base)) == {4: 112*m+1, 5: 28*m-1}
    left, right = align_three(base)
    joint_core = construct.Product(left, right).solve()
    assert len(joint_core) == 16*(28*m)**2
    assert all(nonempty_disjoint(w, v) for w, v in joint_core.pairs())
    if direct:
        actual = {tuple(zip(w, v)) for w in left for v in right
                  if nonempty_disjoint(w, v)}
        assert len(actual) == len(joint_core) and construct.peel(actual) == actual
    small = small_factor()
    assert len(small) == 32 and construct.dimension(small) == 2
    six = construct.Product([w+(0,) for w in base], small).solve()
    assert len(six) == 32*84*m
    assert all(w[v[2][0]] == 0 for w, v in six.pairs())
    print("Length", m, "marginal", len(base), "six-input core", len(six),
          "seven-input core", len(joint_core), flush=True)



