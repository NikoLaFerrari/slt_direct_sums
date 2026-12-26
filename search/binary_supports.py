"""Enumerate the binary supports of bounded size and check their size-14 stars."""
from itertools import combinations, permutations


def bits(mask):
    while mask:
        value = mask & -mask
        yield value.bit_length() - 1
        mask ^= value


def small_halves(axes):
    side = 1 << (axes - 1)
    neighbors = [sum(1 << (w ^ (1 << j)) for j in range(axes - 1)) for w in range(side)]
    halves = []
    # The opposite nonempty half has minimum degree two, hence at least four points.
    for mask in range(1, 1 << side):
        if mask.bit_count() > 10 + axes - 4:
            continue
        deficient = 0
        for w in bits(mask):
            degree = (neighbors[w] & mask).bit_count()
            if degree < 2:
                break
            if degree == 2:
                deficient |= 1 << w
        else:
            halves.append((mask, mask.bit_count(), deficient))
    return halves


def supports(axes):
    side = 1 << (axes - 1)
    actions = [[sum(((w >> i) & 1) << p[i] for i in range(axes)) for w in range(2 * side)]
               for p in permutations(range(axes))]
    halves = small_halves(axes)
    seen = set()
    for a, size_a, boundary_a in halves:
        for b, size_b, boundary_b in halves:
            if size_a + size_b > 10 + axes or boundary_a & ~b or boundary_b & ~a:
                continue
            mask = a | (b << side)
            if mask in seen:
                continue
            vertices = list(bits(mask))
            if any(len({(w >> i) & 1 for w in vertices}) == 1 for i in range(axes)):
                continue
            orbit = set()
            for action in actions:
                moved = [action[w] for w in vertices]
                for shift in range(2 * side):
                    orbit.add(sum(1 << (w ^ shift) for w in moved))
            seen.update(orbit)
            yield min(orbit), len(orbit)


def check_fourteen(mask):
    """Count adjacent degree-four exception pairs before and after the star test."""
    neighbors = {h: {h ^ (1 << j) for j in range(4) if mask & (1 << (h ^ (1 << j)))}
                 for h in bits(mask)}
    pairs = surviving = 0
    for a, b in combinations((h for h in neighbors if len(neighbors[h]) == 4), 2):
        if a not in neighbors[b]:
            continue
        pairs += 1
        stars = [adjacent | {h} for h, adjacent in neighbors.items()
                 if len(adjacent) == 3 and not (adjacent | {h}) & {a, b}]
        if all(x.isdisjoint(y) for x, y in combinations(stars, 2)):
            surviving += 1
    return pairs, surviving


if __name__ == "__main__":
    expected = {4: [(4095, 24), (16380, 16), (16381, 64), (16383, 32), (32511, 32), (32766, 8)],
                5: [(996159, 240)]}
    for axes, reference in expected.items():
        orbits = sorted(supports(axes))
        print(f"{axes} binary axes, (mask, orbit size): {orbits}")
        assert orbits == reference
    counts = [check_fourteen(mask) for mask, _ in expected[4] if mask.bit_count() == 14]
    print("Size-14 supports, adjacent and surviving exception pairs:", counts)
    assert counts == [(10, 0), (6, 0), (0, 0)]
