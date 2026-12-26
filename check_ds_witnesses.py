"""Finite checks for the research note. Run with Python 3.10+ and no dependencies."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


def project(row, coordinates):
    return tuple(row[i] for i in coordinates)


def pseudocube_core(rows):
    """Peel singleton deletion fibers. Every pseudocube survives every deletion."""
    rows = set(rows)
    while rows:
        previous_size = len(rows)
        for i in range(len(next(iter(rows)))):
            counts = Counter(row[:i] + row[i + 1:] for row in rows)
            rows = {row for row in rows if counts[row[:i] + row[i + 1:]] > 1}
            if not rows:
                break
        if len(rows) == previous_size:
            break
    return rows


def ds_dimension(rows):
    rows = set(rows)
    arity = len(next(iter(rows)))
    for size in range(arity, 0, -1):
        for coordinates in combinations(range(arity), size):
            if pseudocube_core(project(row, coordinates) for row in rows):
                return size
    return 0


def ternary_witnesses():
    """Enumerate all ordinary pseudocubes supported in the 3 x 3 x 3 box."""
    square = list(product(range(3), repeat=2))
    layers = []
    for mask in range(1 << 9):
        rows = {row for i, row in enumerate(square) if mask & (1 << i)}
        if pseudocube_core(rows) == rows:
            layers.append(mask)
    for a, b, c in product(layers, repeat=3):
        occupied_once = (a ^ b ^ c) & ~(a & b & c)
        if (a | b | c) and not occupied_once:
            yield a | (b << 9) | (c << 18)


def representatives(witnesses, words):
    """Factor out permutations of the three symbols independently on each axis."""
    index = {word: i for i, word in enumerate(words)}
    generators = []
    for axis, first in product(range(3), range(2)):
        indices = []
        for word in words:
            new = list(word)
            if new[axis] in (first, first + 1):
                new[axis] = 2 * first + 1 - new[axis]
            indices.append(index[tuple(new)])
        # Tabulate each action on three nine-bit chunks of a witness mask.
        tables = []
        for start in range(0, 27, 9):
            table = [0] * 512
            for n in range(1, 512):
                bit = n & -n
                table[n] = table[n - bit] | (1 << indices[start + bit.bit_length() - 1])
            tables.append(table)
        generators.append(tables)
    remaining = set(witnesses)
    while remaining:
        first = remaining.pop()
        yield first
        stack = [first]
        while stack:
            mask = stack.pop()
            for a, b, c in generators:
                new = a[mask & 511] | b[(mask >> 9) & 511] | c[mask >> 18]
                if new in remaining:
                    remaining.remove(new)
                    stack.append(new)


@lru_cache(maxsize=None)
def core_dimension(small_rows):
    return ds_dimension(small_rows)


def check_ternary():
    words = list(product(range(3), repeat=3))
    witnesses = list(ternary_witnesses())
    # All partitions of three symbols, up to renaming factor labels.
    partitions = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 2)]
    encodings = [(a, b) for a, b in product(partitions, repeat=2)
                 if len(set(zip(a, b))) == 3]
    assert len(encodings) == 15
    reps = 0
    for mask in representatives(witnesses, words):
        reps += 1
        rows = [word for i, word in enumerate(words) if mask & (1 << i)]
        dims = {}
        for maps in product(partitions, repeat=3):
            trace = frozenset(tuple(mapping[label] for mapping, label in zip(maps, word))
                              for word in rows)
            dims[maps] = core_dimension(trace)
        for encoded_axes in product(encodings, repeat=3):
            left, right = zip(*encoded_axes)
            assert dims[left] + dims[right] >= 3
    assert len(witnesses) == 21739
    print(f"Ternary box: {len(witnesses)} pseudocubes, {reps} symbol orbits, "
          f"{len(encodings) ** 3} paired encodings per representative.")


def check_one_unrestricted():
    # Four fully used joint symbols on the last axis. The first two project
    # to L-shaped three-pair alphabets or to arbitrary injective encodings.
    bits = tuple(product(range(3), repeat=2))
    layers = []
    for mask in range(1, 512):
        layer = {w for i, w in enumerate(bits) if mask & (1 << i)}
        if pseudocube_core(layer) == layer:
            layers.append(layer)
    partitions3 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 2)]
    partitions4 = [(0, a, b, c) for a in range(2) for b in range(a + 2)
                   for c in range(max(a, b) + 2)]
    def encodings(partitions):
        return [(a, b) for a, b in product(partitions, repeat=2)
                if len(set(zip(a, b))) == len(a)]

    small = encodings(partitions3)
    large = encodings(partitions4)
    rng = Random(20261220)
    checked = 0
    while checked < 24:
        slices = rng.choices(layers, k=4)
        counts = Counter(w for layer in slices for w in layer)
        if min(counts.values()) == 1:
            continue
        rows = {(x, y, z) for z, layer in enumerate(slices) for x, y in layer}
        if any(len({w[i] for w in rows}) != 3 for i in (0, 1)):
            continue
        dims = {}
        for maps in product(partitions3, partitions3, partitions4):
            trace = frozenset(tuple(mapping[label] for mapping, label in zip(maps, w))
                              for w in rows)
            dims[maps] = core_dimension(trace)
        for encoded_axes in product(small, small, large):
            left, right = zip(*encoded_axes)
            assert dims[left] + dims[right] >= 3
        checked += 1
    print(f"One unrestricted axis: {checked} seeded 3 x 3 x 4 witnesses, "
          f"{len(small)**2 * len(large)} encodings per witness.")


CYCLES = (
    ((0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (2, 2)),
    ((0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 2)),
    ((0, 0), (0, 2), (1, 0), (1, 1), (2, 1), (2, 2)),
)


def wang_factor():
    for positions in combinations(range(4), 2):
        for cycle_id, cycle in enumerate(CYCLES):
            for pair in cycle:
                ordinary = [0] * 4
                for i, label in zip(positions, pair):
                    ordinary[i] = label
                yield ((positions, cycle_id), *ordinary)


def check_wang():
    factor = list(wang_factor())
    assert len(factor) == 108 and ds_dimension(factor) == 2
    square = [tuple(zip(f, g)) for f, g in product(factor, repeat=2)]
    maximal = pseudocube_core(square)
    layers = defaultdict(set)
    for tag, *ordinary in maximal:
        layers[tag].add(tuple(ordinary))
    assert len(layers) == 54 and all(len(layer) == 36 for layer in layers.values())
    for (left, right), layer in layers.items():
        assert set(left[0]).isdisjoint(right[0])
        assert pseudocube_core(layer) == layer

    # In a layer every ordinary neighbor is unique. All its rows are forced
    # once any one is kept, since the four colored matchings connect the layer.
    covers = defaultdict(set)
    for tag, layer in layers.items():
        root = next(iter(layer))
        seen = {root}
        stack = [root]
        while stack:
            word = stack.pop()
            for i in range(4):
                neighbors = [other for other in layer
                             if other != word and other[:i] + other[i + 1:] == word[:i] + word[i + 1:]]
                assert len(neighbors) == 1
                neighbor = neighbors[0]
                if neighbor not in seen:
                    stack.append(neighbor)
                    seen.add(neighbor)
        assert seen == layer
        for word in layer:
            covers[word].add(tag)

    def surviving_tags(selected):
        while selected:
            survivors = {t for t in selected
                         if all(len(covers[w] & selected) >= 2 for w in layers[t])}
            if survivors == selected:
                break
            selected = survivors
        return selected

    tags = set(layers)
    optional = {tag for tag in tags if surviving_tags(tags - {tag})}
    assert optional == {tag for tag in tags if tag[0][1] == tag[1][1] == 0}
    mandatory = tags - optional
    assert len(optional) == 6 and surviving_tags(mandatory) == mandatory
    for n in range(7):
        for added in combinations(optional, n):
            chosen = mandatory.union(added)
            assert surviving_tags(chosen) == chosen
    minimal = {(tag, *ordinary) for tag in mandatory for ordinary in layers[tag]}
    assert len(minimal) == 1728 and pseudocube_core(minimal) == minimal
    alphabets = [len({w[i] for w in minimal}) for i in range(5)]
    assert alphabets == [48, 5, 5, 5, 5]
    print(f"Wang diagonal: {len(square)} full rows, {len(maximal)} in the maximal core, "
          f"{len(minimal)} in the unique minimal core.")
    print(f"Subwitnesses by optional-layer count: {[comb(6, n) for n in range(7)]}; "
          f"minimal witness label counts: {alphabets}.")


if __name__ == "__main__":
    check_ternary()
    check_one_unrestricted()
    check_wang()
