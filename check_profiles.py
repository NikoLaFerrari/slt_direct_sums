"""Enumerate the two-input graphs and local alphabet profiles used in the follow-up note."""
import argparse
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product


def graph_shape(left, right, edges):
    adjacency = {i: set() for i in range(left + right)}
    for x, y in edges:
        adjacency[x].add(left + y)
        adjacency[left + y].add(x)
    if min(map(len, adjacency.values())) < 2:
        return None
    remaining = set(adjacency)
    components = []
    while remaining:
        component = {next(iter(remaining))}
        stack = list(component)
        while stack:
            new = adjacency[stack.pop()] - component
            component.update(new)
            stack.extend(new)
        remaining -= component
        branch = [v for v in component if len(adjacency[v]) > 2]
        if not branch:
            components.append("cycle")
            continue
        paths = []
        used = set()
        for v in branch:
            for w in adjacency[v]:
                if (v, w) in used:
                    continue
                prev, cur = v, w
                while True:
                    used.update(((prev, cur), (cur, prev)))
                    if cur in branch:
                        break
                    prev, cur = cur, next(iter(adjacency[cur] - {prev}))
                paths.append((v, cur))
        components.append("loop" if any(v == w for v, w in paths) else "theta")
    return "+".join(sorted(components))


def check_graphs():
    for k in (8, 9):
        counts = Counter(graph_shape(4, 4, edges)
                         for edges in combinations(product(range(4), repeat=2), k))
        del counts[None]
        print(f"Labelled 4 by 4, {k} edges:", dict(sorted(counts.items())))
        if k == 8:
            assert all(set(shape.split("+")) == {"cycle"} for shape in counts)
        else:
            assert set(counts) <= {"loop", "theta", "cycle+theta", "cycle+loop"}


def canonical_labels(sequence):
    numbering = {}
    return tuple(numbering.setdefault(v, len(numbering)) for v in sequence)


def local_tables(q):
    # A joint symbol is identified by its two labels. Relabeling either
    # alphabet or reordering the q joint symbols leaves the same local table.
    partitions = {canonical_labels(sequence) for sequence in product(range(q), repeat=q)}
    partitions = [p for p in partitions if not (len(set(p)) == 2 and 1 in Counter(p).values())]
    tables = set()
    for a, b in product(partitions, repeat=2):
        if len(set(zip(a, b))) != q:
            continue
        tables.add(min((canonical_labels([a[i] for i in order]),
                        canonical_labels([b[i] for i in order]))
                       for order in permutations(range(q))))
    return sorted(tables)


def check_ternary_parity():
    """Every pseudocube of three ternary coordinates contains an even subset."""
    words = list(product(range(3), repeat=3))
    # Eight basis elements for even subsets of the box: each meets {0,1}^3
    # at just its indexed corner. All remaining bits follow by evenness.
    even_masks = [0]
    for corner in product(range(2), repeat=3):
        box = sum(1 << i for i, word in enumerate(words)
                  if all(x in (c, 2) for x, c in zip(word, corner)))
        even_masks += [mask ^ box for mask in even_masks]
    assert len(set(even_masks)) == 256
    lines = [sum(1 << (3*x+y) for x in range(3)) for y in range(3)]
    lines += [sum(1 << (3*x+y) for y in range(3)) for x in range(3)]
    layers = [s for s in range(512) if all((s & line).bit_count() != 1 for line in lines)]
    total = 0
    for a, b, c in product(layers, repeat=3):
        # Odd occupancy with no third occurrence means a singleton fiber.
        if not (a | b | c) or (a ^ b ^ c) & ~(a & b & c):
            continue
        selected = a | (b << 9) | (c << 18)
        assert any(z & selected == z for z in even_masks[1:])
        total += 1
    assert total == 21739
    print("Three-ternary pseudocubes checked for a nonempty even subset:", total)


def residual_exclusion(tables, side):
    marginal = [table[side] for table in tables]
    if sum(len(set(a)) == 1 for a in marginal) != 2:
        return None
    if sum(len(a) == len(set(a)) == 3 for a in marginal) != 2:
        return None
    residual = [tuple(sorted(Counter(a).values())) for a in marginal
                if len(a) == 4 and len(set(a)) > 1]
    if len(residual) != 4:
        return None
    types = Counter(residual)
    if types[(1, 1, 1, 1)] == 1 and types[(1, 1, 2)] >= 1:
        return "quaternary"
    if types[(2, 2)] == 2 and types[(1, 1, 2)] == 2:
        return "two binary"
    return None


def residual_support_exclusion(tables, side):
    marginal = [table[side] for table in tables if len(set(table[side])) > 1]
    pure = [a for a in marginal if len(a) == len(set(a)) == 3]
    blocks = [tuple(sorted(Counter(a).values())) for a in marginal if len(a) == 4]
    if len(pure) != 2 or len(pure) + len(blocks) != len(marginal):
        return None
    symbols = {(2, 2): "B", (1, 1, 2): "T", (1, 1, 1, 1): "Q"}
    if any(b not in symbols for b in blocks):
        return None
    shape = "".join(sorted((symbols[b] for b in blocks), reverse=True))
    if shape in ("TTTB", "TTTT", "TBBBB", "TTTBB", "TTBBB", "TTTTB", "TTTTT", "TBBBBB"):
        return shape
    if len(shape) in (5, 6) and shape.count("Q") == 1:
        return "saturated Q"
    return None


def check_profiles(export_path=None, surviving_path=None, frontier_path=None, q_free_path=None, *, current_path=None):
    tables = local_tables(3) + local_tables(4)
    signatures = [(len(a), len(set(a)), len(set(b))) for a, b in tables]
    swap = [next(j for j, (c, d) in enumerate(tables)
                 if len(c) == len(a) and any(
                     canonical_labels([b[i] for i in order]) == c and
                     canonical_labels([a[i] for i in order]) == d
                     for order in permutations(range(len(a)))))
            for a, b in tables]
    exceptional = [i for i, (q, f, g) in enumerate(signatures) if max(f, g) < q]
    exceptional_orbits = {min(i, swap[i]) for i in exceptional}
    assert len(exceptional_orbits) == 4
    profiles = 0
    passing_activity = 0
    passing_three_tag_test = 0
    passing_four_position_test = 0
    passing_palette_test = 0
    by_four_positions = Counter()
    smallest_batch = []
    survivors = Counter()
    surviving_batch = []
    frontier = Counter()
    final_batch = []
    current_counts = Counter()
    current_batch = []
    q_free = Counter()
    q_free_batch = []
    for indices in combinations_with_replacement(range(len(tables)), 8):
        if indices > tuple(sorted(swap[i] for i in indices)):
            continue
        profile = [signatures[i] for i in indices]
        if sum(max(f, g) < q for q, f, g in profile) < 3:
            continue
        if any(sum(row[side] >= 3 for row in profile) < 3 or
               sum(row[side] == row[0] for row in profile) > 3 for side in (1, 2)):
            continue
        profiles += 1
        if any(sum(row[side] > 1 for row in profile) < 6 for side in (1, 2)):
            continue
        passing_activity += 1
        if any(sum(row[side] >= 3 for row in profile) == 3 and
               sum(row[side] == 2 for row in profile) == 3 for side in (1, 2)):
            continue
        passing_three_tag_test += 1
        if sum(q == 4 for q, f, g in profile) < 4:
            continue
        passing_four_position_test += 1
        if any(sum(row[side] == 1 for row in profile) == 2 and
               sum(row[side] == row[0] == 3 for row in profile) == 3 for side in (1, 2)):
            continue
        passing_palette_test += 1
        four_positions = sum(q == 4 for q, f, g in profile)
        by_four_positions[four_positions] += 1
        if export_path and four_positions == 4:
            smallest_batch.append([tables[i] for i in indices])
        if any(sum(row[side] == row[0] == 3 for row in profile) >= 3 for side in (1, 2)):
            continue
        survivors[four_positions] += 1
        if four_positions == 4:
            surviving_batch.append([tables[i] for i in indices])
        actual = [tables[i] for i in indices]
        exclusions = {residual_exclusion(actual, side) for side in (0, 1)}
        if "quaternary" in exclusions:
            continue
        q_free[four_positions] += 1
        if four_positions == 4:
            q_free_batch.append(actual)
        if "two binary" in exclusions:
            continue
        frontier[four_positions] += 1
        if four_positions == 4:
            final_batch.append(actual)
        if any(residual_support_exclusion(actual, side) for side in (0, 1)):
            continue
        current_counts[four_positions] += 1
        if four_positions == 6:
            current_batch.append(actual)
    assert q_free == {4:30, 5:1061, 6:7390, 7:14761, 8:14805}
    assert frontier == {4:16, 5:1010, 6:7339, 7:14761, 8:14805}
    assert current_counts == {6: 3063, 7: 14761, 8: 14805}
    if current_path:
        with open(current_path, "x", encoding="utf-8") as output:
            json.dump(current_batch, output, separators=(",", ":"))
            output.write("\n")
    if q_free_path:
        with open(q_free_path, "x", encoding="utf-8") as output:
            json.dump(q_free_batch, output, separators=(",", ":"))
            output.write("\n")
    if frontier_path:
        with open(frontier_path, "x", encoding="utf-8") as output:
            json.dump(final_batch, output, separators=(",", ":"))
            output.write("\n")
    assert survivors == {4:98, 5:1219, 6:7556, 7:14761, 8:14805}
    if surviving_path:
        with open(surviving_path, "x", encoding="utf-8") as output:
            json.dump(surviving_batch, output, separators=(",", ":"))
            output.write("\n")
    if export_path:
        with open(export_path, "x", encoding="utf-8") as output:
            json.dump(smallest_batch, output, separators=(",", ":"))
            output.write("\n")
    print("Local types, oriented:", dict(sorted(Counter(signatures).items())))
    print("Exceptional local types up to exchanging factors:", len(exceptional_orbits))
    print("Eight-position profiles after label and injectivity filters:", profiles)
    print("After the minimum-activity filter:", passing_activity)
    print("After the three-active-binary test of Wang, Appendix E.2:", passing_three_tag_test)
    print("After requiring at least four four-symbol inputs:", passing_four_position_test)
    print("After the one-factor ternary slice obstruction:", passing_palette_test)
    print("After excluding three injective ternary inputs:", sum(survivors.values()), dict(sorted(survivors.items())))
    print("After excluding the three quaternary shapes:", sum(q_free.values()), dict(sorted(q_free.items())))
    print("After the TTBB exclusion:", sum(frontier.values()), dict(sorted(frontier.items())))
    print("After the residual-support theorems:", sum(current_counts.values()), dict(sorted(current_counts.items())))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-smallest", metavar="NEW.json",
                        help="write the 259 smallest profiles to a new JSON file")
    parser.add_argument("--export-surviving", metavar="NEW.json",
                        help="write the 98 smallest profiles after the three-ternary theorem")
    parser.add_argument("--export-frontier", metavar="NEW.json",
                        help="write the current smallest surviving batch (six quaternary inputs)")
    parser.add_argument("--export-q-free", metavar="NEW.json", help="write the intermediate 30 profiles")
    parser.add_argument("--export-sixteen", metavar="NEW.json", help="write the historical 16 profiles after TTBB")
    args = parser.parse_args()
    check_graphs()
    check_ternary_parity()
    check_profiles(args.export_smallest, args.export_surviving, args.export_sixteen,
                   args.export_q_free, current_path=args.export_frontier)
