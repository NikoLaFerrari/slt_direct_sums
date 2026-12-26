"""Sharpness at zero triples for one plane in the five-bit theorem."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_ds_witnesses import ds_dimension

# Bit w in a cell means that binary word w occurs at this tag pair.
CELLS = (
    (33714770, 4485956, 38666822, 987409),
    (21331, 5197904, 4522823, 983040),
    (33698562, 983811, 34550528, 0),
    (0, 13056, 13073, 4369),
    (0, 85, 85, 0),
)


def count(bits, k):
    return sum(len({tuple(w[i] for i in group) for w in bits}) == 2**k
               for group in combinations(range(5), k))


def main():
    cost = 0
    rows = set()
    for i, line in enumerate(CELLS):
        for j, mask in enumerate(line):
            bits = {tuple((w >> k) & 1 for k in range(5))
                    for w in range(32) if (mask >> w) & 1}
            cost += count(bits, 2)
            rows.update((i, j, *w) for w in bits)
    union = {row[2:] for row in rows}
    assert len(union) == 16 and count(union, 2) == 10 and count(union, 3) == 0
    assert cost == 40 and len(rows) == 111
    moves = Counter()
    for row in rows:
        directions = {i for i in range(7) for other in rows
                      if row != other and row[:i] + row[i+1:] == other[:i] + other[i+1:]}
        moves[len(directions)] += 1
    assert moves == {4: 91, 5: 18, 6: 2}
    assert ds_dimension(rows) == 3
    print('Local plane checked. Cost 40, 111 rows, minimum activity four, DS dimension three.')


if __name__ == '__main__':
    main()
