"""Recheck five selected tables from the search for thick product lines.

This is a finite record, not an exhaustive search. Each case lists n and
the required line size, then three bipartite adjacency matrices per factor
(as row bitmasks) and the successive product sizes after parallel peeling.
For a coordinate i the rows of its matrix index i+1, the columns i+2 mod 3.
"""
from collections import Counter
from itertools import product


CASES = """
6 6
63 43 21 13 5 5
23 42 23 46 5 44
53 59 15 3 56 3
47 43 21 7 21 5
23 46 23 42 17 44
52 59 15 3 53 3
2440 2360 2250 2066 1868 1856 1856
6 7
63 51 3 15 3 3
63 63 24 24 3 3
49 51 14 45 25 50
15 60 51 36 24 43
19 19 11 43 7 39
63 63 6 3 36 34
1352 956 528 128 0
8 7
80 80 80 208 77 118 249 86
3 96 160 3 255 80 255 80
89 73 180 15 98 164 98 15
228 24 27 228 24 135 99 60
102 226 96 96 225 96 121 124
20 36 34 33 17 253 255 22
2460 2256 1792 1216 768 400 64 0
10 7
959 88 336 65 957 80 515 3 257 6
338 66 18 932 812 904 288 585 147 197
277 529 53 51 465 46 721 17 25 17
425 834 144 429 848 150 146 132 578 592
141 168 260 149 200 773 136 971 138 184
136 36 10 891 768 768 228 891 136 204
3000 2632 2176 1536 1024 592 224 0
12 7
513 1536 264 608 1280 3177 2710 3177 480 3478 2056 3
165 3332 592 165 2578 100 100 2132 1348 68 78 2140
1184 546 4079 130 576 160 1020 2209 528 576 532 576
2313 3337 312 1388 782 778 280 264 138 264 264 456
544 68 2052 4095 1026 2049 1025 65 4095 12 2304 768
2600 1220 376 17 612 1157 3872 1604 154 139 2064 10
5849 4476 3202 1936 1024 352 0
"""


def peel(table, size):
    table = set(table)
    while table:
        boundaries = [Counter(x[:i]+x[i+1:] for x in table)
                      for i in range(len(next(iter(table))))]
        up = {x for x in table
              if all(line[x[:i]+x[i+1:]] >= size
                     for i, line in enumerate(boundaries))}
        yield len(up)
        if len(up) == len(table):
            return
        table = up


def marginal(n, graphs):
    for g in graphs:
        assert len(g) == n and all(0 <= v < (1 << n) for v in g)
        pairs = {(u, v) for u, row in enumerate(g) for v in range(n) if (row >> v) & 1}
        assert list(peel(pairs, 3))[-1] == 0
    table = {x for x in product(range(n), repeat=3)
             if all((g[x[(i+1) % 3]] >> x[(i+2) % 3]) & 1
                    for i, g in enumerate(graphs))}
    assert max(len(set(v)) for v in zip(*table)) >= 3
    return table


def check():
    data = [list(map(int, row.split())) for row in CASES.splitlines() if row]
    assert len(data) == 40
    for start in range(0, len(data), 8):
        n, threshold = data[start]
        left = marginal(n, data[start+1:start+4])
        right = marginal(n, data[start+4:start+7])
        joint = {tuple(zip(x, y)) for x in left for y in right}
        trace = list(peel(joint, threshold))
        assert trace == data[start+7]
        print(n, "labels, minimum", threshold, "factors", len(left), len(right),
              "product sizes", trace)
    print("Selected examples verified. Seven choices per line on three positions remain unresolved.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check()
