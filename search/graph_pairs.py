"""Verify the finite graph-product dimension witnesses in graph_pairs.tex.

Bit x of an integer cap encodes membership in the second family of the
subset whose bit mask is x. The first family consists of all subsets of
size at most a. Run with Python 3.10+ and assertions enabled.
"""
from itertools import combinations


WITNESSES = {
    (1, 1, 3): int(
        "19", 16),
    (1, 2, 5): int(
        "129c169", 16),
    (1, 3, 7): int(
        "48435910282331100a0109f4f4c00ff", 16),
    (1, 4, 9): int(
        "43404340403f40004340403f40007fff43404340403f40004340400040000000434042"
        "40403f4000434051334003533b4740477f477f7fff477f7fff7fffffff", 16),
    (1, 5, 11): int(
        "43404340423f400047404340407f40004740447f40453fff4340400040000000434047"
        "40447f400047404740443f40004740453f44003fff474040004000000043404340403f"
        "40004740443f45007fff4340416045404100447f7fff7fffffff47404340443f400047"
        "404000400000004340400040000000400000000000000043404340403f400047404340"
        "407f40004740457f45557fff474040004000000043404740477f40004740477f477f7f"
        "ff4740477f477f7fff477f7fff7fffffff43404340403f40004740477f477f7fff4740"
        "477f477f7fff477f7fff7fffffff4740477f477f7fff477f7fff7fffffff477f7fff7f"
        "ffffff7fffffffffffffff", 16),
    (2, 2, 7): int(
        "1101000501102000000900000000705f", 16),
    (2, 3, 9): int(
        "a010000000100000000000004000010000108080809203000037e2c240300400052040"
        "400050000203205002431000000da000400010000000075442477", 16),
    (3, 3, 11): int(
        "b020000000300000001000000000000000000000000000000000000000000000101000"
        "0000000100001000000000000000000000000004000000040205000000000000000000"
        "0400a05004000450000001000000000004400100040000000000101000000000010001"
        "0000000000000000000000000000000000000000000000003000000000000000100000"
        "0000000000008000800000000000c0008000000000033111109001000000b100a11000"
        "0000000000000004000000042220000000001000000100000004000000000000000000"
        "0000010004000000c04084400005000030000010010005103420a55", 16),
}


def subsets(n, d):
    for comb in combinations(range(n), d):
        yield sum(1 << i for i in comb)


def check(n, a, b, cap):
    assert cap.bit_length() <= 1 << n
    second = [x for x in range(1 << n) if cap >> x & 1]
    first = [x for x in range(1 << n) if x.bit_count() <= a]
    assert 0 in first and 0 in second
    assert {x | y for x in first for y in second} == set(range(1 << n))
    tests = 0
    for mask in subsets(n, b+1):
        assert len({x & mask for x in second}) < 1 << (b+1)
        tests += 1
    assert any(len({x & mask for x in second}) == 1 << b
               for mask in subsets(n, b))
    return len(first), len(second), tests


def check_components(max_n):
    def partitions(n, least=1):
        if not n:
            yield ()
        for s in range(least, n+1):
            for rest in partitions(n-s, s):
                yield (s,) + rest

    tests = 0
    for n in range(1, max_n+1):
        for sizes in partitions(n):
            if 2*len(sizes) <= n:
                continue
            sums = 1
            for d in sizes:
                sums |= sums << d
            assert sums == (1 << (n+1)) - 1
            tests += 1
    return tests


def walk(x, n):
    h = pivot = 0
    for i in range(n):
        if not h:
            pivot = i
        h += 1 if x >> i & 1 == (h >= 0) else -1
    return h, pivot


def check_walk():
    paths = masks = 0
    for b in range(10):
        n = 2*b+1
        neg = 0
        for x in range(1 << n):
            h, t = walk(x, n)
            paths += 1
            if h < 0:
                neg += 1
                continue
            assert h > 0 and not t % 2 and x >> t & 1
            assert t+1 == n or x >> (t+1) & 1
            assert walk(x ^ (1 << t), n)[0] == -h
        assert neg == 1 << (n-1)
        if b <= 6:
            for m in subsets(n, b+1):
                forced = sum(1 << j for j in range(n) if m >> j & 1
                             and 2*(m % (1 << j)).bit_count() >= j)
                u = rem = ((1 << n)-1) ^ m
                while True:
                    assert walk(u | forced, n)[0] > 0
                    masks += 1
                    if not u:
                        break
                    u = (u-1) & rem
    return paths, masks


def check_repetition():
    tests = 0
    for b in range(8):
        for s in range(1, b+2):
            size = s+b
            old = 2*s-1
            prefix = (1 << (old-1))-1
            block = ((1 << size)-1) ^ prefix

            def reduce(x):
                return x & prefix | ((x & block == block) << (old-1))

            good = set()
            for x in range(1 << size):
                h, i = walk(reduce(x), old)
                if h < 0:
                    good.add(x)
                    continue
                add = (3 << i) if i+1 < old else block
                y = x ^ ((1 << i) if i+1 < old else block)
                assert add | y == x and walk(reduce(y), old)[0] == -h
            for m in subsets(size, b+1):
                assert len({x & m for x in good}) < 1 << (b+1)
                tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for the verification")
    print("a b n first second projections")
    for (a, b, n), cap in WITNESSES.items():
        print(a, b, n, *check(n, a, b, cap))
    print("component partitions checked through n = 30", check_components(30))
    print("walk words and forced-pattern extensions", *check_walk())
    print("projections after replication", check_repetition())
    print("All checks passed.")
