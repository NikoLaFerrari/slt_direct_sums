#!/usr/bin/env python3
"""Check the finite probability calculations in Fixed marginal, pp. 17–21.

Enumerate ordered input histories and all weak rank orders up to permutation
of the columns. The two tag-reading properties are mathematical hypotheses.
The finite checks say nothing about Borel nonseparation on an uncountable set.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Run with assertions enabled")


def histories(a, b, n):
    """Integer weights with input probabilities q=a/(a+b), p=b/(a+b)."""
    table = Counter()
    for seq in product("ab", repeat=n+1):
        train, test = seq[:-1], seq[-1]
        if "a" not in train:
            status = "loss" if test == "a" else "hidden"
        elif "b" in train:
            status = "known"
        else:
            status = "need" if test == "b" else "unused"
        table[status] += prod(a if x == "a" else b for x in seq)
    assert sum(table.values()) == (a+b)**(n+1)
    return table


def priorities(r):
    """Sorted ranks. Each boundary either preserves the rank or starts a new one."""
    for splits in product((False, True), repeat=r-1):
        yield tuple(sum(splits[:i]) for i in range(r))


def check(a, b, n, r):
    p, q = Q(b, a+b), Q(a, a+b)
    raw = histories(a, b, n)
    den = (a+b)**(n+1)
    s, h, rho = 1-q*p**n, p**(n+1), p*q**n
    assert raw["loss"] == den*(1-s) and raw["hidden"] == den*h
    assert raw["need"] == den*rho
    assert raw["known"]+raw["unused"]+raw["need"] == den*(s-h)
    # First charge every history that can require guessing a missing tag.
    total = den**r
    lost = total-(den-raw["loss"])**r
    assert Q(lost,total) == 1-s**r
    del raw["loss"]
    # Grouping is by ordinal rank, even if the actual tags differ.
    no_loss = [(z, prod(raw[x] for x in z)) for z in product(raw,repeat=r)]
    assert sum(w for _,w in no_loss) == total-lost
    events = [sum(w for z,w in no_loss if z[j]=="need" and
                  all(x=="hidden" for x in z[:j])) for j in range(r)]
    assert all(Q(w,total)==h**j*rho*s**(r-1-j) for j,w in enumerate(events))
    claimed = 1-s**r + rho*(s**r-h**r)/(2*(s-h))
    assert claimed == Q(2*lost+sum(events),2*total)
    tries, tight, over = 0, 0, 0
    for blocks in priorities(r):
        guesses = 0
        for z,w in no_loss:
            i = next((i for i,x in enumerate(z) if x!="hidden"), None)
            if i is None:
                continue
            top = {x for x,bk in zip(z,blocks) if bk==blocks[i] and x!="hidden"}
            if "known" not in top and "need" in top:
                guesses += w
        risk = Q(2*lost+guesses,2*total)
        tries += 1
        tight += int(risk == claimed)
        over += int(risk > claimed)
        if len(set(blocks))==r:
            assert risk == claimed
    if 2*q**n+p**n <= 1:
        assert tight and not over
        one = 1-s+rho/2
        assert one <= claimed <= 1-(1-one)**r
    return tries, tight, over


def main():
    counts = []
    for a,b,n in ((2,1,2), (2,1,3), (2,1,6), (3,1,3), (5,2,4), (1,4,2)):
        assert 2*a**n+b**n <= (a+b)**n
        for r in range(1,7):
            counts.append(check(a,b,n,r))
    tested, tight, over = map(sum,zip(*counts))
    print("Coded class, rank orders and input laws",tested,
          "attaining the upper formula",tight,"exceeding it",over)
    # The simple fair-guess proof would be invalid without a sample-size
    # condition. This tests that rule, without claiming minimax necessity.
    for a,b,n in ((2,1,1),(3,1,2)):
        assert check(a,b,n,2) == (2,1,1)
    print("Outside the hypothesis, two tied-rank tests detect the invalid extension.")


if __name__ == "__main__":
    main()
