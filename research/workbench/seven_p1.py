"""Verify the obstruction on seven disjoint positions and an arbitrary eighth.

Python 3.10+ and the standard library only.  The integer weights live alongside
this file.  Pass --show to display the weighted inequalities, or --all-masks
to omit the four-bit symmetry reduction.
"""
import argparse
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path


DIRECTIONS = range(4)
ALL = (1 << 16) - 1
LOW = [sum(1 << x for x in range(16) if not x & (1 << i)) for i in DIRECTIONS]


def flip(mask, i):
    shift = 1 << i
    return ((mask & LOW[i]) << shift) | ((mask & ~LOW[i]) >> shift)


def submasks(mask):
    original = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & original


def edges(mask):
    return sum((mask & flip(mask, i)).bit_count() for i in DIRECTIONS) // 2


def shadow(mask):
    return sum(1 << i for i in DIRECTIONS if mask | flip(mask, i) == ALL)


def representatives(all_masks):
    """Translations and permutations of the binary coordinates."""
    if all_masks:
        yield from range(1, ALL)
        return
    seen = set()
    for mask in range(1, ALL):
        if mask in seen:
            continue
        yield mask
        for perm in permutations(DIRECTIONS):
            bits = [sum(1 << perm[i] for i in DIRECTIONS if x & (1 << i))
                    for x in range(16) if mask & (1 << x)]
            for offset in range(16):
                seen.add(sum(1 << (x ^ offset) for x in bits))


def survives(mask, faces):
    """Test the signs plus the designated complete one-star faces."""
    while mask:
        faces &= shadow(mask)
        old = mask
        for i in DIRECTIONS:
            if not faces & (1 << i):
                mask &= flip(mask, i)
        if mask == old:
            return True
    return False


def incoming(mask):
    """Largest number of incoming lifts that avoid a four-position core."""
    best = -1
    for faces in submasks(shadow(mask)):
        if faces.bit_count() > best and not survives(mask, faces):
            best = faces.bit_count()
    if best < 0:
        raise ValueError("Full sign cube")
    return best


@lru_cache(maxsize=None)
def retained(mask):
    """Maximum number of edges internal to a partition into VC <= 2 sets."""
    if not shadow(mask):
        return edges(mask)
    root = mask & -mask
    return max(edges(part | root) + retained(mask ^ (part | root))
               for part in submasks(mask ^ root) if not shadow(part | root))


def expand(mask, free):
    other = mask
    for i in free:
        other |= flip(mask, i)
    return other


def common_pair_test(mask, free):
    """A component and its neighbors share a pair of exceptional labels."""
    while mask:
        part = mask & -mask
        while True:
            enlarged = expand(part, free)
            if enlarged & mask == part:
                break
            part = enlarged & mask
        if shadow(enlarged):
            return False
        mask ^= part
    return True


def four_bits(all_masks=False):
    """Test inequality (local). Start with zero cost for all unknown cuts."""
    shapes = tests = candidates = refinements = tight = 0
    for mask in representatives(all_masks):
        shapes += 1
        n = mask.bit_count()
        edge = edges(mask)
        j = incoming(mask)
        delta = 17*n - 31 - 2*edge - 33*j
        # Unmarked, so no outgoing lifts and no all-critical words.
        if delta + 21*(edge == 0) < 0:
            raise ValueError(("unmarked", mask))
        for forced in range(16):
            tests += 1
            free = [i for i in DIRECTIONS if not forced & (1 << i)]
            z = forced.bit_count()
            allowed = mask
            for i in free:
                allowed &= flip(mask, i)
            fixed = delta + 54 + 33*z + 168*(z == 4)
            # If z=2, at most two of the four binary squares are full.
            bound = min(allowed.bit_count(), 10 if z == 2 else 16)
            if fixed > 24*bound:
                continue
            for q in submasks(allowed):
                size = q.bit_count()
                if size > bound or fixed > 24*size:
                    continue
                candidates += 1
                if not common_pair_test(q, free):
                    continue
                layer = expand(q, free)
                missing = sum((layer & ~flip(mask, i)).bit_count() for i in DIRECTIONS)
                gap = fixed - 24*size + 2*missing
                if gap <= 0:
                    refinements += 1
                    gap += 2*(edges(layer) - retained(layer))
                if gap < 0:
                    raise ValueError(("marked", mask, forced, q, j, gap))
                tight += int(gap == 0)
    print(f"{shapes} masks, {tests} choices of forced directions, "
          f"{candidates} subsets to test, {refinements} partition checks, "
          f"{tight} marked equalities")

