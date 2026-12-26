"""Forbid four-dimensional witnesses in projections of the residual support itself."""
from collections import defaultdict
from itertools import combinations, product
from search_ds import forbid_pseudocube
from strengthen import ternary_prisms

def add_residual_rank(form, selected, sizes):
    for axes in combinations(range(len(sizes)), 4):
        groups = defaultdict(list)
        for word, var in selected.items():
            groups[tuple((word[i] for i in axes))].append(var)
        seen = {}
        for word, options in groups.items():
            v = form.var()
            seen[word] = v
            for x in options:
                form.add(-x, v)
        shape = tuple((sizes[i] for i in axes))
        if 2 not in shape:
            forbid_pseudocube(form, seen, False)
        # Two levels sharing a three-input pseudocube give dimension four.
        # With a binary cut this characterizes every four-input witness.
        for j, q in enumerate(shape):
            if 2 in shape and j != shape.index(2):
                continue
            rest = shape[:j] + shape[j + 1:]
            for a, b in combinations(range(q), 2):
                common = {}
                for w in product(*(range(v) for v in rest)):
                    v = form.var()
                    common[w] = v
                    form.add(-seen[w[:j] + (a,) + w[j:]], -seen[w[:j] + (b,) + w[j:]], v)
                for pattern in ternary_prisms(rest):
                    form.add(*(-common[w] for w in pattern))
