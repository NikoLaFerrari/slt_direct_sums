"""Necessary marginal conditions for a specified two-input ternary support graph."""
import itertools as it
from pathlib import Path
from search_ds import Formula
LINES = [sum(1 << (3*a+b) for a in range(3)) for b in range(3)]
LINES += [sum(1 << (3*a+b) for b in range(3)) for a in range(3)]
EVEN = [s for s in range(512) if all((s & line).bit_count() % 2 == 0 for line in LINES)]


def cycles(sizes):
    a,b=sizes
    result=set()
    for k in range(2,min(a,b)+1):
        for left in it.permutations(range(a), k):
            if left[0] != min(left):continue
            for right in it.permutations(range(b), k):
                edges = {(left[i],right[i]) for i in range(k)}
                edges |= {(left[(i+1)%k],right[i]) for i in range(k)}
                result.add(tuple(sorted(edges)))
    return sorted(result)


def encode_support(kinds, support, outfile, strengthen=False, symmetry=False, rounds=0, limit=0, budget=False, q_mode=None, slice_budget=False, binary_cap=None, template=None, exact_ternary=False, density=False, anchor_case=None, line_caps=False):
    qs={"T":3,"Q":4,"B":2}
    shape=tuple(qs[k] for k in kinds)
    words=list(it.product(*(range(s) for s in shape)))
    pure_edges=[e for e in range(9) if support>>e&1]
    # At any fixed residual tuple, a pure edge has a neighbor at each end.
    # Degree-two pure vertices therefore force identical residual sets.
    blocks={e:{e} for e in pure_edges}
    for l in LINES:
        pair=[e for e in pure_edges if l>>e&1]
        if len(pair)==2:
            group=blocks[pair[0]]|blocks[pair[1]]
            for e in group:blocks[e]=group
    groups=sorted(set(tuple(sorted(v)) for v in blocks.values()))
    gi={e:g for g,grp in enumerate(groups) for e in grp}
    form=Formula()
    member={w:[form.var() for grp in groups] for w in words}
    for g in range(len(groups)):form.add(*(member[w][g] for w in words))
    for j,q in enumerate(shape):
        for v in range(q):form.add(*(n for w in words if w[j]==v for n in member[w]))
    for w in words:
        m=member[w]
        for l in LINES:
            edges=[e for e in pure_edges if l>>e&1]
            for e in edges:
                if not any(f!=e and gi[f]==gi[e] for f in edges):
                    form.add(-m[gi[e]],*(m[gi[f]] for f in edges if f!=e))
        for g in range(len(groups)):
            alternatives=[[member[w[:j]+(v,)+w[j+1:]][g] for v in range(q) if v!=w[j]]
                          for j,q in enumerate(shape)]
            for j,k in enumerate(kinds):
                if k=="Q" or (k=="T" and w[j]<2):form.add(-m[g],*alternatives[j])
            for i,j in it.combinations(range(4),2):
                form.add(-m[g],*alternatives[i],*alternatives[j])
    # Each common pure cycle and residual projected cycle would give a 4D
    # pseudocube. Forbid them for all six pairs of residual positions.
    pure_cycles=[z for z in EVEN if z and z&support==z]
    for i,j in it.combinations(range(4),2):
        pairs=list(it.product(range(shape[i]),range(shape[j])))
        allowed={t:[form.var() for grp in groups] for t in pairs}
        for w in words:
            for g,n in enumerate(member[w]):
                form.add(-n,allowed[w[i],w[j]][g])
        if budget:
            from rank_budget import add_budget
            add_budget(form,groups,allowed,pure_cycles,shape[i]+shape[j]-1)
        for z in pure_cycles:
            use={gi[e] for e in pure_edges if z>>e&1}
            both={}
            for t in pairs:
                both[t]=form.var()
                form.add(*( -allowed[t][g] for g in use),both[t])
            for cycle in cycles((shape[i],shape[j])):
                form.add(*(-both[t] for t in cycle))
    if budget:
        from rank_budget import add_budget
        add_budget(form,groups,member,pure_cycles,1+sum(n-1 for n in shape),True)
    if strengthen or rounds or limit:
        from strengthen import more_constraints
        more_constraints(form,kinds,support,groups,member,rounds,limit)
    if symmetry:
        from symmetry import break_symmetry
        break_symmetry(form,kinds,support,groups,member)
    if slice_budget:
        if len(groups) != 9 or "Q" in kinds:
            raise ValueError("the slice budgets use full pure support and residual T/B types")
        from slice_budget import add_slice_budgets
        add_slice_budgets(form,kinds,member)
    if binary_cap is not None:
        if kinds != "TTBB" or support != 511 or not strengthen:
            raise ValueError("the binary lift requires TTBB, full support and the strengthened formula")
        from binary_lift import add_binary_lift
        add_binary_lift(form,member,binary_cap,template)
    if exact_ternary:
        if kinds not in ("TTTB","TTTT") or support != 511 or not strengthen:
            raise ValueError("use full support and --strengthen in shape TTTB or TTTT")
        from ternary_lift import add_exact_ternary
        add_exact_ternary(form,kinds,member,anchor_case=anchor_case)
    if density:
        if kinds not in ("TTTB","TTTT","TTBB") or support != 511:
            raise ValueError("the refined fiber bound is implemented for full-support T/B shapes")
        from density_constraints import add_density
        add_density(form,kinds,member)
    if line_caps:
        if kinds not in ("TTTB","TTTT") or support!=511:
            raise ValueError("the line caps are for full-support TTTB or TTTT")
        from line_caps import add_line_caps
        add_line_caps(form,kinds,member)
    if q_mode:
        from quaternary import add_quaternary
        add_quaternary(form,kinds,member,groups,q_mode)
    form.write(outfile)
    return form.variables,form.clauses

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kinds",choices=("TTTQ","TTBQ","TBBQ","TTTT","TTTB","TTBB"))
    parser.add_argument("support",type=int,choices=(238,239,255,511))
    parser.add_argument("output",type=Path)
    parser.add_argument("--strengthen",action="store_true")
    parser.add_argument("--symmetry",action="store_true")
    parser.add_argument("--rounds",type=int,default=0)
    parser.add_argument("--even-limit",type=int,default=0)
    parser.add_argument("--budget",action="store_true")
    parser.add_argument("--quaternary",choices=("ordinary","exceptional"))
    parser.add_argument("--slice-budget",action="store_true")
    parser.add_argument("--binary-cap",type=int)
    parser.add_argument("--exact-ternary",action="store_true")
    parser.add_argument("--density",action="store_true")
    parser.add_argument("--anchor-case",type=int,choices=range(6))
    parser.add_argument("--line-caps",action="store_true")
    args=parser.parse_args()
    print(encode_support(args.kinds,args.support,args.output,args.strengthen,args.symmetry,args.rounds,args.even_limit,args.budget,args.quaternary,args.slice_budget,args.binary_cap,exact_ternary=args.exact_ternary,density=args.density,anchor_case=args.anchor_case,line_caps=args.line_caps))
