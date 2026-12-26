"""Finite ternary-line constraints for the final full-support marginals."""
from itertools import product
from box_parity import SPACES
from rank_budget import bound

def exceptional_triples():
    spaces={0:(0,),**SPACES}
    return [(a,b,c) for a,b,c in product(spaces,repeat=3)
            if (a|b) and ((a^b)&~c)==0 and
            not any((x or y) and ((x^y)&~c)==0 for x,y in product(spaces[a],spaces[b]))]

def add_line_caps(form,kinds,member):
    shape=tuple(3 if k=="T" else 2 for k in kinds)
    catalog=exceptional_triples()
    max_cost=4*(1+sum(n-1 for n in shape))
    for j,k in enumerate(kinds):
        if k!="T":continue
        good_lines=[];costs=[];private_lines=[]
        for ctx in product(*(range(n) for n in shape[:j]+shape[j+1:])):
            line=[member[ctx[:j]+(t,)+ctx[j:]] for t in range(3)]
            private,good,bad,central_only=(form.var() for _ in range(4))
            private_lines.append(private);good_lines.append(good)
            for x in line[0]+line[1]:form.add(-x,private)
            form.add(-private,good,bad)
            for x in line[2]:form.add(-x,private,central_only)
            choices=[]
            for triple in catalog:
                chosen=form.var()
                choices.append(chosen)
                for t,mask in enumerate(triple):
                    for e,v in enumerate(line[t]):
                        form.add(-chosen,v if mask>>e&1 else -v)
            form.add(-bad,*choices)
            costs.extend([good,good,bad,bad,bad,bad,central_only])
        bound(form,good_lines,8)
        bound(form,costs,max_cost)
        bound(form,private_lines,(max_cost+16)//4)
