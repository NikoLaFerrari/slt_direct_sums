from itertools import product,combinations_with_replacement
from collections import Counter
import check_profiles as cp
from mask_classes import name,symbol
def base_profiles():
    tables=cp.local_tables(3)+cp.local_tables(4)
    indices={tuple(t):i for i,t in enumerate(tables)}
    from itertools import permutations
    swap=[next(j for j,(c,d) in enumerate(tables) if len(c)==len(a) and any(
          cp.canonical_labels([b[i] for i in order])==c and cp.canonical_labels([a[i] for i in order])==d
          for order in permutations(range(len(a))))) for a,b in tables]
    types=[tuple((len(a),len(set(a)),len(set(b)))) for a,b in tables]
    ignored=set()
    for profile in combinations_with_replacement(range(len(tables)),8):
        if profile>tuple(sorted(swap[i] for i in profile)):continue
        spec=[types[i] for i in profile]
        if sum(q>max(a,b) for q,a,b in spec)<3:continue
        if any(sum(j[s]>=3 for j in spec)<3 or sum(j[s]==j[0] for j in spec)>3 or sum(j[s]>1 for j in spec)<6 for s in (1,2)):continue
        if any(sum(j[s]>=3 for j in spec)==3 and sum(j[s]==2 for j in spec)==3 for s in (1,2)):continue
        if any(sum(j[s]==j[0]==3 for j in spec)>2 for s in (1,2)):continue
        actual=[tables[i] for i in profile]
        if any(cp.residual_exclusion(actual,s) or cp.residual_support_exclusion(actual,s) for s in (0,1)):continue
        yield actual
def images(tables):
    choices=[]
    for a,b in tables:
        versions=[]
        if len(set(a))==len(a):versions.append((tuple(range(len(a))),(0,)*len(a)))
        if len(set(b))==len(b):versions.append(((0,)*len(b),tuple(range(len(b)))))
        choices.append(versions or [(a,b)])
    return product(*choices)
def disallowed(shape,extra=()):
    if shape.count('C')>2 or shape.count('Q')+shape.count('P')>2: return True
    if sum(shape.count(c) for c in 'PQT') <3: return True
    if sum(shape.count(c) for c in 'PQT')==3 and shape.count('B')==3:return True
    if shape in extra:return True
    if shape.startswith('PP') and (shape.count('C') or shape=='PPTBBBBB'):return True
    return False
def canonical(tables):
    return min(tuple(sorted(tables)),tuple(sorted((b,a) for a,b in tables)))
def analyze(profiles,extra=()):
    ns=Counter();minimal=set()
    for p in profiles:
        if any(disallowed(name(t,s),extra) for t in images(p) for s in (0,1)):continue
        ns[sum(len(a)==4 for a,b in p)]+=1
        minimal.update(canonical(t) for t in images(p))
    print(ns,sum(ns.values()),Counter(sum(len(a)==4 for a,b in p) for p in minimal))
    return minimal
if __name__=='__main__':
    allp=list(base_profiles());print('all historical',len(allp))
    shapes=['PP'+'T'*i+'B'*(6-i) for i in range(2,7)]
    for level in (0,2,3,4,5):
        ms=analyze(allp,shapes[:level])
        if level in (2,5):
            for q in (6,7,8):
                selected=[p for p in ms if sum(len(a)==4 for a,b in p)==q]
                c=Counter()
                for p in selected:
                    c.update({name(p,i) for i in range(2)})
                print(q,len(selected),c)
