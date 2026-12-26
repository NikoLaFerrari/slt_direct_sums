from smallparity import *
def canonical(T):
 C=sorted(eqparts(T),key=len)
 index={t:i for i,c in enumerate(C) for t in c}
 ls=defaultdict(list)
 for t,i in index.items():
    for k in range(3):ls[k,t[:k]+t[k+1:]].append(i)
 abc={tuple(sorted(q)) for q in ls.values() if len(q)>2}
 def types(o):
    return tuple(sorted(tuple(sorted(o[i] for i in q)) for q in abc))
 return len(T),tuple(map(len,C)),min(types(o) for o in permutations(range(len(C))) if all(len(C[i])==len(C[k]) for i,k in enumerate(o)))
stats=Counter()
for n in (444,445):
 for t in json.load(open(f'smalls-{n}.json')):
    T=[tuple(w) for w in t]
    stats[canonical(T)]+=1
print(len(stats))
for k,v in sorted(stats.items()):print(k,v)
