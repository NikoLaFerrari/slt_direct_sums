from smallparity import *
for w in [(4,4,4),(4,4,5),(4,5,5),(5,5,5)]:
 total=Counter()
 signatures=Counter()
 c0=Counter();extra=0;bad=0;test=0
 for T in combos(*w):
    parts=eqparts(T)
    sig=(len(T),tuple(sorted(map(len,parts))))
    total[sig]+=1
    if any(core(c) for c in parts):continue
    c0[sig]+=1
    out=constraints(T)
    if out:signatures[sig]+=1
 print(w,sum(total.values()),sum(c0.values()),'exception',signatures,'total types',len(total),flush=True)
 if w==(4,4,4):
    print(total)
