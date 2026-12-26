from smallparity import *
for sh in ((3,3,3),(3,3,4),(3,4,4),(4,4,4)):
 counts=Counter()
 for T in combos(*sh,limit=int(sys.argv[1])-1,skip_bad_pairs=False):
    a=eqparts(T)
    if any(core(c) and len(T)+1.5*len(c)>=int(sys.argv[1]) for c in a):continue
    counts[len(T),len(a)]+=1
 print(sh,sum(counts.values()),sorted(counts.items()))
