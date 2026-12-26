from small_cube import *
import json

def constraints(T,limit=24):
    comps=sorted(eqparts(T),key=len)
    d=len(comps)
    labs={w:i for i,c in enumerate(comps) for w in c}
    lines=defaultdict(list)
    for w in T:
        for j in range(len(w)):lines[j,w[:j]+w[j+1:]].append(labs[w])
    lines=list({tuple(sorted(c)) for c in lines.values() if len(c)>=3})
    masks=[h for h in range(1,1<<d) if all(sum(h>>i&1 for i in c)!=1 for c in lines)]
    equations={sum((c.count(i)%2)<<i for i in set(c)) for c in lines}-{0}
    out=[]
    for nonbox in range(1<<d):
        if 2*len(T)+sum(len(comps[i]) for i in bits(nonbox))>=2*limit:continue
        X=((1<<d)-1)^nonbox
        def coeff(h,s):
            return sum((h&X)<<(i*d) for i in bits(s))
        used=masks.copy()
        while used:
            mat={}
            def reduce(row):
                while row and (k:=row.bit_length()) in mat:row^=mat[k]
                return row
            for h in used:
                for s in list(equations)+[1<<i for i in range(d) if not h>>i&1]:
                    r=reduce(coeff(h,s))
                    if r:mat[r.bit_length()]=r
            keep=[h for h in used if all(not reduce(coeff(h,1<<i)) for i in range(d))]
            if len(keep)==len(used):break
            used=keep
        if all(any(h>>i&1 for h in used) for i in range(d)):
            out.append((nonbox,used,lines))
    return out
if __name__=='__main__':
 for n in (444,445):
    ds=[list(map(tuple,T)) for T in json.load(open(f'smalls-{n}.json'))]
    sols=[(T,r) for T in ds if (r:=constraints(T))]
    print('left',len(sols),Counter((len(T),tuple(sorted(map(len,eqparts(T))))) for T,r in sols))
    if sols:print(sols[0])
