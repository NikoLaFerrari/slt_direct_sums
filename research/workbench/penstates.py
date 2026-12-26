from pentagon import *
def genred(p):
    groups=profile(p)
    same=code(p[i-1]==p[(i+1)%5] for i in I)
    D=[2]*5+[2*int(same>>i&1) for i in I]
    def make(g):
        vals=[]
        block=code((g>>((i-1)%5)&1) and (g>>((i+1)%5)&1) for i in I)
        for (m,b),c in cost.items():
            if g&~m:continue
            val=tuple([(m|b)>>i&1 for i in I]+[0 if block>>i&1 or not same>>i&1 else 2 if (m>>i)&1 else (b>>i&1) for i in I])
            vals.append((c,val,m,b))
        return sorted(vals)
    tables=[make(g) for g in groups]+[make(0)]
    @lru_cache(None)
    def mincost(k,d):
        if k==len(groups) and not any(d):return 0
        best=100
        for c,v,m,b in tables[k]:
            if c>=best:break
            e=tuple(max(0,x-y) for x,y in zip(d,v))
            if k==len(groups) and e==d:continue
            h=mincost(min(k+1,len(groups)),e)
            best=min(best,h+c)
        return best
    def rec(k,d,ac,low):
        if k==len(groups) and not any(d):yield ()
        for idx,(c,v,m,b) in enumerate(tables[k]):
            if idx<low or c>ac:continue
            e=tuple(max(0,x-y) for x,y in zip(d,v))
            if mincost(min(k+1,len(groups)),e)>ac-c:continue
            for r in rec(min(k+1,len(groups)),e,ac-c,idx if k==len(groups) else 0):
                yield ((m,b),)+r
    yield from rec(0,tuple(D),19,0)
def enum():
 out=set()
 for p in [(0,0,0,0,1),(0,0,1,0,2)]:
    for pat in genred(p):
        key=tuple(sorted(pat))
        if key in out:continue
        out.add(key)
        yield pat
if __name__=='__main__':
 zz=list(enum())
 print('count',len(zz))
 info=Counter(vec(x,j) for x,y,j in S)
 for z in zz[:20]:
    print(z, [info[i] for i in z])
