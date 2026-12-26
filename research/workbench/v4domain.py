from v4gp import *
from math import ceil
class D:
    def __init__(self,q):
        self.q=q;self.full=(1<<q)-1
        self.t=tab=tables(q)
        self.ALL=(1<<len(tab))-1
        self.same=[]
        for s in (0,1):
            pairs=[[bytearray((len(tab)+7)//8)for j in range(q)]for i in range(q)]
            for k,tt in enumerate(tab):
                for i,x in enumerate(tt[s]):
                    for j in range(i):
                        if x==tt[s][j]:pairs[i][j][k>>3]|=1<<(k&7)
            mats=[[int.from_bytes(pairs[max(i,j)][min(i,j)],'little')if i!=j else self.ALL for i in range(q)]for j in range(q)]
            self.same.append(mats)
    @lru_cache(None)
    def const(self,s,S):
        a=list(bits(S))
        u=self.ALL
        for j in a[1:]:u&=self.same[s][a[0]][j]
        return u
    @lru_cache(None)
    def cover(self,p,U):
        # all candidates with a fixed pair of excluded endpoint labels
        A=U
        sol=0
        while True:
            B=U^A
            sol|=(self.const(0,A)&~self.const(0,A|1<<p) if A else self.ALL)&(self.const(1,B)&~self.const(1,B|1<<p) if B else self.ALL)
            if not A:break
            A=(A-1)&U
        return sol
    def allowed(self,a,b,m,req):
        u=self.ALL
        for x in req:u&=self.const(0,x)|self.const(1,x)
        if not u:return 0
        old=0
        for i,row in enumerate(a):
            hit=masksum(b[j] for j in bits(row))^1<<i
            bad=self.cover(i,hit)
            need=m+max(0,6-row.bit_count())
            u&=~(bad if need>=16 else (bad&old))
            if not u:return 0
            old|=bad
        return u
@lru_cache(None)
def dn(q):return D(q)
def initial(a,diag=False):
    b=transpose(a)
    k=sum(t.bit_count()for t in a)
    req=chainreq(a)
    if req==None:return
    opts=[]
    for side,(u,v) in enumerate(((a,b),(b,a))):
        x=dn(len(u)).allowed(u,v,k,[t[side]for t in req])
        if not x:return
        opts.append(x)
    a0,a1=dn(len(a)),dn(len(b))
    ok=False
    for _ in range(2):
        for x,y in req:
            for i,j,u,v in ((0,1,x,y),(1,0,y,x)):
                p,q=(a0,a1)[i],(a0,a1)[j]
                if not opts[i]&p.const(0,u):opts[j]&=q.const(1,v)
                if not opts[i]&p.const(1,u):opts[j]&=q.const(0,v)
                if not opts[j]:return
    return opts
if __name__=='__main__':
 import time
 for m in range(4,8):
    for n in range(m,8):
        t=time.time()
        g=[(a,r) for a in graphs(m,n)if (r:=initial(a))]
        print(m,n,len(g),Counter(sum(x.bit_count()for x in a)for a,b in g),round(time.time()-t,3),'maxdom',max((r[0].bit_count()*r[1].bit_count()for a,r in g),default=0),flush=True)

