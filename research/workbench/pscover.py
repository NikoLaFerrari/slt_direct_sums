from psassign import *
from search_ds import core,projection
def split(W,b,mask):
 I,z,f,o=b;O=[i for i in range(len(W[0])) if i not in I]
 g=[3-v-w for v,w in zip(z,f)]
 a=sum(1 for v,w in zip(f,o[0]) if v==w)
 p=[i for j,i in enumerate(O) if mask>>j&1]
 q=[i for i in O if i not in p]
 def emit(row,x,p):
    return tuple(int(row[i]==v) for i,v in zip(I,x))+tuple(row[j] for j in p)
 rows=[(emit(w,f,p),emit(w,g,q)) for w in W]
 return rows,a+len(p),len(I)-a+len(q)
def find(rows,a,b):
 V=[sorted(set(x[s] for x in rows)) for s in range(2)]
 g=[{} for s in range(2)]
 for s,lim in enumerate([a,b]):
    for I in combinations(range(len(V[s][0])),lim):g[s][I]=[projection(x,I) for x in V[s]]
 ok=[{},{}]
 def valid(s,x):
    if x not in ok[s]:
        ok[s][x]=next((I for I,pts in g[s].items() if core([pts[j] for j in masks(x)])),None)
    return ok[s][x]
 nei=[[sum(1<<V[1-s].index(x[1-s]) for x in rows if x[s]==v) for v in V[s]] for s in range(2)]
 def rec(actual,unpicked):
    for s in range(2):
        bad=valid(s,actual[s])
        if bad!=None:return
    opts=[]
    for s in range(2):
        for j in masks(unpicked[s]):
            pend=nei[s][j]&~actual[1-s]
            if not pend:continue
            if valid(s,actual[s]|1<<j)!=None:
                aa=actual.copy();uu=unpicked.copy();uu[s]^=1<<j
                aa[1-s]|=pend;uu[1-s]&=~pend
                return rec(aa,uu)
            opts.append((pend.bit_count(),s,j))
    if not opts:return [[V[s][i] for i in masks(actual[s])] for s in range(2)]
    val,s,j=max(opts)
    aa=actual.copy();uu=unpicked.copy()
    aa[s]|=1<<j;uu[s]^=1<<j
    if r:=rec(aa,uu):return r
    aa=actual.copy();aa[1-s]|=nei[s][j];uu[1-s]&=~aa[1-s]
    return rec(aa,uu)
 return rec([0,0],[(1<<len(z))-1 for z in V])
if __name__=='__main__':
 for W in examples():
    t=Counter()
    for B in balanced(W):
        for h in range(1<<(len(W[0])-len(B[0]))):
            rows,a,b=split(W,B,h)
            r=find(rows,a,b)
            t[len(B[0]),a,b,bool(r)]+=1
            if r and sum(t.values())<=3:print('FOUND',len(W),len(B[0]),a,b,B[:3],r,flush=True)
    print(len(W),t,flush=True)
