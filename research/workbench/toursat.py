from tourgame import *
from subprocess import run, PIPE
import time,sys
def solve_tours(r=3,common=False,verb=0,mode=0,scale=0,loss=0):
 n=2*r-1-loss; P=range(n);I=range(r)
 C=[];V={};start=time.monotonic()
 def var(x):
    if x not in V:V[x]=len(V)+1
    return V[x]
 def arc(i,p,q):
    return var(('A',0 if common else i,min(p,q),max(p,q))) * (1 if p<q else -1)
 def states(x,rest):
    if len(x)==r:yield x;return
    for m in range(3):
        for v in permutations(rest,m):
            yield from states(x+(v,),rest.difference(v))
 if scale:
    for p in range(n):
        for q in range(p+1,n):
            C.append([arc(0,p,q)*(1 if q-p <= n//2 else -1)])
 # any permutation of positions and players permissible, first response to 0 via player 0
 if not mode:C.append([var(((0,),)+((),)*(r-1))])
 if mode<3:C.append([var(((),)*r)])
 exists=[]
 for x in (states((),set(P)) if mode<2 else product(list(sum(([l for l in permutations(P,i)]for i in range(3)),[])),repeat=r)):
    if mode>=2:
        if sum(2 for l in x if len(l)==2)>n:continue
        pairs=[a for l in x if len(l)==2 for a in l]
        if len(set(pairs))!=len(pairs):continue
    def next_state(u):
        pairs=[a for l in u if len(l)==2 for a in l]
        return len(pairs)==len(set(pairs))
    y=var(x)
    exists.append(y)
    for i,(l) in enumerate(x):
        if len(l)==2:C.append([-y,arc(i,*l)])
    bag=set(sum(x,()))
    for p in P:
        if any(len(l)==2 and l[0]==p for l in x):continue
        targets=[-y]
        if mode>=2:
            choices=[]
            for l in x:
                if l and l[-1]==p:choices.append([l,l[:-1]])
                elif len(l)<2 and p not in l:choices.append([l,l+(p,)])
                else:choices.append([l])
            for u in product(*choices):
                if u!=x and next_state(u):targets.append(var(u))
            C.append(targets)
            continue
        for i,l in enumerate(x):
            if l and l[-1]==p:
                t=l[:-1]
            elif p not in bag and len(l)<2:
                t=l+(p,)
            else:continue
            u=x[:i]+(t,)+x[i+1:]
            targets.append(var(u))
            if mode and p in bag:
                for j,k in enumerate(u):
                    if i!=j and len(k)<2:
                        targets.append(var(u[:j]+(k+(p,),)+u[j+1:]))
        C.append(targets)
 C.append(exists)
 print("size",r,n,len(V),len(C),time.monotonic()-start,flush=True)
 result=run(['offline/solvers/cadical'],input=("p cnf %s %s\n"%(len(V),len(C))+'\n'.join(' '.join(map(str,c))+' 0' for c in C)+'\n').encode(),stdout=PIPE)
 print(result.returncode,time.monotonic()-start,flush=True)
 if result.returncode==10:
    L=set(int(x) for l in result.stdout.splitlines() if l.startswith(b'v') for x in l[1:].split())
    ts=[tournament(n,[(p,q) for p,q in permutations(P,2) if arc(i,p,q)in L]) for i in I]
    print(ts)
    for t in ts:
        print(['/'.join(str(j) for j in P if v>>j&1) for v in t])
    if verb:print([x for x in V if x[0]!='A' and V[x]in L])
    print("verified",len(simple(ts)),flush=True)
    return ts
 else:print(result.stdout[:100])
if __name__=="__main__":solve_tours(*map(int,sys.argv[1:]))

