from lp6 import *
@lru_cache(None)
def valid(s,h,p):
 if not h:return True
 W=list(bits(h))
 neighbors={}
 force=defaultdict(set)
 tight=set()
 for w in W:
    ways=[[w+(b-label(w,j))*3**j for b in range(3) if b!=label(w,j) and h>>(w+(b-label(w,j))*3**j)&1] for j in range(s)]
    neighbors[w]=ways
    if not all(ways):
        if p>=4:return False
        tight.add(w)
        if p>=3 and any(len(z)==1 for z in ways):return False
    for j,u in enumerate(ways):
        if len(u)==1 and (w in tight or label(w,j)<2):force[w].add(u[0])
 if not tight:return True
 if p==2:
    # Pair deletion: with t>=2 projected-out axes, a deficient row
    # carries a fixed 2-pseudocube. A cycle of forced pairs is impossible.
    for i,j in combinations(range(s),2):
        pairs=defaultdict(set)
        for w in W:pairs[label(w,i),label(w,j)].add(w)
        marked=defaultdict(set)
        for (a,b),delset in pairs.items():
            state=set(W)-delset
            while state:
                dead=[]
                for x in state:
                    off=[k for k,u in enumerate(neighbors[x]) if not any(z in state for z in u)]
                    if len(off)>1 or (off and label(x,off[0])<2):dead.append(x)
                if not dead:break
                state.difference_update(dead)
            for x in tight-state:marked[x].add((a,b))
        for t,edges in marked.items():
            parent=list(range(6))
            for a,b in edges:
                l,r=parent[a],parent[b+3]
                if l==r:return False
                parent=[l if x==r else x for x in parent]
 return True

def strengthen(M,N,total,bs,y,x,db,sh=0,lo=0,hi=60):
    # All projected label graphs are connected.
    for p,b in bs.items():
        m=6-p; M.eq([(b[1],1)],2*m)
        if p>0:
            for d in (2,3):
                M.cons([(bs[p-1][d],comb(m,d)),(b[d],-comb(m+1,d))])
    # Exact presence of each private label at a given axis forces some
    # neighbors on all projected traces. All rows at that value need >=4
    # moves in the other five directions.
    M.cons([(bs[0][2],1)],hi)
    M.cons([(bs[0][2],-1)],-lo)
    if lo==hi:
        M.cons([(bs[0][3],1)],int(160*(lo/60)**1.5+1e-8))
    elif sh:
        slope=(160*(hi/60)**1.5-160*(lo/60)**1.5)/(hi-lo)
        M.cons([(bs[0][3],1),(bs[0][2],-slope)],160*(hi/60)**1.5-hi*slope)
    # Loss of one active coordinate in any restriction with four varied
    # coordinates forces movement on all the other three.
    for (s,p,r),rows in x.items():
        if s==0 or p<2:continue
        for v,h in rows:
            if not valid(s,h,p):M.bounds[v]=(0,0)
    # For each projection to n>=4 all true rank <=3 traces have a
    # removal seed on each specific four-projection.
    M.cons([(i,-z) for r in range(4) for i,z in y[2,r]],-1)
    # Seed of any 4-slice, even after fixing one/two additional inputs.
    # Average over all partitions of the projection into four and the rest.
    for p in (0,1,2):
        m=6-p; f=m-4
        for r in range(f+1):
            # For a degree-deficient row of weight w with its sole missing
            # direction central, chance that this is in a random group of four
            # while there are exactly r private labels in the fixed set.
            row=[]
            for w in range(m):
                prob=comb(w,r)*comb(m-w-1,f-r)/comb(m,f)
                row+=weighted(y[p,w],-prob)
            row+=N[6-f,r]
            M.cons(row)
    return M
if __name__=='__main__':
    d=int(sys.argv[1]);lo=int(sys.argv[2]);hi=int(sys.argv[3])
    M,N,total,bs,y,x,db=lp(depth=d)
    strengthen(M,N,total,bs,y,x,db,1,lo,hi)
    obj=sys.argv[4] if len(sys.argv)>4 else "min"
    request={'min':total(0),'max':weighted(total(0),-1),'feas':[],'min-b':[(bs[0][2],1)],'max-b':[(bs[0][2],-1)],'min-h':N[0,6]}[obj]
    res=M.solve(request)
    if res.success:
        for p in range(7):
            print('p',p,'N',sum(k*res.x[v] for v,k in total(p)).round(2),'b',res.x[bs.get(p,[])].round(2),'n by weight',[round(sum(float(res.x[v]) for v,k in N[p,r]),2) for r in range(7-p)],'defects',[round(sum(float(res.x[v])*k for v,k in y[p,r]),2) for r in range(6-p)])
