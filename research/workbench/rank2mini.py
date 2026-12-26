from sat_jobs import run
from search_ds import Formula,core,forbid_pseudocube,projection
from itertools import product,combinations
from rank_budget import bound
from pure_support import cycles
from strengthen import ternary_prisms
from pathlib import Path
import json

def encode(sizes,path,t=0):
 f=Formula();axes=tuple(range(4));box=lambda keep:product(*(range(sizes[i]) for i in keep))
 rows={u:f.var() for u in box(axes)}
 def alts(u,i,n):return [u[:i]+(a,)+u[i+1:] for a in range(n) if a!=u[i]]
 for w,v in rows.items():
    neighbors=[[rows[x] for x in alts(w,i,n)] for i,n in enumerate(sizes)]
    for i in range(t):
        if w[i]!=sizes[i]-1:f.add(-v,*neighbors[i])
    for j,k in combinations(axes,2):f.add(-v,*neighbors[j],*neighbors[k])
 for i,n in enumerate(sizes):
    for a in range(n):f.add(*(v for w,v in rows.items() if w[i]==a))
 if t==0:
    f.add(rows[0,0,0,0])
    # choose a deficient row. At least one such in any nonempty trace.
    # Axis 0 can be assumed only when all sizes equal.
    if len(set(sizes))==1:
        for i in range(1,4):f.add(rows[tuple(int(j==i) for j in axes)])
        for k in range(1,sizes[0]):f.add(-rows[k,0,0,0])
 keep2={}
 for keep in combinations(axes,2):
    vals={u:f.var() for u in box(keep)}
    keep2[keep]=vals
    for w,v in rows.items():f.add(-v,vals[projection(w,keep)])
    rest=tuple(j for j in axes if j not in keep)
    patterns=cycles(tuple(sizes[i] for i in keep))
    covers={c:[] for c in patterns}
    cap=(sizes[keep[0]]-1)*(sizes[keep[1]]-1)
    events=[]
    for b in box(rest):
        layer=lambda u:rows[tuple(u[keep.index(i)] if i in keep else b[rest.index(i)] for i in axes)]
        seen=f.var();events.append(seen)
        for c in patterns:
            v=f.var();covers[c].append(v)
            f.add(*(-layer(u) for u in c),v)
            f.add(-v,seen)
    bound(f,events,cap)
    for events in covers.values():bound(f,events,1)
 for keep in combinations(axes,3):
    vals={u:f.var() for u in box(keep)}
    for w,v in rows.items():f.add(-v,vals[projection(w,keep)])
    if max(sizes[j] for j in keep)<=3:
        for pat in ternary_prisms(tuple(sizes[j] for j in keep)):f.add(*(-vals[u] for u in pat))
    else:forbid_pseudocube(f,vals,False)
    reasons=[]
    for u,v in vals.items():
        for i,k in enumerate(keep):
            if k<t and u[i]!=sizes[k]-1:continue
            r=f.var();reasons.append(r);f.add(-r,v)
            for x in alts(u,i,sizes[k]):f.add(-r,-vals[x])
    f.add(*reasons)
 # Lower and upper via nonisolated label graph and density.
 bound(f,list(rows.values()),1+sum(s-1 for s in sizes)+sum((a-1)*(b-1) for a,b in combinations(sizes,2)))
 f.write(path)
 return list(rows)
def trial(it):
    shape,t,sec=it;stem=f'rank2-{shape}-{t}'
    sizes=tuple(map(int,shape))
    ws=encode(sizes,stem+'.cnf',t)
    res=run(stem,sec,False)
    if res==10:
        vals={int(v) for line in open(stem+'.log') if line.startswith('v ') for v in line.split()[1:] if int(v)>0}
        H=[w for i,w in enumerate(ws,1) if i in vals]
        for J in combinations(range(4),3):assert not core([projection(w,J) for w in H])
        print(stem,len(H),flush=True);Path(stem+'.json').write_text(json.dumps(H))
if __name__=='__main__':
    from multiprocessing import get_context
    from concurrent.futures import ProcessPoolExecutor
    items=[(k,t,300) for k,t in [('3332',0),('3333',0),('3333',4),('4333',0),('4433',0),('4443',0),('4444',0),('4444',4),('5333',0),('5332',0)]]
    with ProcessPoolExecutor(7,mp_context=get_context('fork')) as pool:list(pool.map(trial,items))
