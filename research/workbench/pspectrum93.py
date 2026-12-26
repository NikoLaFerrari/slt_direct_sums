from collections import Counter,defaultdict
import sys
sys.path.insert(0,'project/search')
from parity_size import lines, even_dimension, example, pair_key
from itertools import product, permutations, combinations
from functools import lru_cache
import time, pickle

def slots(rows):
 a=list(range(len(rows)));long=[]
 for group in lines(rows):
    assert len(group)>=2
    if len(group)==2:
        i,j=(a[u] for u in group)
        if i!=j:a=[i if v==j else v for v in a]
    else:long.append(group)
 g=defaultdict(list)
 for i,w in zip(a,rows):g[i].append(w)
 d={v:k for k,v in enumerate(g)}
 m=tuple(g.values())
 e=tuple(sorted(set(tuple(sorted(d[a[i]] for i in c)) for c in long)))
 return m,e

def masks(m):
 while m:
    b=m&-m;yield b.bit_length()-1;m^=b

def easy(parts,e):
 return any(not any(c.count(i)==1 for c in e) for i in range(len(parts)))

@lru_cache(maxsize=2048)
def choice(sizes,e):
 m=len(sizes)
 valid=[(sum(1<<j for j in set(c)),sum(1<<j for j in c if c.count(j)==1)) for c in e]
 cand={}
 for x in range(1,1<<m):
    if all(not x&b or (x&a).bit_count()!=1 for a,b in valid):
        cand[x]=sum(sizes[j] for j in masks(x))
 return cand

def small(sizes,tot,lo=0,mask=0):
 yield mask
 for i in range(lo,len(sizes)):
    if sizes[i]<tot:yield from small(sizes,tot-sizes[i],i+1,mask+(1<<i))

def extensions(sizes,e,n,limit):
 m=len(sizes)
 full=(1<<m)-1
 cand=choice(sizes,e)
 if not cand:return
 options=sorted(cand,key=lambda j:(cand[j],j))
 room=limit-2*sum(sizes)
 top=(limit-1)//n
 if n==3:
    low=sorted(small(sizes,room))
    for ia,a in enumerate(options):
        if cand[a]>top:break
        for b in options[ia:]:
            if 2*cand[b]+cand[a]>=limit:break
            if (a|b)!=full:continue
            for extra in low:
                if extra&~(a&b):continue
                c=(a^b)|extra
                if c in cand and (cand[c],c)>=(cand[b],b):yield a,b,c
    return
 def visit(path,start,left,once,twice):
    count=n-len(path)
    if count==0:
        if twice==full:yield path
        return
    if count==1 and once!=full:return
    need=full^twice if count==1 else full^once if count==2 else 0
    for i in range(start,len(options)):
        h=options[i]
        if count*cand[h]>=left:break
        if need&~h:continue
        yield from visit(path+(h,),i,left-cand[h],once|h,twice|(once&h))
 yield from visit((),0,limit,0,0)

def normalize43(rows):
 def norm(w,v):
    tab=Counter(p[v] for p in rows)
    return (8,17,18).index(tab[w[v]])
 normed=tuple(tuple(norm(p,j) for j in range(4)) for p in rows)
 return min(tuple(sorted(tuple(w[i] for i in perm) for w in normed)) for perm in permutations(range(4)))

def freqs(rows):
 return tuple(sorted(tuple(sorted(Counter(w[j] for w in rows).values())) for j in range(len(rows[0]))))

def reduction(parts,e):
 return len(parts)==4 and e==((0,1,2,3),)

@lru_cache(maxsize=50000)
def trivial(rows):
 p,e=slots(rows)
 return easy(p,e) or len(rows[0])==2 and reduction(p,e)

def rank(p,e):
 piv={}
 for line in e:
    z=0
    for i in line:z^=1<<i
    while z:
        j=z.bit_length()
        if j not in piv:piv[j]=z;break
        z^=piv[j]
 return len(p)-len(piv)

def cantextend(p,e,r,mode):
 if 'a' in mode and r>=4:
    from parlift3 import inc_for, nb_options
    sizes=tuple(map(len,p));room=2*((3<<r)-sum(sizes))
    m=len(p)
    order=sorted(range(m),key=lambda j:sizes[j])
    s=tuple(sorted(sizes))
    for nb in nb_options(s,room):
        if any(not (nb>>j&1) and sum(s[k] for k in masks(nb))+s[j]<room for j in range(m)):continue
        h=sum(1<<order[i] for i in masks(nb))
        if inc_for(m,e,h):return False
    return True
 return False

def run(mode=''):
 stats=defaultdict(Counter)
 cases=Counter();pairs=set();examples={}
 t=time.perf_counter();cnt=0
 nx=normalize43(example())
 def visit(rows,q,prevsize=0):
    nonlocal cnt
    r=len(rows[0]);c=stats[r];c['gen']+=1
    if r>7:
        print('overflow',rows);raise SystemExit
    if any(len({(w[i],w[-1]) for w in rows})<8 for i in range(r-1)):return
    if r==2:
        key=pair_key(rows,q)
        if key in pairs:return
        pairs.add(key)
    c['pairs']+=1
    # Optionally take a projection with the largest initial size among equal widths.
    if 'm'in mode and r>2:
        # nonincreasing width, so only consider replacing penultimate by final.
        if len(set(w[-2] for w in rows))==q:
            other={w[:-2]+w[-1:] for w in rows}
            if len(other)>prevsize:return
    c['order']+=1
    p,e=slots(rows)
    if rank(p,e)==0:
        a=freqs(rows)
        if len(rows)==43:assert nx==normalize43(rows)
        cases[r,len(rows),a]+=1
        examples.setdefault((r,len(rows),a),rows)
        assert not even_dimension(rows)
        c['term']+=1
        if len(rows)==93: print("hit93", [(axes,len(set(tuple(x[j] for j in axes) for x in rows))) for axes in combinations(range(r),3)]);pickle.dump(rows,open("par93.pkl","wb"));return
    if easy(p,e):return
    if r==2 and reduction(p,e):return
    c['active']+=1
    if 'p'in mode and r>2:
        for i in range(r-1):
            sub=tuple(sorted(set((w[i],w[-1]) for w in rows)))
            if trivial(sub):return
    if 't'in mode and r>3:
        for i,j in combinations(range(r-1),2):
            sub=tuple(sorted(set((w[i],w[j],w[-1]) for w in rows)))
            if trivial(sub):return
    c['projections']+=1
    if cantextend(p,e,r,mode):return
    c['extend']+=1
    for b in range(3,q+1):
        for labs in extensions(tuple(map(len,p)),e,b,3<<(r+1)):
            data=tuple(w+(k,) for k,z in enumerate(labs) for i in masks(z) for w in p[i])
            visit(data,b,len(rows))
 for q in (3,):
    visit(tuple((a,) for a in range(q)),q)
    print(q,round(time.perf_counter()-t,2),dict(cases),flush=True)
 for r in sorted(stats):print(r,dict(stats[r]))
 pickle.dump(examples,open('pspec'+mode+'.pkl','wb'))
 print('DONE',flush=True)
if __name__=='__main__':run(sys.argv[1])
