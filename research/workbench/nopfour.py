from noplift import *
from math import prod
def triples(m,poss):
    full=(1<<m)-1
    seen=set()
    for nonbox,masks in poss:
        S=set(masks)
        for ia,a in enumerate(masks):
            for b in masks[ia:]:
                if (a|b)!=full:continue
                both=a&b
                h=both&nonbox
                choice=h
                while True:
                    c=(a^b)|choice
                    if c>=b and c in S:
                        t=(a,b,c)
                        if t not in seen:
                            seen.add(t)
                            yield t
                    if not choice:break
                    choice=(choice-1)&h

def extended(T,owner,labels):
    return tuple((*w,k) for k,h in enumerate(labels) for w,j in zip(T,owner) if h>>j&1)

def project4(T,coords):
    table=defaultdict(set)
    for w in T:
        v=tuple(w[i] for i in coords)
        table[v].add(tuple(w[i] for i in range(len(w)) if i not in coords))
    return table

def viable(T,coords,limit,maxsize=None):
    tab=project4(T,coords)
    D=tuple(sorted(tab))
    if any(len({(w[i],w[j]) for w in D}) <=7 for i,j in combinations(range(len(coords)),2)):return False
    if len(D)>=limit or maxsize and len(D)>maxsize:return False
    sizes,lines,owner=new_state(D)
    if not (poss:=allowed(sizes,lines,2*(limit-len(D)))):return False
    m=len(sizes)
    cannot=0
    maps=defaultdict(int)
    for w,j in zip(D,owner):
        vals=tab[w]
        if len(vals)>1<<(len(T[0])-len(coords)):cannot|=1<<j
        for v in vals:maps[v]|=1<<j
    for nb,masks in poss:
        if cannot&~nb:continue
        # on projecting tail coordinates, last masks need not occur exactly; at each word
        # a union of active masks is enough. An admissible mask for some nb must be a
        # union of actually possible masks.
        ok=True
        for h in maps.values():
            if h in masks:continue
            val=0
            for z in masks:
                if not z&~h:val|=z
            if val!=h:ok=False;break
        if ok:return True
    return False

def run3(sh,limit,mode='t',out=None):
    stats=Counter()
    for T,sz,ls,owners,poss in generate(sh,limit):
        stats['input']+=1
        for masks in triples(len(sz),poss):
            stats['ext']+=1
            U=extended(T,owners,masks)
            if 't'in mode and not all(viable(U,(i,j,3),limit,len(T) if sh==(3,3,3) else None) for i,j in combinations(range(3),2)):continue
            stats['viable']+=1
            s,l,o=new_state(U)
            if not all(any(i in c and c.count(i)==1 for c in l) for i in range(len(s))):continue
            stats['comp']+=1
            if 'l'in mode and len(s)<=13 and not allowed(s,l,2*(2*limit-len(U))):continue
            stats['good']+=1
            stats['s',len(s)]+=1
            if out is not None:out.append(U)
    print(sh,dict(stats),flush=True)

if __name__=='__main__':
    lim=int(sys.argv[1])
    for sh in combinations_with_replacement(range(3,1+(lim-1)//4),3):
        if sh[1]<5:run3(sh,lim,sys.argv[2])
