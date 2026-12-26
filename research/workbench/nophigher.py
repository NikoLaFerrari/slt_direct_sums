from nopfour import *
import pickle
def step(start,limit,mode):
    out=[]
    stats=Counter()
    for T in start:
        n=len(T[0])
        max3=len(set(w[:3] for w in T)) if all(max(w[i] for w in T)==2 for i in range(3)) else None
        s,l,o=new_state(T)
        k=free(len(s),[xor(1<<j for j in c) for c in l])[1]
        if not k:
            print('COUNTER',len(T),n,T);raise SystemExit
        if len(s)>14:stats['big']+=1;continue
        poss=allowed(s,l,2*((limit<<(n-3))-len(T)))
        if not poss:continue
        stats['input']+=1
        for labels in triples(len(s),poss):
            U=extended(T,o,labels)
            stats['ext']+=1
            if 't'in mode and not all(viable(U,(i,j,n),limit,max3) for i,j in combinations(range(n),2)):continue
            stats['triples']+=1
            r,g,p=new_state(U)
            if not all(any(i in c and c.count(i)==1 for c in g) for i in range(len(r))):continue
            stats['comp']+=1
            if 'l'in mode and len(r)<=14 and not allowed(r,g,2*((limit<<(n-2))-len(U))):continue
            stats['lift']+=1
            if 'f'in mode and not all(viable(U,I,2*limit) for I in combinations(range(n+1),4)):continue
            stats['good']+=1
            stats['s',len(r)]+=1
            out.append(U)
    print(n+1,dict(stats),flush=True)
    return out

if __name__=='__main__':
    limit=int(sys.argv[1])
    out=[]
    for sh in ((3,3,3),(3,3,4),(3,3,5),(3,4,4),(4,4,4)):
        run3(sh,limit,sys.argv[2],out)
    while out and len(out[0][0])<8:
        pickle.dump(out,open('par'+str(limit)+'-'+str(len(out[0][0]))+'.pkl','wb'))
        out=step(out,limit,sys.argv[2])
