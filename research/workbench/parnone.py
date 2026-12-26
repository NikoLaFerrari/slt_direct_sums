from parreach import *
from parmap import addmap
import pickle
def excluded(s,l):
    if len(l)==1 and l[0]==tuple(range(len(s))):return True
    if len(s)==3 and (0,1,2) in l and all(len(c)==3 and c==(0,1,2) or all(c.count(i)%2==0 for i in c) for c in l):return True
    return False

def update(info,ix,labels):
    def val(t):
        result=0
        for j in t:
            result|=1<<j
        return result
    records=[tuple(sorted(val(j for (i,u),j in ix.items() if u==k) for k in range(len(labels))))]
    for abc in info:
        records.append(tuple(sorted(val(j for (i,u),j in ix.items() if h>>i&1) for h in abc)))
    return tuple(sorted(set(records)))

def noabc(info,labels):
    return not any(sum(1 for h in abc for z in labels if h&z)<8 for abc in info)
def gow(n0,rounds=10):
    S=pickle.load(open(f'pa{n0}.pkl','rb'))
    sts={(s,l,()):q for (s,l),q in S.items() if not excluded(s,l)}
    for n in range(n0,n0+rounds):
        cap=3<<n
        t0=perf_counter();stat=Counter();out={}
        for (s,l,I),q in sts.items():
            pos=allowed(s,l,2*(cap-sum(s)))
            if not pos:continue
            stat['alive']+=1
            if q>3:
                print('extra',n,q,(s,l));return
            for labs in triples(len(s),pos):
                stat['ext']+=1
                if not noabc(I,labs):continue
                stat['nonew']+=1
                r,t,ix=addmap(s,l,labs)
                if easy(r,t) or excluded(r,t):continue
                if freepar(r,t):print('bad');return
                if not allowed(r,t,2*(2*cap-sum(r))):continue
                stat['lift']+=1
                info=update(I,ix,labs)
                out[r,t,info]=3
        print(n,len(sts),dict(stat),len(out),round(perf_counter()-t0,2),flush=True)
        sts=out
        if not sts:break
if __name__=='__main__':gow(int(sys.argv[1]))
