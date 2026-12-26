from pdaut import *
def layers(s,ls,budget,poss,q):
    # q=3 use optimized function
    if q==3:yield from triples(len(s),poss);return
    m=len(s);full=(1<<m)-1
    seen=set()
    for nonbox,masks in poss:
        cost={z:sum(s[j] for j in bits(z)) for z in masks}
        def go(prev,start,covered,twice,room):
            rest=q-len(prev)
            need=full&~twice
            if rest==0:
                if not need and prev not in seen:
                    seen.add(prev);yield prev
                return
            must=(need if rest==1 else full&~covered if rest==2 else 0)
            for i in range(start,len(masks)):
                h=masks[i]
                if not h&~twice and not h&nonbox:continue
                if must&~h or h&twice&~nonbox:continue
                extra=0 if not h&twice else cost.get(h&twice)
                if extra is None:extra=sum(s[j] for j in bits(h&twice))
                if extra>=room:continue
                yield from go(prev+(h,),i,covered|h,twice|(covered&h),room-extra)
        yield from go((),0,0,0,budget)

def goall(cap=3,maxn=8,verbose=False,limit=16,closure=True):
    # q = number of symbols on next axis at most previous number
    sts={((q and (1,)*q), (tuple(range(q)),)):q for q in range(3,6)}
    for n in range(1,maxn):
        bound=cap<<n
        t=perf_counter();stat=Counter();sz=Counter();out={};ok={}
        for (s,l),q in sorted(sts.items(),key=lambda z:-z[1]):
            budget=2*(bound-sum(s))
            if len(s)>limit:
                print('overflow',n,len(s),q);raise SystemExit
            poss=allowed(s,l,budget)
            if not poss:continue
            ok[s,l]=q
            sz[len(s)]+=1
            for b in range(3,q+1):
                for labs in layers(s,l,budget,poss,b):
                    stat['ext',b]+=1
                    r,t2=add_color(s,l,labs)
                    if sum(r)>=2*bound:continue
                    if freepar(r,t2):print("TERMINAL",n+1,s,l,labs,r,t2,flush=True);raise SystemExit(2)
                    if easy(r,t2):continue
                    if freepar(r,t2):
                        print('COUNTER',r,t2,s,l,labs);raise SystemExit
                    if n+1<maxn:
                        state=canonical(r,t2)
                        out[state]=max(b,out.get(state,0))
        print(n,len(sts),'alive',len(ok),dict(Counter(ok.values())),'components',dict(sorted(sz.items())),'time',round(perf_counter()-t,2),'ext',dict(stat),flush=True)
        if verbose:
            import pickle
            pickle.dump(ok,open(f'pd{n}.pkl','wb'))
        sts=out
    print('done',flush=True)
if __name__=='__main__':goall(3,int(sys.argv[1]),True)
