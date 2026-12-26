"""Average local configurations on 5T plus one B."""
from lp6 import *
from lp6_strength import valid
def planes(s,h):
    for j in range(s):
        sub=[0,0,0]
        for x in bits(h):
            base=3**j
            y=x%base+(x//(3*base))*base
            sub[label(x,j)]|=1<<y
        yield sub+[sub[0]|sub[1]|sub[2]]

def border(s,h):
    return sum(1<<x for x in bits(h) if 0 in marked(s,h,x))
def large(s,db,classes):
    return {sum(1<<perm[j] for j in bits(h)) for perm in maps(s) for h in classes[s]}

@lru_cache(None)
def mix_canon(s,a,b):
    if b<a:a,b=b,a
    return min(tuple(sorted(sum(1<<perm[j] for j in bits(h)) for h in [a,b])) for perm in maps(s))

def make_classes():
    classes,db=get_data();mix=[[],[],[]]
    for s in range(3):
        pairs=large(s,db,classes)
        shells={h:border(s,h) for h in pairs}
        for a,b in combinations_with_replacement(sorted(pairs),2):
            if (shells[a]&~b) or (shells[b]&~a):continue
            if mix_canon(s,a,b)!=(a,b):continue
            aa=list(planes(s,a));bb=list(planes(s,b))
            below=[[mix_canon(s-1,x,y) for x,y in zip(si,tj)] for si,tj in zip(aa,bb)]
            runs=Counter((marked(s,u,x),int(bool(v>>x&1))) for u,v in [(a,b),(b,a)] for x in bits(u))
            edges=even(s,a&b);d=sum(n for (sig,e),n in runs.items() if not e or 0 in sig)
            mix[s].append((a,b))
            db[s,(a,b)]=(below,runs,{},edges,d)
    return classes,db,mix

def valid_mix(s,z,p):
    a,b=z
    if not (a|b):return True
    for u,v in [(a,b),(b,a)]:
        for i in bits(u):
            flag=bool(v>>i&1)
            neighbors=[sum((u>>(i+(x-label(i,j))*3**j))&1 for x in range(3) if x!=label(i,j)) for j in range(s)]
            opts=neighbors+[int(flag)]
            if 0 in opts:
                if p>=4:return False
                if p==3 and 1 in opts:return False
    return True

def scale(row,v=1):return [(k,q*v) for k,q in row if q]
def trial(n=5,dep=3,common=True,deep=True,fixed=True,threshold=0,mode='B',b2min=0,b2max=40,b1min=0,b1max=10):
    classes,db,mix=make_classes();M=Model()
    print('classes',[len(l) for l in classes],[len(l) for l in mix],flush=True)
    # bit statuses U=forgotten, F=fixed one, V=varied; all counts summed over fixed labels
    x=defaultdict(list);N=defaultdict(list);Z=defaultdict(list);B=defaultdict(list)
    marked_eq=defaultdict(list);special=defaultdict(list)
    def keys(s):
        for p,m,f,r in indices(n,s):
            for e in ('U','F','V'):
                if e=='V' and s>=dep:continue
                yield p,m,f,r,e
    for s in range(dep+1):
        for p,m,f,r,e in keys(s):
            stage=p+int(e=='U')
            full=(f==0 and e!='F')
            for h in (mix[s] if e=='V' else classes[s]):
                sub,runs,hist,z,b=db[s,h]
                if full:
                    if e=='V':
                        if not h[0] or not h[1] or any(any(a==(0,0) for a in t[:3]) for t in sub):continue
                    elif not h or any(0 in t[:3] for t in sub): continue
                if deep and s+int(e=='V')>0:
                    if e=='V':
                        if not valid_mix(s,h,stage):continue
                    elif not valid(s,h,stage):continue
                if threshold and e!='V' and p==0 and r+max(hist,default=0)>threshold:continue
                v=M.var()
                x[s,p,r,e].append((v,h))
                if (s==0 and e!='V' and h):N[p,r,e].append((v,1))
                if z:Z[s,p,e].append((v,z))
                t=s+int(e=='V')
                if t:
                    if b:B[s,p,r,e].append((v,b))
                    if not b and (h!=(0,0) if e=='V' else h):special[s,p,r,e].append((v,1))
                if t==dep:
                    for sig,c in runs.items():marked_eq[p,r,e,sig].append((v,c))
            M.eq([(v,1) for v,_ in x[s,p,r,e]],comb(f,r)*2**r*(2 if e=='F' else 1))
    print('variables',len(M.bounds),flush=True)
    for s in range(dep+1):
        for p,m,f,r,e in keys(s):
            if s:
                eq=defaultdict(list)
                for var,h in x[s,p,r,e]:
                    c=Counter((k,u) for cell in db[s,h][0] for k,u in zip(('pr','pr','ce','del'),cell))
                    for key,z in c.items():eq[key].append((var,z))
                for k,pr,rr,t in [('pr',p,r+1,(r+1)/(f+1)),('ce',p,r,(f+1-r)/(f+1)),('del',p+1,r,1)]:
                    for v,u in x[s-1,pr,rr,e]:eq[k,u].append((v,-s*t))
                for row in eq.values():M.eq(row)
            if e=='V':
                eq=defaultdict(list)
                for v,(a,b) in x[s,p,r,e]:
                    for w in (a,b):eq['F',canonical(s,w)].append((v,1))
                    eq['U',canonical(s,a|b)].append((v,1))
                for k in ('F','U'):
                    for v,w in x[s,p,r,k]:eq[k,w].append((v,-1))
                for row in eq.values():M.eq(row)
    hist=defaultdict(list)
    for p in range(n+1):
        m=n-p
        if m<dep-1:continue
        for trace in ('U','V'):
            if trace=='U' and m<dep:continue
            for desc in combinations_with_replacement(range(6),m):
                if desc.count(0)>1:continue
                w=sum(c>=3 for c in desc)
                if threshold>0 and p==0 and w>threshold:continue
                for bit in ([-1] if trace=='U' else [0,1]):
                    if bit==0 and 0 in desc:continue
                    if p+int(trace=='U')>=4 and (0 in desc or bit==0):continue
                    v=M.var()
                    hist[p,trace].append((v,desc,bit))
                    for t,key in ([(dep,'U')] if trace=='U' else [(dep,'F'),(dep-1,'V')]):
                        if t>m:continue
                        for sig,z in Counter(combinations(desc,t)).items():
                            r=w-sum(c>=3 for c in sig)
                            sub=(sig,bit) if key=='V' else sig
                            marked_eq[p,r,key,sub].append((v,-z/comb(m,t)))
        if dep!=3:raise NotImplementedError
    for row in marked_eq.values():M.eq(row)
    def total(p,e):
        if e=='C':return total(p,'F')+scale(total(p,'U'),-1)
        return [v for i in range(n-p+1) for v in N[p,i,e]]
    def deficiency(p,e):
        return [(v,1) for v,t,b in hist[p,e] if 0 in t or b==0]
    bs={}
    for p in range(n+1):
        m=n-p
        for e,R in [('U',3),('C',2),('F',3)]:
            if e=='F' and not fixed:continue
            b=bs[p,e]=[M.var(('b',p,e,i)) for i in range(R+1)]
            MULT=2 if e=='F' else 1
            if e!='C' or mode=='B':M.eq([(b[0],1)],MULT)
            else:M.cons([(b[0],1)],MULT)
            if e=='U':M.eq([(b[1],1)],2*m)
            M.eq(total(p,e)+[(v,-1) for v in b])
            for s in range(1,R+1):
                M.cons([(b[s],s),(b[s-1],-2*max(0,m-s+1))])
                # lower using even slices and upper using fully projected ones
                Zs=Z[s,p,'V' if e=='C' else e]
                Zu=Z[s,n-s,'V' if e=='C' else e]
                M.cons(scale(Zs,comb(m,s))+[(b[j],-comb(j,s)) for j in range(s,R+1)])
                M.cons([(b[s],1)]+scale(Zu,-comb(m,s)))
                if e=='C':M.cons([(b[s],1),(bs[p,'U'][s],-1)])
                if e=='F':
                    M.cons(scale(Zs,comb(m,s))+[(bs[p,'U'][j],-comb(j,s)) for j in range(s,4)]+[(bs[p,'C'][j],-comb(j,s)) for j in range(s,3)])
            if e=='U' and p==0:
                M.cons([(b[2],1)],b2max)
                M.cons([(b[2],-1)],-b2min)
                if b2max==b2min:M.cons([(b[3],1)],int(80*(b2max/40)**1.5+1e-8))
                else:
                    slope=80*((b2max/40)**1.5-(b2min/40)**1.5)/(b2max-b2min)
                    M.cons([(b[3],1),(b[2],-slope)],80*(b2max/40)**1.5-b2max*slope)
            if e=='C' and p==0:
                M.cons([(b[1],1)],b1max);M.cons([(b[1],-1)],-b1min)
                if b1min==b1max:M.cons([(b[2],1)],int(40*(b1max/10)**2+1e-8))
                else:
                    slope=0.4*(b1max+b1min)
                    M.cons([(b[2],1),(b[1],-slope)],0.4*b1max**2-b1max*slope)
            if e=='U' and p>0:
                for s in range(1,4):
                    M.cons([(bs[p-1,e][s],comb(m,s)),(b[s],-comb(m+1,s))])
        if m>=3:
            # At every deficient word, all projected-away directions form a pseudocube.
            for e in ('U','V'):
                for s in range(1,min(3,p)+1):
                    C=special[s,p-s,'F' if e=='V' else 'U'] if e=='V' else special[s,p+1-s,'F']
                    # When bit is projected away in U and we vary T axes
                    # only, keep it projected. When bit is in V it is fixed.
                    C=special[s,p-s,'F' if e=='V' else 'U']
                    tot=[v for r in range(m+1) for v in special[s,p-s,'F' if e=='V' else 'U' if True else 'F']] if False else []
                    tot=[v for r in range(m+1) for v in special[s,p-s,r,'F' if e=='V' else 'U']]
                    M.cons(deficiency(p,e)+scale(tot,-1))
                if e=='U':
                    for s in range(min(2,p)+1):
                        tot=[v for r in range(m+1) for v in special[s,p-s,r,'V']]
                        M.cons(deficiency(p,e)+scale(tot,-1))
            if m>=4:
                M.cons(scale(deficiency(p,'U'),-1),-1)
            M.cons(scale(deficiency(p,'V'),-1),-1)
        if m==3:
            M.cons(total(p,'C'),19)
    print('built',len(M.bounds),flush=True)
    return M,N,total,bs,Z,x,hist

def solve(lo=0,hi=40,a=0,b=10,obj='feas',**kwargs):
    M,N,total,bs,Z,x,hist=trial(b2min=lo,b2max=hi,b1min=a,b1max=b,**kwargs)
    res=M.solve({'feas':[],'min':total(0,'F'),'max':scale(total(0,'F'),-1),'min-b':[(bs[0,'U'][2],1)],'min-c':[(bs[0,'C'][1],1)]}[obj])
    if res.success:
        for p in range(6):
            def value(t):return round(sum(float(res.x[v])*k for v,k in t),3)
            print(p,[(s,value(total(p,s)),[round(float(res.x[v]),2) for v in bs.get((p,s),[])]) for s in ['F','U','C']])
            if p<=2:
                for t in ['V','U']:
                    print(t,'defects',round(sum(res.x[v] for v,k,b in hist[p,t] if 0 in k or b==0),2),'alternatives',round(sum(res.x[v] for v,k,b in hist[p,t] if 5 in k or 2 in k),2))
    return res
if __name__=='__main__':
    args=list(map(int,sys.argv[1:5]));solve(*args,obj=sys.argv[5] if len(sys.argv)>5 else 'feas')
