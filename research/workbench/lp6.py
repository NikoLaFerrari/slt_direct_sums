"""Average local configurations of min-five rank-three traces on 6 T inputs."""
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import Counter,defaultdict
from functools import lru_cache
from math import comb
from time import perf_counter as clock
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
import pickle,os,sys
def bits(m):
    while m:
        v=m&-m;yield v.bit_length()-1;m^=v
def label(i,k):return i//(3**k)%3
def point(m,s):return tuple(label(m,j) for j in range(s))
def encode(w):return sum(3**j*v for j,v in enumerate(w))
@lru_cache(None)
def maps(s):
    out=[]
    for p in permutations(range(s)):
        for f in product(range(2),repeat=s):
            out.append([encode([label(i,j)^x if label(i,j)<2 else 2 for j,x in zip(p,f)]) for i in range(3**s)])
    return out
@lru_cache(None)
def canonical(s,m):
    return min(sum(1<<p[i] for i in bits(m)) for p in maps(s))
def projections(s,m):
    for j in range(s):
        sub=[0,0,0]
        for x in bits(m):
            base=3**j
            y=x%base+(x//(3*base))*base
            sub[label(x,j)]|=1<<y
        yield [canonical(s-1,k) for k in sub+[sub[0]|sub[1]|sub[2]]]
@lru_cache(None)
def even(s,m):
    vecs=[0]
    for w in product(range(2),repeat=s):
        z=sum(1<<encode(p) for p in product(*[(x,2) for x in w]))
        vecs.extend([v^z for v in vecs])
    return sum(v&m==v for v in vecs).bit_length()-1
def marked(s,m,x):
    signs=[]
    for j in range(s):
        a=label(x,j)
        line=sum(((m>>(x+(b-a)*3**j))&1)<<b for b in range(3))
        # 0 = center singleton, 1 = center in double, 2 = center in triple
        # 3 = private against center, 4 = private pair, 5 = private triple
        if a==2:signs.append(line.bit_count()-1)
        elif line==3:signs.append(4)
        else:signs.append(5 if line==7 else 3)
    return tuple(sorted(signs))
def patterns():
    classes=[set() for i in range(4)]
    db={}
    D={}
    for line in open('triple_profiles.txt'):
        m,z,b,c=map(int,line.split());classes[3].add(m);D[m]=z
    for s in reversed(range(4)):
        for m in sorted(classes[s]):
            down=list(projections(s,m))
            for nodes in down:classes[s-1].update(nodes)
            runs=Counter(marked(s,m,x) for x in bits(m))
            z=D[m] if s==3 else even(s,m)
            hist=Counter(sum(k>=3 for k in r) for r in runs for _ in range(runs[r]))
            b=sum(v for k,v in runs.items() if 0 in k)
            assert all(k.count(0)<=1 for k in runs)
            db[s,m]=(down,runs,hist,z,b)
    return [sorted(l) for l in classes],db

def get_data():
    if not os.path.exists('tridb.pickle'):
        data=patterns();pickle.dump(data,open('tridb.pickle','wb'))
    return pickle.load(open('tridb.pickle','rb'))

class Model:
    def __init__(self):
        self.varmap={};self.bounds=[];self.tables=[([],[],[],[]),([],[],[],[])]
    def var(self,k=None,lo=0,hi=None):
        if k is None:k=len(self.bounds)
        if k not in self.varmap:
            self.varmap[k]=len(self.bounds)
            self.bounds.append((lo,hi))
        return self.varmap[k]
    def cons(self,row,rhs=0,eq=False):
        a,b,v,bs=self.tables[int(eq)]
        for col,val in row:
            if val!=0:a.append(len(bs));b.append(col);v.append(val)
        bs.append(rhs)
    def eq(self,row,rhs=0):self.cons(row,rhs,True)
    def solve(self,obj,display=False):
        arrays=[]
        n=len(self.bounds)
        for a,b,v,bvals in self.tables:
            A=sparse.coo_matrix((v,(a,b)),shape=(len(bvals),n)).tocsc()
            A.sum_duplicates();A.eliminate_zeros()
            arrays.extend([A,bvals])
            print(A.shape,A.nnz,flush=True)
        c=np.zeros(n)
        for i,k in obj:c[i]=k
        res=linprog(c,*arrays,bounds=self.bounds,method=os.getenv('SLT_METHOD','highs-ds'),options={'disp':display,'time_limit':float(os.getenv('SLT_SECONDS','200'))})
        print(res.message,res.fun,flush=True)
        return res
def weighted(keys,b):return [(x,a*b) for x,a in keys]
def indices(n,s):
    for p in range(n-s+1):
        m=n-p; f=m-s
        for r in range(f+1):yield p,m,f,r
def lp(n=6,depth=3,histogram=True,threshold=0,degree2=True):
    assert n==6
    classes,db=get_data();M=Model()
    print('classes',[len(l) for l in classes],flush=True)
    x=defaultdict(list);N=defaultdict(list);Z=defaultdict(list);B=defaultdict(list);C=defaultdict(list)
    y=defaultdict(list);marked_eq=defaultdict(list)
    start=clock()
    for s in range(depth+1):
      for p,m,f,r in indices(n,s):
        for h in classes[s]:
            sub,runs,hist,z,b=db[s,h]
            if not f:
                # A pure projection retains all three labels at each axis.
                if not h or any(0 in t[:3] for t in sub): continue
                if m<=2 and b:continue
            if threshold>0 and p==0 and s+f==n and r+max(hist,default=0)>threshold:continue
            var=M.var()
            x[s,p,r].append((var,h))
            if s==0 and h:N[p,r].append((var,1))
            if z:Z[s,p].append((var,z))
            if s and not b and h:C[s,p,r].append((var,1))
            if b:B[p].append((var,b/s if s else 0))
            if s==1 and h==4:y[p,r].append((var,m))
            if s==depth and histogram:
                for sig,c in runs.items():marked_eq[p,r,sig].append((var,c))
        M.eq([(v,1) for v,_ in x[s,p,r]],comb(f,r)*2**r)
    print('variables',len(M.bounds),clock()-start,flush=True)
    for s in range(1,depth+1):
        for p,m,f,r in indices(n,s):
            eq=defaultdict(list)
            for var,h in x[s,p,r]:
                c=Counter((k,u) for cell in db[s,h][0] for k,u in zip(('pr','pr','ce','del'),cell))
                for key,z in c.items():eq[key].append((var,z))
            for k,pr,rr,t in [('pr',p,r+1,(r+1)/(f+1)),('ce',p,r,(f+1-r)/(f+1)),('del',p+1,r,1)]:
                for v,u in x[s-1,pr,rr]:eq[k,u].append((v,-s*t))
            for row in eq.values():M.eq(row)
    if histogram:
        for p in range(n-depth+1):
            m=n-p
            for full in combinations_with_replacement(range(6),m):
                if full.count(0)>1 or (not full or not p) and threshold>0 and sum(k>=3 for k in full)>threshold:continue
                v=M.var()
                w=sum(k>=3 for k in full)
                for sig,z in Counter(combinations(full,depth)).items():
                    r=w-sum(k>=3 for k in sig)
                    marked_eq[p,r,sig].append((v,-z/comb(m,depth)))
        for row in marked_eq.values():M.eq(row)
    def total(p):
        return [v for i in range(n-p+1) for v in N[p,i]]
    bs={}
    for p in range(n+1):
        m=n-p
        if m<=3: continue
        bs[p]=[M.var(('B',p,i)) for i in range(4)]
        b=bs[p]
        M.eq([(b[0],1)],1)
        if m>=5:M.eq([(b[1],1)],2*m)
        M.eq(total(p)+[(i,-1) for i in b])
        for s in (1,2,3):
            M.cons([(b[s],s),(b[s-1],-2*(m-s+1))])
            if s>depth:continue
            M.cons([(b[s],1)]+weighted(Z[s,n-s],-comb(m,s)))
            M.cons(weighted(Z[s,p],comb(m,s))+[(b[j],-comb(j,s)) for j in range(s,4)])
        M.cons(weighted(total(p),-1),-2**(m-1))
    # Every singleton in a projection forces a pseudocube on any
    # chosen subset of projected-away axes over that word.
    for p in range(1,n):
        for r in range(n-p):
            for s in range(1,min(p,depth)+1):
                M.cons(y[p,r]+weighted(C[s,p-s,r],-1))
    if degree2:
        # Saturated local bounds in higher projections.
        for s in range(1,depth+1):
            for p in range(n-s+1):
                f=n-p-s
                M.cons(Z[s,p],2**s*sum(comb(f,d)*2**d for d in range(4-s)))
    print('built',clock()-start,flush=True)
    return M,N,total,bs,y,x,db
if __name__=='__main__':
    dep=int(sys.argv[1]) if len(sys.argv)>1 else 3
    M,N,total,bs,y,x,db=lp(depth=dep,histogram=True)
    for mode in sys.argv[2:] or ['min']:
        if mode=='min':obj=total(0)
        elif mode=='max':obj=weighted(total(0),-1)
        elif mode=='degree':obj=[(bs[0][2],1)]
        elif mode=='min-high':obj=N[0,6]
        else:obj=[]
        res=M.solve(obj)
        if not res.success:break
        for p in range(7):
            print('p',p,'N',sum(k*res.x[v] for v,k in total(p)).round(2),'b',res.x[bs.get(p,[])].round(2),'n by weight',[round(sum(float(res.x[v]) for v,k in N[p,r]),2) for r in range(7-p)],'defects',[round(sum(float(res.x[v])*k for v,k in y[p,r]),2) for r in range(6-p)])
        for p in range(4):
            counts=Counter()
            for r in range(6-dep-p+1):
                for v,h in x[dep,p,r]:
                    if res.x[v]>1e-6:
                        sub,runs,hist,z,b=db[dep,h]
                        counts[(h.bit_count(),z,b)]+=round(float(res.x[v]),4)
            print(p,counts.most_common(12))
