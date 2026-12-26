from tag4sat import *
from concurrent.futures import ThreadPoolExecutor
import subprocess,time

def boundary(path,kinds='TTTT',maxB=None,minN=None,maxN=None,border=True):
    f=Formula();add=f.add
    dims=[3 if s in 'TAP' else 4 for s in kinds];q=range(4)
    words=list(product(*(range(n) for n in dims)))
    s={w:f.var() for w in words};b={w:f.var() for w in words}
    add(*s.values())
    for w in words:
        add(-b[w],s[w]);opts=[]
        for i,k in enumerate(kinds):
            a=[s[w[:i]+(v,)+w[i+1:]] for v in range(dims[i]) if v!=w[i]]
            if k in 'PQ' or (k=='T' and w[i]<2):add(-s[w],*a)
            add(-s[w],b[w],*a);opts.append(a)
        for a,z in combinations(opts,2):add(-s[w],*a,*z)
        for h in product(*opts):add(-b[w],*(-u for u in h))
    add(*b.values())
    forbid_pseudocube(f,s,False)
    for I in combinations(q,3):
        v={h:f.var() for h in product(*(range(dims[i]) for i in I))}
        for w in words:add(-b[w],v[projection(w,I)])
        if border:
            if all(dims[i]==3 for i in I):
                for sub in ternary_prisms((3,3,3)):add(*(-v[h] for h in sub))
            else:forbid_pseudocube(f,v,False)
    if maxB is not None:capat(f,b.values(),maxB)
    if maxN is not None:capat(f,s.values(),maxN)
    if minN is not None:capat(f,[-x for x in s.values()],len(s)-minN)
    # Normalize around a boundary cell. The inactive direction and private flags
    # are not fixed here, maximization alone breaks the alphabet symmetries.
    def lex(fn):lex_max(f,((b[w],b[fn(w)]) for w in words),60)
    for i,k in enumerate(kinds):
        for a,c in combinations(range(2 if k=='T' else dims[i]),2):
            lex(lambda w:w[:i]+(a if w[i]==c else c if w[i]==a else w[i],)+w[i+1:])
    for i,j in combinations(q,2):
        if kinds[i]==kinds[j]:
            def fn(w):
                t=list(w);t[i],t[j]=t[j],t[i];return tuple(t)
            lex(fn)
    f.write(path);return f.variables,f.clauses
if __name__=='__main__':
 def test(k):
    name='border-'+k
    with open(name+'.log','w') as f1:
        a=boundary(name+'.cnf',k);t=time.monotonic();z=subprocess.run(['timeout','450',sys.argv[1],name+'.cnf'],stdout=f1)
    print(k,z.returncode,a,round(time.monotonic()-t,1),flush=True)
 with ThreadPoolExecutor(5) as pool:list(pool.map(test,['TTTT','AAAA','PTTT','QTTT','PPTT','QQTT','UAAA']))
