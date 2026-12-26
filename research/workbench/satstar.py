from satplane import *
def star(k,budget,tri,path):
 form=Formula()
 words=list(range(32))
 seen=[[form.var() for w in words] for x in range(k)]
 def at_least(v,xs,d):
    for p in combinations(xs,len(xs)-d+1):form.add(-v,*p)
 def either(ls):
    f=form.var()
    for x in ls:form.add(-x,f)
    form.add(-f,*ls)
    return f
 def shat(S,l):
    u=[]
    for group in combinations(range(5),l):
        j=sum(1<<d for d in group)
        flags=[either([S[v] for v in words if v&j==w]) for w in words if w&~j==0]
        x=form.var()
        form.add(x,*(-f for f in flags))
        for f in flags:form.add(f,-x)
        u.append(x)
    return u
 union=[either([s[w] for s in seen]) for w in words]
 for v in shat(union,4):form.add(-v)
 bound(form,shat(union,3),tri)
 ps=[]
 for i,s in enumerate(seen):
    form.add(*s)
    js=shat(s,2)
    form.add(*js)
    ps.append(js)
    for w in words:
        nb=[s[w^(1<<j)] for j in range(5)]
        at_least(s[w],nb,2)
        for t in combinations(nb,3):
            form.add(-s[w],*t,*(q[w] for q in seen if q is not s))
 for i,r in enumerate(ps):
    for j in range(i):
        for v,w in zip(r,ps[j]):form.add(-v,-w)
        for z,v in enumerate(r):form.add(-v,*ps[j][:z])
 bound(form,[v for r in ps for v in r],budget)
 # An arbitrary layer shatters the first pair and has both flips at 0.
 form.add(seen[0][0])
 # Can't assume first layer has pair 01 unless it shatters the incident pair.
 form.write(path)
 return seen
def one(arg):
    k,t=arg
    path=f'star-{k}-{t}'
    seen=star(k,10,t,path+'.cnf')
    z=run(path,150,False)
    if z==10:
        yes={int(x) for l in open(path+'.log') if l.startswith('v ') for x in l.split()[1:]}
        print('SAT',path,[[w for w,q in enumerate(s) if q in yes] for s in seen],flush=True)
if __name__=='__main__':
 with ThreadPoolExecutor(4) as pool:list(pool.map(one,[(k,t) for t in (0,10) for k in range(2,11)]))
