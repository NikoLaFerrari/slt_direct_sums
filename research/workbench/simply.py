from meld import *
def build(f,n,case=0):
 def constrain(form,rows,union,shattered):
    L=list(product(range(3),repeat=3))
    def comp(move):lex_max(form,((rows[h,w],rows[move(h),w]) for w in range(32) for h in L),80)
    for j in range(3):
        for lab in range(3):
            ts=[shattered((j,),(lab,),p) for p in GROUPS[3]]
            bound(form,[-x for x in ts],8 if j<n and lab==0 else 7)
            bound(form,ts,2 if j<n and lab==0 else 5 if j<n else 4)
        if j<n:
            ms=[TWO] if not j else reps(TWO,TWO) if j==1 else compat(TWO,TWO)
            vv=selector(form,[union((j,),(0,))],[(m,) for m in ms])
            for pair in GROUPS[2]:
                gammas=[]
                for b in range(3):
                    g=[shattered((0,1,2),h,pair) for h in L if h[j]==b]
                    gamma=form.var()
                    if b==0: bound(form,[-x for x in g]+[gamma]*4,9)
                    else: bound(form,g+[gamma]*7,9)
                    gammas.append(gamma)
                for z,sel in zip(ms,vv):
                    center=next(i for i in range(5) if all((w^(1<<i)) in bits(z) for w in bits(z)))
                    if center in pair:
                        for gamma in gammas:form.add(-sel,gamma)
        for i in range(1 if j<n else 0,2):
            comp(lambda h:h[:j]+(2*i+1-h[j] if i<=h[j]<=i+1 else h[j],)+h[j+1:])
    if n==1:comp(lambda h:(h[0],h[2],h[1]))
    if case&1:
        for j in range(1,n):
            for p in GROUPS[2]:
                for b in range(3):
                    g=[shattered((0,1,2),h,p) for h in L if h[j]==b]
                    bound(form,g,5)
    if case&2:
        for j in range(n,3):
            ts=[shattered((j,),(0,),p) for p in GROUPS[3]]
            bound(form,ts,3)
 return encode(3,TWO,f,'AA',False,False,2,False,extra=constrain)
def job(z):
    n,c,sec=z;file=f'simp-{n}-{c}.cnf';a,b=build(file,n,c)
    t=time.monotonic();pr=subprocess.run([solver,'-t',str(sec),file],capture_output=True,text=True)
    return n,c,pr.returncode,round(time.monotonic()-t,2),a,b
if __name__=='__main__':
 with get_context('fork').Pool(3) as pool:
    for x in pool.imap_unordered(job,[(n,0,350) for n in (1,2,3)]):print(*x,flush=True)
