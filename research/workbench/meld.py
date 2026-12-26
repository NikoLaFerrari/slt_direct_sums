from aalast import *
from five_bit_search import encode,shattered_pairs
from aa_phi import phi
from pathlib import Path
from functools import lru_cache,partial
from itertools import combinations_with_replacement
TWO=996159
V=(TWO,16383,1013631)
@lru_cache(None)
def compat(m,x):return [z for z in orbit(m) if isvalid(x|z)]
@lru_cache(None)
def reps(m,x):return groups(x,compat(m,x))

def restrict_three(form,rows,union,shattered,cases,first,n,rules=0):
 L=list(product(range(3),repeat=3))
 def comp(move):lex_max(form,((rows[h,w],rows[move(h),w]) for w in range(32) for h in L),80)
 x,y,z=cases
 candidates=([x],reps(y,x)[first::n],compat(z,x))
 all_v=[]
 for j,ms in enumerate(candidates):
    v=selector(form,[union((j,),(0,))],[(z,) for z in ms]);all_v.append(v)
    for lab in (1,2):
        ts=[shattered((j,),(lab,),p) for p in GROUPS[3]]
        bound(form,[-x for x in ts],7)
        bound(form,ts, 5 if cases[j]==TWO else 4)
    if cases[j]==TWO:
        for pair in GROUPS[2]:
            gammas=[]
            for b in range(3):
                g=[shattered((0,1,2),h,pair) for h in L if h[j]==b]
                gamma=form.var()
                if b==0: bound(form,[-x for x in g]+[gamma]*4,9)
                else: bound(form,g+[gamma]*7,9)
                gammas.append(gamma)
            for z0,sel in zip(ms,v):
                center=next(i for i in range(5) if all((w^(1<<i)) in bits(z0) for w in bits(z0)))
                if center in pair:
                    for gamma in gammas:form.add(-sel,gamma)
    elif rules&1:
        sig=[]
        for p in GROUPS[2]:
            g=[shattered((0,1,2),h,p) for h in L if h[j]==0]
            for t in (3,4):
                v0=form.var();sig.append(v0);bound(form,g+[-v0]*(10-t),9)
        bound(form,sig,10)
    comp(lambda h:h[:j]+((3-h[j]) if h[j] else 0,)+h[j+1:])
 if rules&2:
    for u,p in zip(candidates[1],all_v[1]):
        for z,w in zip(candidates[2],all_v[2]):
            if not isvalid(x|u|z):form.add(-p,-w)
 if rules&4:
    for j in range(3):
        for t in GROUPS[2]:
            G=[[shattered((0,1,2),h,t) for h in L if h[j]==a] for a in range(3)]
            for r,s in combinations(G,2):bound(form,r+s,6)
def create(cases,first,n,rules,path):
    return encode(3,cases[0],path,'AA',False,False,2,False,extra=partial(restrict_three,cases=cases,first=first,n=n,rules=rules))
def trial(z):
 k,s,i,n,sec,rules=z
 path=f'meld-{rules}-{k}-{i}.cnf'
 t=time.monotonic()
 a,b=create(s,i,n,rules,path)
 gen=round(time.monotonic()-t,2)
 t=time.monotonic()
 r=subprocess.run([solver,'-t',str(sec),path],capture_output=True,text=True)
 if r.returncode==10:Path(path+'.model').write_text(r.stdout)
 return k,''.join(str(V.index(x)) for x in s),i,r.returncode,round(time.monotonic()-t,2),gen,a,b
if __name__=='__main__':
 args=[]
 n=int(sys.argv[2]);sec=int(sys.argv[3]);rules=int(sys.argv[4])
 for k,x in enumerate(combinations_with_replacement(V,3)):
    if sys.argv[5:] and k not in map(int,sys.argv[5:]):continue
    for i in range(n):args.append((k,x,i,n,sec,rules))
 with get_context('fork').Pool(int(sys.argv[1])) as pool:
    for z in pool.imap_unordered(trial,args):print(*z,flush=True)
