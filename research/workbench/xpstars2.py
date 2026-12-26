from xpstar import *
def total(p):return sum(mincost(x) for x in profile(p))
def can(p,q,budget):
 c=total(p);d=total(q)
 if max(c,d)>budget or len(set(zip(p,q)))<5:return False
 nr=len(set(p));nc=len(set(q));
 # Extra vertices on the other side cost at least two.
 for grp in profile(p):
    if mincost(grp)>0 and grp.bit_count()>=nc+(budget-d)//2:return False
 for grp in profile(q):
    if mincost(grp)>0 and grp.bit_count()>=nr+(budget-c)//2:return False
 return True
if __name__=='__main__':
 for cost0 in range(10,21):
    good=[(p,q,total(p),total(q)) for p in sorted(set(map(canon,part(5)))) for q in part(5) if can(p,q,cost0)]
    print(cost0,len(good),Counter(tuple(sorted((a,b))) for p,q,a,b in good))
    if cost0==12:print(*good[:6],sep='\n')
