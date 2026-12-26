from itertools import product,permutations
from collections import Counter
def d(v,u):return sum(u>>(j^v)&1 for j in(1,2))+ bool((u& (0x111<<(v%4)))&~(1<<v))
def vertices(u):return [v for v in range(12) if u>>v&1]
def level(u):return [(u>>(4*a))&15 for a in range(3)]
def bits(u):return (u|u>>4|u>>8)&15
def covered(u):
 a=level(u)
 return {('p',0,0)}*(bits(u)==15) if False else ({(0,0)} if bits(u)==15 else set())|{(i,(r,t)) for i in [3,5] for r in range(3) for t in range(r) if all(a[p]&i and a[p]&(15^i) for p in (r,t))}
def triple(u):return {(x,y) for x in range(3) for y in range(x) if (level(u)[x]&level(u)[y])==15}
def canon(u):
 return min(sum((x>>(j^f)&1)<<((j>>1|j<<1&3 if swap else j)+4*b)for b,x in enumerate(l) for j in range(4)) for l in permutations(level(u)) for f in range(4) for swap in range(2))
S=[u for u in range(1,4096) if min(d(v,u)for v in vertices(u))>=2]
print(len(S))
W=[u for u in S if bits(u)==15 and canon(u)==u]
print(len(W))
for u in W:
 T=[s for s in S if s&u==s]
 if any(any(all(p in covered(s)for s in T if s>>v&1)for p in covered(u))for v in vertices(u)if d(v,u)==2):continue
 if any(any(all(p in triple(s)for s in T if s>>v&1)for p in triple(u))for v in vertices(u)):continue
 print(u,level(u),len(T))
 from scipy.optimize import linprog
 from numpy import array
 def price(s):return [1<<(d(v,s)-2) if s>>v&1 else 0 for v in range(12)]
 def j(s):return len(covered(s))-sum(all(x&i and x&(15^i) for x in level(s))for i in [3,5])
 tt=max(0,level(u).count(15)-1)
 print(j(u),tt,'budget',3*j(u)-4*tt)
 res=linprog([-4]*12,[price(s)for s in T],[j(s)for s in T],bounds=[(0,4 if u>>i&1 else 0)for i in range(12)])
 print(-res.fun,(8*res.x).round(2))
