from wrtest import *
def peels(g,P):
 P=list(P)
 while P:
  P=[g.core(x)for x in P if x]
  if not any(P):return True
  count=Counter(e for x in P for e in x)
  if min(count.values())>=2:return False
  P=[{e for e in x if count[e]>1}for x in P]
 return True
def enumerate_p(g,E,cap=1,plim=400):
 r=g.rank(E)
 if r<3:return []
 G=list(E)
 candidates=[]
 for i in range(2,len(E)+1):
  for X in combinations(G,i):
   S=set(X)
   if g.core(S,True)==S and (m:=g.rank(S))<=r-2:candidates.append((S,m))
 if len(candidates)>plim:return None
 P=[]
 def rec(Q,used,avail,k):
  cnt=Counter(j for x in Q for j in x)
  if len(cnt)==len(E) and min(cnt.values())>1:
   P.append(Q);return
  need=2-min((cnt[j]for j in E),default=0)
  if need>avail:return
  for i in range(k,len(candidates)):
   x,m=candidates[i]
   if m<=avail and peels(g,Q+[x]):
    rec(Q+[x],used|x,avail-m,i+1)
    if len(P)>=cap:return
 rec([],set(),r,0)
 return P
def inv(g,E):
 return tuple(sorted(sum(i in g.E[e] for e in E)for i in g.vertices if i!=0 and sum(i in g.E[e]for e in E)>2))+(sum(0 in g.E[e] for e in E),)
def testpal(path,cap=1):
 a,W=readfile(path)
 print(path,len(W),flush=True)
 tall=Counter()
 for i in a.ids:
  Y={j for j in a.ids if (i,j)in W}
  if not Y or a.rank(Y)>4:continue
  P=enumerate_p(a,Y,cap)
  if P==None:continue
  n=len(P)
  tall[n,inv(a,Y)]+=1
  if n:print(i,len(Y),a.rank(Y),inv(a,Y),n,P[0],flush=True)
 print(tall)
if __name__=="__main__":
 for p in sys.argv[1:]:testpal(p,100)
