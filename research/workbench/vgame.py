from vroots import *
class Game:
 def __init__(self,n,r):
  J=(r,2,3,4);T,m,A,P,sig=next(gen(n,J,False))
  self.T=T;self.P=P;self.sig=sig
  cols,T,ids,adj,num=m.test[0]
  self.ids=ids;self.adj=adj;self.all=(1<<len(T))-1
  self.win=[[]for p in P];self.M={};self.rev=list(T)
  for o,p in enumerate(P):
   for g in settings(T,p,{0}):
    f=m.aut(g)
    if f in self.M:continue
    self.M[f]=g
  self.M={f:g for f,g in self.M.items()if not self.core(f)}
  self.need=[sig([p])for p in P]
  for j,b in enumerate(self.need):
   self.win[j]=[f for f in self.M if b&f]
  self.code=sig(P)
  self.code2=0
  for a in self.win:
   if not a:continue
   b=a[0]
   for f in a:b&=f
   self.code2|=b
  print('moves',n,r,len(self.M),[len(a)for a in self.win],self.code.bit_count(),self.code2.bit_count(),flush=True)
 def core(self,F,K=None):
  if K is None:K=self.all
  while K:
   old=Q=K
   while Q:
    b=Q&-Q;c=b.bit_length()-1;Q-=b
    for a,v in self.adj[c]:
     if not a&K and not v&F:
      K^=b;break
   if old==K:break
  return K
 def shift(self,K):
  f=0
  while K:
   b=K&-K;f|=15<<(4*(b.bit_length()-1));K-=b
  return f
 def pull(self,ALL=None):
  if ALL is None:ALL=self.win
  K=self.all
  while K:
   M=self.shift(K)&self.code2
   ans=self.core(M)
   unions=[]
   for jj,a in enumerate(ALL):
    common=self.all
    for f in a:
     common&=self.core(M|f)
     if not common:break
    ans|=common;unions.append(common.bit_count())
   print('shrink',K.bit_count(),ans.bit_count(),unions,flush=True)
   if K==ans:return K
   K=ans
  return K
if __name__=="__main__":
 for r in [1,0]:
  g=Game(164,r);g.pull()
