from vcompare import *
def vary(T):
 P=sorted(ports(T,6));count=Counter()
 for i in [0,1]:
  J=(i,2,3,4);W={project(w,J)for w in T};F={(project(w,J),k-1)for w,k in P if w[i]!=0};low={((0,)+w[1:],k)for w,k in F}
  def om(w,k):return w[:k]+w[k+1:]
  tagall=lambda L:{(v,k)for w,k in L for v in W if om(v,k)==om(w,k)}
  for L in [F|low,tagall(F)|low,F|tagall(low),tagall(F|low)]:
   K,h=peelcase(T,J,lambda J,w,i:(w,i)in L);print(i,len(W),len(F),len(L),len(K),h[:10],flush=True)
   if K:
    probs=Counter()
    for w,k in F:
     for lowchoice in [0,1]:
      a=w if not lowchoice else (0,)+w[1:]
      if a not in W:continue
      ts=[v for v in K if om(a,k)==om(v,k)]
      probs[lowchoice,len(ts),a in K]+=1
    print(probs)
 print(Counter((int(w[0]!=0),int(w[1]!=0),k)for w,k in P))
if __name__=="__main__":
 for H,T in both():vary(T)
