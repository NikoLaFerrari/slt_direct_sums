from gadget3 import *
import sys
sys.path.insert(0,"project/search")
import construct
def lift(n,P):
 return {(t,(t+x)%n,(t+y)%n)for t in range(n)for x,y,z in P}
def tri(r):
 return tuple(r[:i]+r[i+1:]for i in range(3))
def rank(P):
 A={}
 for r in P:
  w={i for i in enumerate(r)}
  while w:
   z=min(w)
   if z in A:w^=A[z]
   else:A[z]=w;break
 return len(A)
def main(n=6):
 P=dict(cases())[n];R=lift(n,P);C=lift(n,P[2:]);F=lift(n,P[:2])
 G=graph(list(map(tri,R)));D=flat(list(map(tri,R)))
 V=set(map(tri,C));G={w:G[w]for w in V}
 print(n,len(R),len(R)-rank(list(map(tri,R))),connex(V,G))
 parts=[]
 while V:
  Q=[V.pop()]
  for a in Q:
   S=G[a]&V;V-=S;Q+=S
  parts.append(len(Q))
 print(parts)
 print("ports",len(ports(list(map(tri,C|F)))))
if __name__=="__main__":
 for n,P in cases():main(n)
