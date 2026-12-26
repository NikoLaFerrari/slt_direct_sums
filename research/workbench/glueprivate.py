from gluecycle import *
from maskfind import *
import sys
def axesB(i,j):
 for a,b in product([(0,1),(1,0)],[(2,3),(3,2)]):
  t=a+b+(4,)
  if t[i]==j:yield t
def candidates(H,p,m=3):
 w,i=p;U=set()
 for v in H:
  if not min(v[:2]):continue
  for j in [2,3]:
   for ax in axesB(i,j):
    k=(ax,v[:j]+v[j+1:])
    if k in U:continue
    U.add(k)
    yield (v,j),ax
def optim(H,p,mode=3):
 start=time.monotonic();L=[];counter=Counter()
 for q,ax in candidates(H,p,mode):
  T=attach(H,p,H,q,ax)
  if not T or any(t for a,t in sizes(T).values()):continue
  counter['pass']+=1
  for n in (2,3,4):
   F=circle(H,p,q,ax,n)
   if not F:continue
   if any(t for a,t in sizes(F).values()):continue
   counter['full']+=1
   P=sorted(ports(F,mode));d=tuple(t for a,t in projtest(F,P).values())
   L.append((sum(d),d,ax,q,n,len(F),len(P)))
   if not sum(d):
    print("SOLUTION",q,ax,n,len(F),len(P),flush=True)
    Path('v3private.json').write_text(json.dumps(sorted(F)))
    return F
 print('end',counter,sorted(L)[:6],round(time.monotonic()-start,2),flush=True)
def main():
 for f in sys.argv[1:]:
  H=decode(Path(f).read_text().splitlines()[-1]);print(f,flush=True)
  W=optim(H,((2,1,0,0,2),2))
  if W:break
if __name__=="__main__":main()
