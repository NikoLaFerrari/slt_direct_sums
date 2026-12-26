from bit4 import *
from collections import defaultdict
def values(path):
 kind,ms=path.stem.split('-')
 mask=int(ms);words=[w for w in range(16) if mask>>w&1]
 K=tuple((4 if c=='Q' else 3) for c in kind)
 H=list(product(*(range(k) for k in K)))
 sel={int(v) for line in open(path) if line.startswith('v ') for v in line.split()[1:]}
 if not sel:return
 v={h:{w for i,w in enumerate(words) if len(H)*i+j+1 in sel} for j,h in enumerate(H)}
 return v
def sh(U,J):return len({w&J for w in U})==1<<J.bit_count()
def cost(v):
 sup=[h for h,a in v.items() if a];U=set().union(*v.values())
 bits=[1,2,4,8];pairs=[j for j in range(16) if j.bit_count()==2];triples=[15-i for i in bits]
 def count(V,sets):return sum(sh(V,j) for j in sets)
 n=sum(map(len,v.values())); sa=sum(count(V,bits) for V in v.values()); p=sum(count(V,pairs) for V in v.values())
 W=[];t=[];j0=[]
 for i in range(3):
  groups=defaultdict(set);rows=defaultdict(list)
  for h,vs in v.items():
   if vs:
    groups[h[i]].update(vs)
    rows[h[:i]+h[i+1:]].append(vs)
  def dt(a,js):return sum(max(0,sum(sh(V,j) for V in a)-1) for j in js)
  t.append(dt(groups.values(),pairs))
  j0.append(count(U,pairs)+dt(groups.values(),bits))
  W.append(sum(count(set().union(*a),pairs)+dt(a,bits) for a in rows.values()))
 tau=count(U,triples)
 total=sum(W)-3*sum(j0)+4*sum(t)/3+9*tau
 print('n',n,'sup',len(sup),'vars',sa,'pairs',p,'W',W,'J',j0,'t',t,'tau',tau,'Z',round(total,1),'D',Counter(map(len,v.values())))
if __name__=="__main__":
 for p in Path("b4").glob("*.out"):
  v=values(p)
  if v:print(p.stem,end=' ');cost(v)
