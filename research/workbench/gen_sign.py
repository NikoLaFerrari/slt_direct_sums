from pathlib import Path
import math
from fractions import Fraction
import sys,json
sys.path.insert(0,"project/search")
import sign_counts as sc
from cubeLP import LP,E

def prep(rows):
 lp=LP()
 for i,(tag,r) in enumerate(rows):
  y=E()
  for a,v in r.items():
   if a:y+=v*lp.x(*a)
   else:y+=v
  lp.le(y,0,tag,i)
 return lp

def exact(lp,y,eps=1e-8):
 ii=[i for i,v in enumerate(y) if v>1e-11]
 columns={};slack={}
 for k,i in enumerate(ii):
  for j,w in lp.rows[i].items():
   columns.setdefault(j,{})[k]=Fraction(w)
   slack[j]=slack.get(j,0)+w*y[i]
 selected=sorted((v for v in columns if v is not None and abs(slack[v])<=eps),key=lambda j:(len(columns[j]),abs(slack[j])))
 mat={}
 def put(row,b):
  a=dict(row)
  while a:
   k=min(a)
   if k not in mat:
    p=a.pop(k)
    mat[k]=({j:v/p for j,v in a.items()},Fraction(b)/p)
    return
   p=a.pop(k)
   d,B=mat[k]
   for j,v in d.items():
    c=a.get(j,0)-v*p
    if c:a[j]=c
    else:a.pop(j,None)
   b-=B*p
 put(columns[None],1)
 for j in selected:
  put(columns[j],0)
  if len(mat)==len(ii):break
 vec={}
 for k in range(len(ii)-1,-1,-1):
  if k not in mat:
   vec[k]=Fraction(float(y[ii[k]])).limit_denominator(10000000)
  else:
   a,b=mat[k]
   vec[k]=b-sum(v*vec[j] for j,v in a.items())
 mult=math.lcm(*(v.denominator for v in vec.values()))
 return [[i,int(mult*vec[k])] for k,i in enumerate(ii) if vec[k]]

def generate(shape,rows=None):
 if rows is None:rows=sc.system(shape)
 lp=prep(rows)
 res=lp.solve(dual=1)
 if res.status:print('Not found',shape,res.message,flush=True);return
 proof=exact(lp,res.x)
 print(shape,len(lp.V),sc.verify(shape,proof),flush=True)
 return proof
if __name__=="__main__":
 proofs={}
 for s in sc.SINGLE+sc.PAIRED:
  proofs[s]=generate(s)
 if all(proofs.values()):
  Path("project/search/sign_certificates.json").write_text(json.dumps(proofs,separators=(',',':'))+'\n')
