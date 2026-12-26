from duo import *
from gen_sign import exact
def implied(lp,q,mode='s'):
 t,u,b,y,z=q['t'],q['u'],q['b'],q['y'],q['z']
 C,N,UD,UT,LD,LT,ID,IT=[q[v] for v in ['C','N','UD','UT','LD','LT','ID','IT']]
 x,eq,le=q['x'],q['eq'],q['le']
 cw=q['cw'];n=t+u+b+y+z
 for k,l in q['pairs']:
  if 's' in mode:
   le(l*C(k,l),UT(k,l-1)+LT(k,l),'sign needs star',k,l)
  if 'a' in mode and n==6:
   le(sum(cw(k,l,i,2) for i in range(b+1)),0,'two active D',k,l)
  if 'q' in mode and n==6 and 'a' in mode:
   # moving from 3 stars to two, a bad neighbor must have one inactive,
   # if it is a bit no full degree row is guaranteed.
   h=t+u-k-l
   if h==3 and b==0:
    le(N(k,l)-C(k,l),sum((LD(k+1,l)+(k+1)*(N(k+1,l)-C(k+1,l))) for _ in range(k<t))+sum((LT(k,l+1)+(l+1)*(N(k,l+1)-C(k,l+1))) for _ in range(l<u)),'triangle',k,l)
  if 'r' in mode and n==6 and 'a' in mode:
   # critical row with 2 D stars must have active lift to support t-1,
   # counts <=U automatically
   pass
 if 'g' in mode:
  for i,s in enumerate([b,t,t,u,u,2*y+3*z]):
   if s:
    idx=tuple(int(j==i) for j in range(6))
    eq(q['gs'][idx],s,'independent',i)
 return locals()
def profiles0():
 import json
 sys.path.insert(0,'project/search')
 import normalize_profiles as p
 rows=json.load(open('project/search/reduced849.json'));ids=[[p.TABLES.index((tuple(a),tuple(b))) for a,b in l] for l in rows]
 def s(a,side):
  shape=p.shape(a,side)
  return (a.count(9),shape.count('T')-a.count(9),shape.count('B'),shape.count('P'),shape.count('Q'))
 return [(s(a,0),s(a,1),tuple(a)) for a in ids]
def one(s,mode='s',show=False):
 lp,q=split(*s)
 alpha=implied(lp,q,mode)
 r=lp.solve()
 if r.status==2:
  if show:
   d=lp.solve(dual=1);cert=exact(lp,d.x);print(s,len(cert),Counter(lp.names[i][1] for i,w in cert))
  return -1
 return 1
if __name__=='__main__':
 ps=profiles0()
 keys=sorted({s for pair in ps for s in pair[:2]},reverse=True)
 mode=sys.argv[1]
 ans={}
 for s in keys:
  if len(sys.argv)>2 and sum(s)!=int(sys.argv[2]):continue
  if not s[1] and sum(s)>6 and 'g' not in mode:continue
  ans[s]=one(s,mode)
  print(*s,ans[s],flush=True)
 clean=[p for p in ps if any(ans.get(s,0)<0 for s in p[:2])]
 print('excluded',len(clean),Counter(x.count(0)+x.count(1) for a,b,x in clean),flush=True)

