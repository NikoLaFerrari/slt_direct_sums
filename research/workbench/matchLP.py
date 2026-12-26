from cubeplus import *
def matchbasis(lp,q,mode):
 if 'h'in mode or 'f' in mode:forcestar(lp,q,mode)
 t,u,b,y,z=q['t'],q['u'],q['b'],q['y'],q['z']
 C,N,UD,UT,LD,LT,ID,IT=[q[v] for v in ['C','N','UD','UT','LD','LT','ID','IT']]
 x,eq,le=q['x'],q['eq'],q['le']
 cw=q['cw'];n=t+u+b+y+z
 ca=q['ca'];na=q['na'];p=y+z
 # flow group
 from collections import defaultdict
 if 'm'in mode:
  end=defaultdict(list);start=defaultdict(list)
  for j in q['JS']:
   for k,l in q['pairs']:
    for d,e,f,v in q['terms'][k,l,j]:
     key=(k,l,j,d,e,f)
     for (i,A,B,D,E0,F),w in q['gs'].items():
      if i!=j or A+B>k or D+E0>l:continue
      # choose same graded tie order based on degree and d,e
      if (d+e+f,d,e)>(B+E0+F,B,E0):continue
      r=x('r',*key,A,B,D,E0,F)
      start[i,A,B,D,E0,F].append(r);end[key].append(r)
     eq(v,sum(end[key]),'receive',*key)
  for key,w in q['gs'].items():
   eq(w,sum(start[key]),'send',*key)
 elif 'w' in mode:
  for j in q['JS']:
   for r in range(3-j):
    for typ in range(3):
     def allow(k,l):return [k+l<=r,k<=r,l<=r][typ]
     a=sum((v for k,l in q['pairs'] if allow(k,l) for d,e,f,v in q['terms'][k,l,j]),E())
     d=sum((v for (i,A,B,D,K,F),v in q['gs'].items() if i==j and allow(A+B,D+K)),E())
     le(a,d,'support',j,r,typ)
 return locals()
if __name__=='__main__':main(sys.argv[1],matchbasis)
