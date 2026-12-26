from matchLP import *
ps17=[(s,r,ids) for s,r,ids in profiles0() if s[1]+r[1]==0]
def stronger(lp,q,mode):
 implied(lp,q,mode)
 matchbasis(lp,q,mode)
 return locals()
def build(s,r,mode,func=None):
 lp,q=split(*s)
 _,v=split(*r,lp=lp,side=1)
 for o,m in [(q,v),(v,q)]:
  stronger(lp,o,mode)
  if 'p' in mode:addtouch(lp,o,m)
  if func:func(lp,o,m,mode)
 return lp,q,v
def go(mode,func=None):
 pr=[]
 for number,(s,r,ids) in enumerate(ps17,1):
  lp,q,v=build(s,r,mode,func)
  z=lp.solve()
  print(number,''.join(map(str,s)),''.join(map(str,r)),z.status,flush=True)
  if z.status==0:pr.append(number)
 print('survive',len(pr),pr,flush=True)
if __name__=='__main__':
 for m in sys.argv[1:]:print(m,flush=True);go(m)
