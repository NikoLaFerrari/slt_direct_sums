from compressbits import *
def gen(seed="rep4-044444-3568.out"):
 H=decode(Path(seed).read_text().splitlines()[-1])
 p=((1,1,0,0,0),0)
 for v,axis in outputs(H,p):
  T=circle(H,p,(v,axis[0]),axis,2)
  if not T:continue
  if any(t for a,t in sizes(T).values()):continue
  P=sorted(ports(T))
  if len(P)>8:continue
  if any(t for a,t in projtest(T,P).values()):continue
  yield v,axis,T,P
def checkall():
 cnt=0
 for v,axis,T,P in gen():
  cnt+=1;print(v,axis,len(T),len(P),flush=True)
  if tst(T,P,1,2):
   Path('smglue.json').write_text(json.dumps(sorted(T)));return
 print('count',cnt)
if __name__=="__main__":checkall()
