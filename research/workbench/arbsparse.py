from arbitrarylift import *
def sparse(self):
 self.p=Popen(["./sparseq"],stdin=PIPE,stdout=PIPE,text=True,bufsize=65536)
 self.n=0;self.m=0;self.done=False;self.start=time.monotonic()
Sat.__init__=sparse
if __name__=="__main__":
 random.seed(737)
 for e in sys.argv[1:]:
  k=int(e);H=example(k);P=sorted(ports(H,3))
  mid=[j for j,(w,d)in enumerate(P)if d==2 and w==(2,1,0,0,2)]
  alt=[j for j,(w,d)in enumerate(P)if w!=(2,1,0,0,2) and d in (2,3)]
  for indices in [mid,alt,mid+alt,()]:
   for extra in [2,0]:
    trial(k,indices,extra,limit=800)

