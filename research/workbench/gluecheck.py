from glue import *
def decode(line,extended=True):
 a,b,c=json.loads(line)
 words=list(product(range(4),repeat=3))
 Y={divmod(i,b):{w for j,w in enumerate(words) if x>>j&1}for i,x in enumerate(c)if x}
 H={s+y for s,t in Y.items() for y in t} if extended else local(Y)
 return H
def check(H):
 for w in H:
  for i in range(5 if min(w[:2]) else 2):assert any(w[:i]+w[i+1:]==z[:i]+z[i+1:] and w!=z for z in H)
def show(path,brief=False):
 H=decode(Path(path).read_text().splitlines()[-1],'-' in path)
 check(H)
 print(path,len(H),construct.active_counts(list(H)),sizes(H),[len(set(c))for c in zip(*H)])
 for I in range(5):
  U={w[:I]+w[I+1:] for w in H}
  C=construct.peel(U)
  if not C: continue
  print("core",I,len(C),list(map(lambda x:''.join(map(str,sorted(set(x)))),zip(*C))))
 if not brief:
  for s in sorted({w[:2]for w in H}):
   T={w[2:]for w in H if w[:2]==s}
   print(s,len(T),len(construct.peel(T)),*(''.join(map(str,w))for w in sorted(T)))
if __name__=="__main__":
 for p in sys.argv[1:]:show(p,len(sys.argv)>2)
