from quicksolver import *
import ast
def read(p):
 return set(ast.literal_eval('['+next(l for l in open(p)if 'found' in l).split('[',1)[1]))
def cross(T,U):
 L={(0,b,c+1,d) for c,b,d in T}
 R={(1,b+2 if b else 0,c+3 if c else 0,d)for b,c,d in U}
 return L|R|{(i,0,0,d) for i in [0,1]for d in [0,1]}
def report(H):
 print("H",len(H),construct.active_counts(list(H)),construct.dimension(H))
 print([(J,len(construct.peel({project(w,J)for w in H})))for k in (2,3)for J in combinations(range(4),k)])
def extra(T,U):
 V={(i,b+i*3 if b else 0,c+i*2 if c else 0,d)for i,Q in enumerate((T,U))for b,c,d in Q}
 return V
def main():
 T=read("oneline.log");U=read("twotip.log")
 H=cross(T,U);report(H)
 return H
if __name__=="__main__":main()

