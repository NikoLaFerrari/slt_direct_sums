from ex7force import *
def forc5(r,s,mode):
 x,le,eq,ip,N,C,p,W,A,U,m,J,UA,UU,up,M,H=[r[k] for k in ('x','le','eq','ip','N','C','p','W','A','U','m','J','UA','UU','up','M','H')]
 t=7
 def z(j):return x('z5',j)
 eq(sum(z(j) for j in range(6)),M(5),'marked5')
 forces=sum(j*z(j) for j in range(6))
 le(8*forces,s['U'](2),'lift5 W')
 le(4*forces,s['UU'](2),'lift5 U')
 le(C(5),sum(u*z(j) for j,u in enumerate([16,16,17,19,22,26])),'c5force')
 # each forced direction uses 4 additional rows beyond any full X triple. aggregate ≤3 uses per T
 le(4*forces,3*(s['N'](3)-8*M(4)),'lift5 n')
 le(4*forces,3*(s['D'](3)+4*(s['m'](3)-M(4))),'lift5 ex')
 le(forces,3*s['m'](3),'lift5supp')
 # each ≥3 support carrying some lifts
 # use count of adjacent supports on smaller side
 le(8*M(5),s['N'](2),'L5 N2')
 # No distinct noncritical if projected neighbors not all present
 # For every unforced axis with ≤3 allowed unfilled, X-label intersection projections have at most 11 pairs.
 for j in range(6):
    le(z(j),M(5),'z5m',j)
 if 'o'in mode:
    # Each nonforced direction guarantees pair flips on all C. If all 0 forced, at least
    # noncritical required. Binary n VC≤3 with C active all directions => C ≤ max=16.
    # full cube downset bound 2I ≤ (110/26)n.
    le(5*C(5),2*ip(5)+26*forces,'nonforce5')
 return locals()
def full5(*args):
 lp,r,s=full4(*args)
 r['f5']=forc5(r,s,args[4]);s['f5']=forc5(s,r,args[4])
 return lp,r,s
if __name__=='__main__':
 for mode in sys.argv[1:]:run3(mode,full5)
