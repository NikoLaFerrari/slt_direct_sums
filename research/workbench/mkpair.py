from pathlib import Path
src=Path('strongLP.py').read_text()
s=src.replace('def split(t,u,b,y=0,z=0,mode=0):','def split(t,u,b,y=0,z=0,mode=0,lp=None,side=0):').replace(' lp=LP();x,le,eq=lp.x,lp.le,lp.eq',""" if lp is None:lp=LP()
 def x(*a):return lp.x(side,*a)
 def le(a,b,*s):lp.le(a,b,side,*s)
 def eq(a,b,*s):lp.eq(a,b,side,*s)
 mmax=2 if t+u+b+p==6 else 0
""")
s=s.replace('if k+l+p<=5<=k+u+b+p','if k+l+p<=5<=k+u+b+p+mmax')
s=s.replace(" def ca(k,l,i):return x('c',k,l,i) if k+l+p+i<=5<=k+u+i+p else E()", """ def alphas(k,l,i):return [a for a in range(min(mmax,t-k)+1) if k+l+p+i+a<=5<=k+u+i+p+a]
 def cw(k,l,i,a):return x('c',k,l,i,a) if a in alphas(k,l,i) else E()
 def ca(k,l,i):return sum((cw(k,l,i,a) for a in alphas(k,l,i)),E())
 def dc(k,l):return sum((a*cw(k,l,i,a) for i in range(b+1) for a in alphas(k,l,i)),E())""")
s=s.replace("  le(UD(k,l),(t-k)*(N(k,l)-C(k,l)),'nocrit',k,l)","""  le(UD(k,l),(t-k)*(N(k,l)-C(k,l))+dc(k,l),'nocrit',k,l)
  le(dc(k,l),UD(k,l),'D crit',k,l)""")
s=s.replace('UTc=sum((5-k-l-p-i)*ca(k,l,i) for i in range(b+1))','UTc=sum((5-k-l-p-i)*ca(k,l,i) for i in range(b+1))-dc(k,l)')
s=s.replace(")),UD(k,l),'D low',k,l)",")),UD(k,l)-dc(k,l),'D low',k,l)")
s=s.replace(" for k,l in pairs:\n  for j in JS:", """ le(sum(UD(k,l)+LD(k,l) for k,l in pairs),2*gsums(lambda i,A,B,H,D,F:A),'global flags D')
 le(sum(UT(k,l)+LT(k,l) for k,l in pairs),2*gsums(lambda i,A,B,H,D,F:H),'global flags T')
 for k,l in pairs:
  for j in JS:""")
# Don't assume connected yet
s=s[:s.index('def run(s)')]
Path('duo.py').write_text(s)

