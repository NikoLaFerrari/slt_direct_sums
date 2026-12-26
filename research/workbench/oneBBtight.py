from oneBB import *
from math import ceil
# m,n are the two- and three-subsets forced in F by critical rows of G
def eligible(m,n,u,v,save=False):
 out=[]
 for c,p,y,b,t in reversed(data()):
    c4max=min(c,42-2*m+10*v,2*y-8*m,26*v)
    c5max=min(26*u,35+16*u-n)
    if c4max+c5max<c:continue
    if c+8*(m+n)+8*m>p+y:continue
    if c>182+6*u+10*v-2*m-4*n:continue
    if c>231+7*u+6*v-4*(m+n):continue
    if c>56+22*u+16*v-(m+n):continue
    c4=c4max;c5=c-c4
    if c5max<c5 or c5+(c4+1)//2>p-8*n-4*m:continue
    if c5+(c4+1)//2+4*n+m>161+6*u+5*v:continue
    b5=max((10*c5+12)//13,(20*c5+12)//13-70+2*n)
    n4h=max(0,(b5+1)//2)
    if c+16*m+8*n+n4h>p+y:continue
    if 24*n>4*(p+y-c-8*(m+n)+c4//2)-24*m:continue
    if not save:return True
    out.append((b,t,c5,c5max,c4,p,y,n4h,p+y-c-16*m-8*n-n4h))
 return out if save else False
if __name__=='__main__':
 for m in range(14):
    sol=[]
    for n in range(28-2*m):
        p=eligible(m,n,m,n,True)
        if p:sol.append((m,n,p[0]))
    if sol:print(len(sol),sol[0],sol[-1])
