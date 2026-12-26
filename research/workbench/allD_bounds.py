from math import comb,floor
C3=448
def g(b):return int(C3*(b/112)**1.5+1e-8)
def tri(m,k=3):
    if not m:return 0
    v=k
    while comb(v+1,k)<=m:v+=1
    return comb(v,k+1)+tri(m-comb(v,k),k-1)
def l4(m):return max(6*m,8*m-8*tri(m)//3)
def excess(b,m):return g(b)-53-b-8*m-l4(m)
def need(b,m):
 c=70+2*b
 return max((c-252+4*m+5)//6,(c-56+m+15)//16)
if __name__=='__main__':
 E=[(b,m,need(b,m)) for b in range(113) for m in range(1,57) if excess(b,m)>=0 and need(b,m)<=20]
 pairs=[(b,m,x,y) for b,m,z in E for x,y,w in E if x<=b and y>=z and w<=m]
 print(len(E),len(pairs))
 for b in sorted({p[0] for p in pairs}):
    arr=[p for p in pairs if p[0]==b];ints=lambda k:(min(t[k] for t in arr),max(t[k]for t in arr))
    print(b,len(arr),ints(1),ints(2),ints(3),'slack',max(excess(b,m)+excess(x,y) for _,m,x,y in arr))
def shadow(m,k=5):
    if not m:return 0
    v=k
    while comb(v+1,k)<=m:v+=1
    return comb(v,k-1)+shadow(m-comb(v,k),k-1)
def s2(b,m,y):return 252-70-2*b-4*m+6*y
def cap4(b,m):return g(b)-53-b-8*m
def l4new(m,s):
 return max(l4(m),5*shadow(m)-m-4*s,(24*m-5*tri(m)-s+2)//3)
if __name__=='__main__':
 pairs=[(b,m,x,y) for b,m,x,y in pairs if cap4(b,m)>=l4new(m,s2(b,m,y)) and cap4(x,y)>=l4new(y,s2(x,y,m))]
 print('tighter',len(pairs))
 for b,m,x,y in pairs[:24]:
    print((b,m,x,y),'slack',s2(b,m,y),s2(x,y,m),'N4',cap4(b,m),cap4(x,y),'required',l4new(m,s2(b,m,y)),l4new(y,s2(x,y,m)))
def multipart(n,k,r):
 sizes=[n//k+(i<n%k)for i in range(k)]
 a=[1,0,0,0]
 for v in sizes:
    for j in range(3,0,-1):a[j]+=a[j-1]*v
 return a[r]
def h(b):
 v=max(t for t in range(17)if multipart(t,8,2)<=b)
 return multipart(v,8,3)+multipart(b-multipart(v,8,2),7,2)
if __name__=='__main__':
 for b in [97,98,101,102,103]:
    m=14 if b<=98 else 15
    s=s2(b,m,m)
    print(b,'g',g(b),'h',h(b),'n4',h(b)-53-b-8*m,'ell',l4new(m,s),5*shadow(m)-m-3*s,'s',s,'tri',tri(m),'shadow',shadow(m))
def upper():
    H=[0]
    for b in range(1,113):
        n=min(i for i in range(2,17)if multipart(i,8,2)>=b)
        H.append(max(H[b-d]+multipart(d,7,2) for d in range(1,2*b//n+1)))
    return H
if __name__=='__main__':
    H=upper()
    print('DP',[H[b] for b in [97,98,101,102,103,112]], [(b,H[b]-h(b)) for b in range(113) if H[b]!=h(b)][:12])
