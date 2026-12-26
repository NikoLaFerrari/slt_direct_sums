from allD_bounds import upper
from collections import Counter
H=upper()
def data(b,m):
 c=70+2*b
 n=17+b+H[b]
 cap=n-c-8*m
 # 24m <=4 n4
 if cap<6*m:return
 req2=(c-252+4*m+5)//6
 req3=(c-56+m+15)//16
 # 24m<=2n4+2s2+5/3 spectral
 L=(7*m+m*m//7)//2
 reqD=(72*m-6*cap-5*L+6*(c-252+4*m)+35)//36
 return max(req2,req3,reqD),c,n,cap,L,req2,req3,reqD
E=[(b,m,v) for b in range(113)for m in range(1,57)if(v:=data(b,m)) is not None]
pairs=[(b,m,x,y)for b,m,v in E for x,y,z in E if x<=b and y>=v[0] and m>=z[0]]
print('parameters',len(E),'max m',max(m for b,m,v in E),'pairs',len(pairs))
for b,m,x,y in pairs[:20]:print(b,m,x,y,data(b,m),data(x,y))
print('minimum deficit',min((v[0]-m,b,m)for b,m,v in E))
