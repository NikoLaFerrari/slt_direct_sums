from v4gp import *
def safe(a):
    req=chainreq(a)
    if req==None:return False
    b=transpose(a)
    for s,(u,v)in enumerate(((a,b),(b,a))):
        q=len(u);pairs=[]
        for r in req:
            if r[s].bit_count()>q-2:return False
            if q==4 and r[s].bit_count()==2:
                if any(r[s]!=y and r[s]&y for y in pairs):return False
                pairs.append(r[s])
        if q==4 and any(not u[i]&u[j] for i,j in combinations(range(q),2)):return False
    return True
if __name__=='__main__':
    out={}
    c=Counter()
    for m in range(4,8):
        for n in range(m,8):
            for a in graphs(m,n):
                if safe(a):
                    l=sum(t.bit_count()for t in a);print(m,n,l,*a)
                    c[l]+=1
    import sys
    print(c,file=sys.stderr)

