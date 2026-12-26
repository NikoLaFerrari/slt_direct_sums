import sys
sys.path.insert(0,"project/search")
import transition_diagrams as t
from copy import deepcopy
import random,json
def trim(d, k, degree):
    m0=len(d.edges)
    def good(g):
        return min(map(len,g.degrees()))>=degree and not any(g.peel(h,k)[0] for h in range(g.s))
    def make(E):
        return t.Diagram(d.n,d.d,d.s,E)
    E=deepcopy(d.edges)
    for e in sorted(E,key=lambda e:(e[0]!=e[1],random.random())):
        E.remove(e)
        if not good(make(E)):E.append(e)
    print("edges from",m0,"to",len(E),"deletions",make(E).peel(0,k)[1],flush=True)
    alls=[(m,i)for v,w,p,ms in E for b in ms for m in b for i,y in enumerate(m)if y>=0 and not(i==y==0)]
    random.shuffle(alls)
    while True:
        was=len(alls)
        fails=[]
        for m,i in alls:
            val=m[i]; m[i]=-1
            g=make(E)
            if not good(g):
                m[i]=val
                fails.append((m,i))
        print("nontrivial maps",was,'->',len(fails),flush=True)
        if was==len(fails):break
        alls=fails
        random.shuffle(alls)
    for v,w,p,ms in E:
        for b in ms:
            for m in b:
                while m and m[-1]==-1:m.pop()
    return make(E)
if __name__=="__main__":
    random.seed(41)
    g=trim(t.switch_example(False),3,3)
    print(g.edges)
    print(g.peel(0,3)[1])
    print(g.direct(0,3)[1])
    print(g.peel(0,2)[0])
    json.dump(g.export(),open("trimg.json","w"))

