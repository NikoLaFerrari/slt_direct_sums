from parmap import addmap
from pdreach import *
from pdnone import update,noabc
def run(mode="a",cap=48):
    active={((1,)*q,(tuple(range(q)),),(tuple(1<<i for i in range(q)),)):q for q in range(3,6)}
    for n in range(1,8):
        old=active;active={}
        stat=Counter();tm=perf_counter()
        for (s,l,I),q in old.items():
            room=((cap<<n)-16*sum(s)+7)//8
            if n<4:
                masks=masks_for(len(s),l)[0]
                pos=[(sum(1<<j for j,v in enumerate(s) if v<room),masks)]
            else:
                h=sum(1<<j for j,v in enumerate(s) if v<room)
                pos=[(h,masks_for(len(s),l)[0])] if inc_for(len(s),l,h) else []
            if not pos:continue
            stat['active']+=1
            for b in range(3,q+1):
                for labs in layers(s,l,room,pos,b):
                    if sum(s[i] for z in labs for i in bits(z))>=2*sum(s)+room:continue
                    stat['ext']+=1
                    if not noabc(I,labs):continue
                    stat['pair']+=1
                    r,t,j=addmap(s,l,labs)
                    if freepar(r,t):
                        stat["terminal nontrivial",not easy(r,t)]+=1
                        stat["term",max(len(abc) for abc in update(I,j,labs)),sum(r)]+=1
                        stat['bad',sum(r)]+=1;continue
                        return
                    if n==1 and t==(tuple(range(len(r))),) and len(r)==4:continue
                    if easy(r,t):continue
                    stat['easy']+=1
                    pass
                    stat['eq']+=1
                    if False:
                        r,t=canonical(r,t)
                        info=()
                    else:info=update(I,j,labs)
                    k=(r,t,info)
                    active[k]=max(b,active.get(k,0))
        print(n,len(old),dict(stat),len(active),round(perf_counter()-tm,2),flush=True)
        if not active:break
if __name__=='__main__':run(*sys.argv[1:])
