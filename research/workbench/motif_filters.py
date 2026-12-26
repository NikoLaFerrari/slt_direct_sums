from ternary_motif import *
def bits(mask):
 while mask:
  v=mask&-mask;yield v.bit_length()-1;mask^=v

def candidates():
    vs=sorted(allcubes(),key=int.bit_count)
    z=spaces()
    cycle={m:sum(1<<j for j,u in enumerate(z) if m&u==u) for m in vs}
    rank=lambda s:s.bit_count().bit_length()
    small=defaultdict(list)
    for m in vs:
        s=cycle[m]
        for j in bits(index(m)):
            tiny=small[j]
            if not any((c&s)==c for u,c in tiny if (u&m)==u):
                tiny.append((m,s))
    print("minimal incidence masks",list(map(len,small.values())),flush=True)
    stats=Counter()
    for m in vs:
        cap=rank(cycle[m])
        if cap<2 or cap>6:continue
        for j in bits(index(m)):
            found=False
            avail=[]
            for u,c in small[j]:
                if u&m!=u:continue
                if any(c&r==0 for r in avail):found=True;break
                avail.append(c)
            if not found:break
        else:
            stats[cap]+=1;yield (m,cycle[m],cap,index(m))
    print(stats)
if __name__=='__main__':
    cs=list(candidates())
    print(len(cs))
    print(Counter((a[2],b[2]) for a in cs for b in cs if a[2]+b[2]<=8 and not (a[1]&b[1]) and a[3]==b[3]))
