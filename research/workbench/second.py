"""Independent label test for a row-transitive class, using integer relations."""
import sys
import itertools as it
from collections import Counter

def read(line):
    steps=[]
    for field in line.split():
        i=int(field[0])
        p=tuple(map(int,field[1:]))
        n=len(p)
        assert sorted(p)==list(range(n))
        steps.extend([(i,p),(p[i],tuple(p.index(k) for k in range(n)))])
    assert {i for i,p in steps}==set(range(5))
    return steps

def distinguished(steps):
    return {(i,w,p[i]) for w,(r,p) in enumerate(steps)
            for i in range(len(p)) if i!=r}

def extend(steps,relation,U,i,R):
    """Assume the fourth input i cannot move. Add its forced images."""
    n=len(steps[0][1])
    moves={(x,w):y for x,w,y in relation}
    assert len(moves)==len(relation)
    offset=1+max(x for x,w,y in relation)
    start=(U-{i},i)
    states=[start]
    index={start:offset}
    edges=set(relation)
    for T,k in states:
        for w,(_,p) in enumerate(steps):
            image=frozenset(moves.get((x,w),-1) for x in T)
            if -1 in image:
                continue
            assert len(image)==3
            dest=(image,p[k])
            if dest not in index:
                index[dest]=offset+len(states)
                states.append(dest)
            edges.add((index[T,k],w,index[dest]))
    # Every state whose three labels and current fourth slot give an
    # allowed input set must carry its own distinguished fourth label.
    accept={index[T,k]:k for T,k in states if T|{k} in R and max(T)<n}
    assert offset in accept
    while accept:
        # Simultaneously substitute all the required equalities, by
        # decreasing node number, then insist each letter be a function.
        def rename(x):
            while x in accept:
                x=accept[x]
            return x
        edges={(rename(x),w,rename(y)) for x,w,y in edges}
        accept={}
        target={}
        for x,w,y in sorted(edges):
            first=target.setdefault((x,w),y)
            if first!=y:
                assert first<y
                accept[y]=first
    assert all((y,w^1,x) in edges for x,w,y in edges)
    return edges

def contradiction(steps,U,i,R,limit=2):
    E=distinguished(steps)
    for t in range(1,limit+1):
        E=extend(steps,E,U,i,R)
        if any((r,w,p[r]) in E for w,(r,p) in enumerate(steps)):
            return t
    return 0

def check(steps,limit=2):
    n=len(steps[0][1])
    R={frozenset(U) for U in it.combinations(range(n),4)}
    out=[]
    while R:
        new={U for U in R if all(contradiction(steps,U,i,R,limit) for i in U)}
        out.append(len(new))
        if new==R:
            return R,out
        R=new
    return set(),out

if __name__=="__main__":
    for name in sys.argv[1:]:
        data=Counter()
        for line in open(name):
            r,t=check(read(line))
            data[tuple(t)]+=1
            if not r:
                print("unresolved",line,flush=True)
        print(name,sum(data.values()),data,flush=True)

