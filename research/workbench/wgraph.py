from random import choice, seed, randrange, shuffle, random
import math
seed(5625)
def trees(n):
    v=list(range(n)); shuffle(v)
    p=[0]
    for j in v:p.append(choice(p+[0]*3)+(1<<j))
    return tuple(sorted(p))
def score(p):
    z={0}
    for t in p:z={a|b for a in z for b in t}
    return len(z)
def search(n,r,steps=10000):
    a=tuple(trees(n) for _ in range(r));v=score(a);w=v
    best=a
    for i in range(steps):
        j=randrange(r)
        b=a[:j]+(trees(n),)+a[j+1:]
        s=score(b)
        if s>w:w=s;best=b
        if s==2**n:break
        if s>=v or random()<math.exp((s-v)/0.7): a=b;v=s
    print(n,r,w,best)
if __name__=='__main__':
    for i in range(5):search(6,3)
    for i in range(2):search(7,3)

