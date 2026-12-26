from v4pair import *
def canonical(A,B):
    a=sorted(set(A));b=sorted(set(B))
    return min(tuple(sorted(sum(1<<p[y] for x,y in zip(A,B)if x==u)for u in a))
               for p in permutations(range(len(b))))
def valid(A,B):
    for a,b in [(A,B),(B,A)]:
        if len(set(a))==3 and len(set(y for x,y in zip(a,b)if a.count(x)==1))>=2:return False
    return True
def types(q):
    par=[(t,masks(t))for t in partitions(q)]
    lst={}
    for (a,A),(b,B) in product(par,repeat=2):
        if len(B)>len(A)or any((u&v).bit_count()>1 for u in A for v in B)or not valid(a,b):continue
        key=canonical(a,b)
        if len(A)==len(B)and canonical(b,a)<key:continue
        lst[key]=len(A),len(B),len([i for i in a if a.count(i)==1]),len([i for i in b if b.count(i)==1]),sum(any((c|1<<p)==(1<<q)-1 for c in coverage(A,B,p))for p in range(q))
    return lst
if __name__=='__main__':
    for q in range(4,7):
        a=types(q)
        print(q,len(a))
        for k,r in sorted(a.items(),key=lambda x:x[1]): print(k,r)

