from itertools import combinations,combinations_with_replacement
def minima():
 pair=list(combinations(range(5),2))
 A=[[20]*7 for _ in range(6)]
 for q in range(6):
    for h in combinations_with_replacement(range(3),5-q):
        v=h+(2,)*q
        for g in range(1<<10):
            e=1+sum(v)+g.bit_count()
            if e-q>11:continue
            edges={pair[i]for i in range(10)if g>>i&1}
            hits={x for x in range(5-q)if v[x]==2}
            k=len(hits)
            for x,y in edges:
                if min(v[x],v[y]):
                    hits.update((x,y))
                    k+=min(v[x],v[y])
            for t in combinations(range(5),3):
                if all(w in edges for w in combinations(t,2)):
                    k+=1
                    hits.update(t)
            if len(hits)!=5:continue
            for i in range(1,min(6,k)+1):
                w=(e-q,v,q,k,g)
                A[q][i]=min(A[q][i],w[0])
 print(A)
if __name__=='__main__':minima()

