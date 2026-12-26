from heavy import *
def data():return {m:(t,r,q) for m,t,r,s,q,z in (json.loads(l) for l in open('heavy.jsonl'))}
if __name__=='__main__':
 for m,(t,r,q) in sorted(data().items(),key=lambda z:z[1][0]):
    print(t,m,r,len(q),min(x.bit_count() for x in q) if q else 'none',','.join(str(p) for p in q[:4]))
