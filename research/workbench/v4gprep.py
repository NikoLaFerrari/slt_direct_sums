from v4domain import *
import sys
with open('pairs4.txt','w') as stream:
 for m in range(4,8):
    for n in range(m,8):
        for a in graphs(m,n):
            if (r:=initial(a)):
                print(m,n,sum(x.bit_count()for x in a),*a,file=stream)
        stream.flush()
        print(m,n,flush=True)

