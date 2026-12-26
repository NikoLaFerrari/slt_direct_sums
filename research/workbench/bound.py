from itertools import combinations_with_replacement
for q0 in [(10,4,-2,-7,-12),(10,4,-2,-6,-12),(10,5,-2,-6,-11),(10,4,-2,-6,-11),(10,4,-1,-7,-12),(10,5,-1,-7,-12),(10,4,-2,-7,-11)]:
 b=list(q0)+[-14,-18,-22,-26,-29,-29]
 v=[]
 for q in range(3,6):
    z=sorted((sum(b[i]+2*i for i in c),c) for c in combinations_with_replacement(range(11),q) if sum(c)<=10)
    v.append(z[0][0]);
    if q<=4:print(q0,q,z[0][0],[x for n,x in z if n==z[0][0]][:6])
 print('total',v[0]+2*v[1],3*v[1],v[0]+v[1]+v[2])
